#!/usr/bin/env python3
"""Census of the drawing code (docs/drawing-plan.md): the call closure of the draw roots, the geo
callbacks WMotR's layouts can name, and every store of that code, sorted by where it goes.

    python3 tools/draw_census.py --extra DIR [--vendor PATH] [--funcs] [--stores] [--ub] [--externs] [--roots a,b,..]

Reads generated/*.v; --extra adds .v files of units that are not generated/ yet (clightgen them with
pipeline/clightgen.sh into a scratch directory).  Syntactic: every call named in a body counts, so
the closure and the store list are over-approximations.  A store through a pointer is listed by the
struct type and field of its lvalue; WHICH object the pointer names is not decided here.  Calls
through function pointers are listed; the geo callbacks are resolved from the vendor geo layouts.  --externs lists the globals this code names, by itself
or through the initializer of a table it names, to which no linked unit gives storage.
"""
import os
import re
import sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from entry_census import FUN_RE, fn_part, find_vendor, head, parse, strip_comments, walk  # noqa: E402
from size0_globals import VAR_RE, size0  # noqa: E402

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')


def opt(name, default=None):
    return sys.argv[sys.argv.index(name) + 1] if name in sys.argv else default


ROOTS = ['init_rcp', 'render_game', 'end_master_display_list', 'alloc_display_list',
         'display_and_vsync', 'select_gfx_pool', 'profiler_log_thread5_time']
# the model groups levels/wmotr/script.c loads, besides Mario
GROUPS = ['script_func_global_1', 'script_func_global_3', 'script_func_global_18']


def load(dirs):
    funs, statics = {}, defaultdict(list)
    for d in dirs:
        for f in sorted(os.listdir(d)):
            if not f.endswith('.v'):
                continue
            s = open(os.path.join(d, f)).read()
            for m in FUN_RE.finditer(s):
                statics[m.group(1)].append(f[:-2])
                funs.setdefault(m.group(1), (f[:-2], m.group(2)))
    return funs, {k: v for k, v in statics.items() if len(v) > 1}


def linked_units():
    s = open(os.path.join(ROOT, 'proofs/MarioModel/LinkedTwelve.v')).read()
    body = re.sub(r'\(\*.*?\*\)', '', s[s.index('Definition tu_rest'):].split('].')[0], flags=re.S)
    return {'mario'} | set(re.findall(r'(\w+)\.prog\b', body))


def geo_callbacks(vendor):
    """callback -> layouts naming it, for the level's own layout and every model it loads."""
    scripts = strip_comments(open(os.path.join(vendor, 'levels/scripts.c')).read())
    want = {'mario_geo'}
    for g in GROUPS:
        m = re.search(r'\b%s\[\] = \{(.*?)\};' % g, scripts, re.S)
        want |= set(re.findall(r'LOAD_MODEL_FROM_GEO\s*\([^,]*,\s*(\w+)\)', m.group(1)))
    layouts = {}
    for base in ('actors', 'levels/wmotr'):
        for dp, _, fs in os.walk(os.path.join(vendor, base)):
            for f in fs:
                if f.endswith('.inc.c') and 'geo' in f:
                    s = strip_comments(open(os.path.join(dp, f), errors='replace').read())
                    for m in re.finditer(r'GeoLayout (\w+)\[\] = \{(.*?)\};', s, re.S):
                        layouts[m.group(1)] = m.group(2)
    want |= {n for n in layouts if n.startswith('wmotr_')}
    seen, todo, out = set(), list(want), defaultdict(set)
    while todo:
        n = todo.pop()
        if n in seen or n not in layouts:
            continue
        seen.add(n)
        b = layouts[n]
        todo += re.findall(r'GEO_BRANCH(?:_AND_LINK)?\s*\((?:[^,)]*,)?\s*(\w+)\)', b)
        for w in re.findall(r'\b(geo_\w+)\b', b):
            if w not in layouts:
                out[w].add(n)
    return out, len(seen), sorted(want - set(layouts))


def lval(e, path=''):
    """(kind, name) of an lvalue: global g / local x / struct S.f / deref of a T."""
    h = head(e)
    if h == 'Evar':
        return ('var', e[1][1:] + path)
    if h == 'Efield':
        t = e[1]
        ty = None
        for x in walk(t[-1] if isinstance(t, list) else t):
            if head(x) in ('Tstruct', 'Tunion'):
                ty = x[1]
                break
        if head(t) in ('Evar',):
            return ('var', t[1][1:] + '.' + e[2][1:] + path)
        k, n = lval(t, '')
        if k == 'var':
            return (k, n + '.' + e[2][1:] + path)
        return ('field', '%s.%s%s' % (ty[1:] if ty else '?', e[2][1:], path))
    if h == 'Ederef':
        a = e[1]
        while head(a) == 'Ebinop':
            a = a[2]
            path = '[]'
        if head(a) == 'Evar' and head(a[2]) == 'tarray':
            return ('var', a[1][1:] + path)
        if head(a) in ('Efield', 'Ederef') and '[]' in path:
            k, n = lval(a)
            return (k, n + path)
        ty = e[2]
        return ('deref', '*' + (ty if isinstance(ty, str) else ' '.join(str(x) for x in ty if isinstance(x, str))))
    return ('?', str(h))


def is_ptr(e):
    return head(e) == 'Eaddrof' or (isinstance(e, list) and head(e[-1]) in ('tptr', 'tarray'))


def show(t):
    return t if isinstance(t, str) else '(%s)' % ' '.join(show(x) for x in t)


def ub_sites(funs, seen, cbs):
    """Sites with no CompCert step: a geo callback whose parameter types are not the call site's
    (exec_Scall wants them equal), and a difference of two globals' addresses."""
    want = ['tint', '(tptr (Tstruct _GraphNode noattr))', '(tptr tvoid)']
    print('\ncallbacks whose type is not GraphNodeFunc:')
    for c in sorted(cbs):
        if c in funs:
            ps = parse(fn_part(funs[c][1], 'fn_params'))
            got = [show(p[1:] if len(p) > 2 else p[1]) for p in walk(ps)
                   if isinstance(p, list) and len(p) >= 2 and isinstance(p[0], str) and p[0].endswith(',')]
            if got != want:
                print('  %-34s %s' % (c, got[2:]))
    print('differences of two globals:')
    for f in sorted(seen):
        for x in walk(parse(fn_part(funs[f][1], 'fn_body'))):
            if head(x) == 'Ebinop' and x[1] == 'Osub' and is_ptr(x[2]) and is_ptr(x[3]):
                vs = [y[1] for a in x[2:4] for y in walk(a) if head(y) == 'Evar']
                if len(set(vs)) == 2:
                    print('  %s: %s - %s' % (f, vs[0][1:], vs[1][1:]))


def externs(funs, seen):
    """name -> (declared type, the reached functions and tables that name it), for globals of no size."""
    defs, holds, info = set(), defaultdict(set), {}
    for u in linked_units():
        s = open(os.path.join(ROOT, 'generated', u + '.v')).read()
        for m in VAR_RE.finditer(s):
            info.setdefault(m.group(1), ' '.join(m.group(2).split()))
            if not size0(m.group(3)):
                defs.add(m.group(1))
                holds[m.group(1)] |= set(re.findall(r'Init_addrof _(\w+)', m.group(3)))
    out, done = defaultdict(set), set()
    todo = [(g, f) for f in sorted(seen) for g in re.findall(r'Evar _(\w+)', fn_part(funs[f][1], 'fn_body'))
            if '(_%s,' % g not in fn_part(funs[f][1], 'fn_vars')]
    while todo:
        g, by = todo.pop()
        if g in info and g not in defs:
            out[g].add(by)
        elif g in defs and g not in done:
            done.add(g)
            todo += [(h, g + '[]') for h in holds[g]]
    return {g: (info[g], sorted(out[g])) for g in sorted(out)}


def main():
    vendor = find_vendor()
    extra = opt('--extra')
    dirs = [os.path.join(ROOT, 'generated')] + ([extra] if extra else [])
    funs, dup = load(dirs)
    linked = linked_units()
    cbs, nl, missing = geo_callbacks(vendor)
    roots = opt('--roots').split(',') if opt('--roots') else ROOTS + sorted(cbs)
    seen, todo, ext, why = set(), list(roots), Counter(), {}
    while todo:
        f = todo.pop()
        if f in seen:
            continue
        if f not in funs:
            ext[f] += 1
            continue
        seen.add(f)
        called = {x[2][1][1:] for x in walk(parse(fn_part(funs[f][1], 'fn_body')))
                  if head(x) == 'Scall' and len(x) > 2 and head(x[2]) == 'Evar'}
        for g in called - seen:
            why.setdefault(g, f)
            todo.append(g)
    print('geo layouts read: %d; callbacks:' % nl)
    for c in sorted(cbs):
        print('  %-34s %-22s %s' % (c, funs[c][0] if c in funs else 'NO UNIT', ' '.join(sorted(cbs[c])[:4])))
    print('layouts not found:', ' '.join(missing) or 'none')
    byu = defaultdict(list)
    for f in seen:
        byu[funs[f][0]].append(f)
    print('\nunit                     linked generated reachable/all')
    gen = {f[:-2] for f in os.listdir(dirs[0]) if f.endswith('.v')}
    for u in sorted(byu, key=lambda u: -len(byu[u])):
        tot = sum(1 for v in funs.values() if v[0] == u)
        print('  %-24s %-6s %-9s %d/%d' % (u, 'yes' if u in linked else 'NO', 'yes' if u in gen else 'NO', len(byu[u]), tot))
        if '--funcs' in sys.argv:
            print('      ' + ' '.join(sorted(byu[u])))
    print('functions: %d, in linked units %d' % (len(seen), sum(len(v) for u, v in byu.items() if u in linked)))
    print('externals:', ' '.join('%s(<%s)' % (e, why.get(e, 'root')) for e in sorted(ext) if not e.startswith('__builtin')))
    print('same name in two units:', {k: v for k, v in dup.items() if k in seen})
    stores, ptrcalls = defaultdict(Counter), []
    for f in sorted(seen):
        body = funs[f][1]
        tree = parse(fn_part(body, 'fn_body'))
        locs = set(re.findall(r'\(_(\w+),', fn_part(body, 'fn_vars')))
        for x in walk(tree):
            if head(x) == 'Sassign':
                k, n = lval(x[1])
                if k == 'var' and re.match(r'\w+', n).group(0) in locs:
                    k = 'local'
                stores[(k, n)][f] += 1
            elif head(x) == 'Scall' and head(x[2]) != 'Evar':
                ptrcalls.append(f)
            elif head(x) == 'Sbuiltin':
                stores[('builtin', '-')][f] += 1
    print('calls through pointers:', dict(Counter(ptrcalls)))
    if '--externs' in sys.argv:
        ex = externs(funs, seen)
        print('\nnamed, no storage in the link: %d' % len(ex))
        for g, (t, by) in ex.items():
            print('  %-40s %-34s %s' % (g, t, ' '.join(by[:4]) + (' +%d' % (len(by) - 4) if len(by) > 4 else '')))
    if '--ub' in sys.argv:
        ub_sites(funs, seen, cbs)
    if '--stores' in sys.argv:
        for kind in ('var', 'field', 'deref', 'builtin', '?', 'local'):
            rows = [(n, c) for (k, n), c in stores.items() if k == kind]
            print('\n%s: %d targets, %d stores' % (kind, len(rows), sum(sum(c.values()) for _, c in rows)))
            if kind != 'local':
                for n, c in sorted(rows, key=lambda r: r[0]):
                    print('  %-46s %s' % (n, ' '.join('%s:%d' % z for z in c.most_common(5))
                                          + (' +%d' % (len(c) - 5) if len(c) > 5 else '')))


if __name__ == '__main__':
    main()
