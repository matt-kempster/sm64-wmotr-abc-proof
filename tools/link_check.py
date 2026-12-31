#!/usr/bin/env python3
"""Will the generated units link?  The checks of proofs/MarioModel/Linked12Sat.pair_ok, by text, over
every unit of LinkedTwelve.v (mario + tu_rest) and the units named on the command line:

    python3 tools/link_check.py [unit ...]

For a symbol two units share: public in both; two variables have the same type, readonly and volatile
flags, and at most one full initializer; two functions have the same external signature and at most one
body.  Composites of one name are equal.  Seconds, against minutes for the certificate, and it names
every failure.  It proves nothing: Linked12Sat does.
"""
import os
import re
import sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')


def cut(s, name):
    m = re.search(r'Definition ' + name + r'\b[^=]*:=\s*(.*?)\.\n\n', s, re.S)
    return m.group(1)


def norm(s, ids):
    s = re.sub(r'\$"([^"]*)"', r'_#\1', s)
    s = re.sub(r"(?<![\w#$])_\w+'?", lambda m: '_#' + ids.get(m.group(0), m.group(0)), s)
    return ' '.join(s.split())


def load(unit):
    s = open(f'{ROOT}/generated/{unit}.v').read()
    ids = dict(re.findall(r'Definition (\S+) : ident := \$"([^"]*)"\.', s))
    var = {}
    for m in re.finditer(r'Definition (v_\S+) := \{\|\s*gvar_info := (.*?);\s*gvar_init := (.*?);\s*'
                         r'gvar_readonly := (\w+);\s*gvar_volatile := (\w+)', s, re.S):
        var[m.group(1)] = (norm(m.group(2), ids), ' '.join(m.group(3).split()), m.group(4), m.group(5))
    defs = {}
    body = cut(s, 'global_definitions')
    heads = list(re.finditer(r'\((_[^\s,]+),\s*(Gvar|Gfun)', body))
    for k, m in enumerate(heads):
        rest = body[m.end():heads[k + 1].start() if k + 1 < len(heads) else len(body)]
        rest = re.sub(r'\)\s*::\s*(nil\)?)?\s*$', '', rest).strip()
        name = ids[m.group(1)]
        if m.group(2) == 'Gvar':
            defs[name] = ('var',) + var[rest]
        elif rest.startswith('(Internal'):
            f = rest.split()[1].rstrip(')')
            h = re.search(r'Definition ' + re.escape(f) + r' := \{\|\s*fn_return := (.*?);\s*fn_callconv := '
                          r'(.*?);\s*fn_params := (.*?);\s*fn_vars', s, re.S)
            ps = re.split(r"\((?:_[\w']+), ", ' '.join(h.group(3).split()))[1:]
            tys = [re.sub(r'\) ::( nil\)?)?$', '', t.strip()) for t in ps]
            defs[name] = ('int', [norm(t, ids) for t in tys], norm(h.group(1), ids), h.group(2))
        else:
            defs[name] = ('ext', norm(rest, ids))
    comps = {}
    for m in re.finditer(r'Composite (\S+) (.*?)(?= ::\s*(?:Composite|nil\)\s*$|nil\s*$))',
                         cut(s, 'composites') + ' ', re.S):
        comps[norm(m.group(1), ids)] = norm(m.group(2), ids)
    public = {ids[x] for x in re.findall(r"_[\w']+", cut(s, 'public_idents'))}
    return defs, comps, public


def cls(init):
    if init == 'nil':
        return 'extern'
    return 'common' if re.fullmatch(r'\(Init_space (\d+) :: nil\)', init) else 'full'


def ext_type(d):
    """argument types, result, convention of an EF_external, as one string"""
    m = re.match(r'\(External \(EF_external _?#?"?[^ ]*\s*\(mksignature .*?\)\)\s*(.*)\)$', d[1])
    return m.group(1) if m else d[1]


def clash(a, b):
    if (a[0] == 'var') != (b[0] == 'var'):
        return 'variable against function'
    if a[0] == 'var':
        if a[1] != b[1]:
            return f'type {a[1]} / {b[1]}'
        if a[3:] != b[3:]:
            return f'readonly, volatile {a[3:]} / {b[3:]}'
        ca, cb = cls(a[2]), cls(b[2])
        if 'extern' in (ca, cb):
            return None
        if ca == cb == 'full':
            return 'defined twice'
        if ca == cb and a[2] != b[2]:
            return f'sizes {a[2]} / {b[2]}'
        return None
    if a[0] == b[0] == 'int':
        return 'two bodies'
    if a[0] == b[0]:
        return None if a[1] == b[1] else f'{a[1]} / {b[1]}'
    i, e = (a, b) if a[0] == 'int' else (b, a)
    if 'EF_external' not in e[1]:
        return 'body against a builtin'
    got, want = ext_type(e), ' :: '.join(i[1] + ['nil']) + f' {i[2]} {i[3]}'
    if re.sub(r'[()\s]', '', got) == re.sub(r'[()\s]', '', want):
        return None
    return f'called as {got}, defined as {want}'


def main():
    s = open(f'{ROOT}/proofs/MarioModel/LinkedTwelve.v').read()
    s = re.sub(r'\(\*.*?\*\)', '', s, flags=re.S)
    units = ['mario'] + re.findall(r'(\w+)\.prog\b(?!ram)', re.search(r'Definition tu_rest.*?\]\.', s, re.S).group(0))
    units += [u for u in sys.argv[1:] if u not in units]
    P = {u: load(u) for u in units}
    seen, comp, bad = {}, {}, set()
    for u in units:
        defs, comps, public = P[u]
        for n, d in defs.items():
            for v in seen.get(n, []):
                w = clash(P[v][0][n], d)
                if n not in public or n not in P[v][2]:
                    w = 'static, shared name' + (f'; {w}' if w else '')
                if w:
                    bad.add((n, f'{v} / {u}: {w}'))
            seen.setdefault(n, []).append(u)
        for n, c in comps.items():
            v, c0 = comp.setdefault(n, (u, c))
            if c0 != c:
                bad.add((n, f'composite, {v} / {u}'))
    last = None
    for n, w in sorted(bad):
        print(f'{n if n != last else "   +"}: {w[:300]}')
        last = n
    print(f'{len(units)} units, {len(seen)} symbols, {len(comp)} composites, {len({n for n, _ in bad})} clashes')
    sys.exit(bool(bad))


if __name__ == '__main__':
    main()
