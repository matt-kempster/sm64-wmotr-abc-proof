#!/usr/bin/env bash
# Refresh the proof explorer. Run in a worktree whose proofs are built (needs the .vo files):
#   bash explorer/tools/update.sh
# Then edit tree.js for whatever landed, rerun check.js and build.py, and commit explorer/.
# Stops if a proof item has no line on the page, or a name on the page is gone from the source.
set -euo pipefail
T=$(cd "$(dirname "$0")" && pwd); cd "$T/../.."
CHECK_LOG=$T/sites.log timeout 900 bash pipeline/check.sh "$T/Sites.v" 2>&1 | grep RC=0
SHA=$(git rev-parse HEAD)
python3 "$T/gen.py"; node "$T/check.js"; python3 "$T/build.py"
python3 - "$SHA" "$T/../index.html" <<'P'
import re,sys,datetime
s,f=sys.argv[1:];p=open(f).read();old=re.search(r'const SHA="(\w+)"',p)[1]
p=p.replace(old,s).replace('>'+old[:8]+'<','>'+s[:8]+'<')
p=re.sub(r'(</a>), \w+ \d+, \d{4}\.',lambda m:m[1]+', '+datetime.date.today().strftime('%B %-d, %Y')+'.',p)
open(f,'w').write(p)
P
