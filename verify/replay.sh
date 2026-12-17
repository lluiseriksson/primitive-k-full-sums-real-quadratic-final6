#!/usr/bin/env bash
# Run only in a clean temporary copy. No external sources are read.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
sha256sum --strict --check SHA256SUMS
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/verify" "$work/paper" "$work/RealKFull"
cp lean-toolchain lakefile.toml lake-manifest.json Audit.lean Report.lean RealKFull.lean "$work/"
cp RealKFull/*.lean "$work/RealKFull/"
cp verify/*.py verify/join.cpp verify/foundations.sha256 "$work/verify/"
cp paper/main.tex "$work/paper/"
cd "$work"
lean --version | grep -F 'version 4.36.0,'
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|partial|csimp|grind)\b' *.lean RealKFull/*.lean; then exit 1; fi
if grep -h '^import ' *.lean RealKFull/*.lean | grep -Ev '^import (Init|RealKFull(\.[A-Za-z]+)?)$'; then exit 1; fi
# Join output is deterministic. Overlap the six searches with the Lean build.
python -W error -u verify/verify_zero_float.py > results.txt &
verification=$!
trap 'wait "$verification" 2>/dev/null || true; rm -rf -- "$work"' EXIT
SECONDS=0
lake build --wfail
duration=$SECONDS
echo "Clean Lean build took $duration seconds"
lake env lean Audit.lean > audit.txt
cmp "$root/verify/axioms.txt" audit.txt
python - <<'PY'
from pathlib import Path
import re
sources = list(Path('RealKFull').glob('*.lean'))+[Path('RealKFull.lean')]
names = sorted('RealKFull.'+n for p in sources for n in
               re.findall(r'^theorem (\w+)',p.read_text(),re.M))
reports = []
for line in Path('audit.txt').read_text().splitlines():
    match = re.fullmatch(r"'([.\w]+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line)
    if not match:
        raise ValueError(line)
    reports.append(match[1])
    if match[2] and set(match[2].split(', '))-{'propext','Quot.sound','Classical.choice'}:
        raise ValueError(line)
if sorted(reports)!=names or len(set(names))!=74:
    raise ValueError('incomplete theorem audit')
print(len(reports),'theorems audited')
PY
lake env lean Report.lean > verify/endpoints.txt
cmp "$root/verify/endpoints.txt" verify/endpoints.txt
mkdir checks
cp "$root"/checks/*.py checks/
python -W error checks/check_quotations.py
pytest -W error -p no:cacheprovider -q verify
wait "$verification"
trap 'rm -rf -- "$work"' EXIT
diff -u "$root/verify/results.txt" results.txt
cat results.txt
cp results.txt verify/results.txt
python -W error checks/check_independent_sympy.py | tee independent.txt
tail -1 independent.txt | grep -Fx 'ALL INDEPENDENT CHECKS PASSED'
cd paper
for pass in 1 2 3; do
    pdflatex -halt-on-error -interaction=nonstopmode main.tex >"pass$pass.txt" || {
        tail -40 "pass$pass.txt"
        exit 1
    }
done
if grep -iE 'warning|overfull|underfull' main.log; then exit 1; fi
pdftotext -layout main.pdf main.txt
if grep -nE '[~—–]|--' main.tex main.txt; then exit 1; fi
grep -Fx '\author{Lluis Eriksson}' main.tex
pdfinfo main.pdf | grep -E '^Author: +Lluis Eriksson$'
pdfinfo main.pdf | grep -E '^Pages: +[1-9][0-9]+$'
cmp main.pdf "$root/paper/main.pdf"
cd "$root"
sha256sum --strict --check --quiet SHA256SUMS
echo "Replay complete"
