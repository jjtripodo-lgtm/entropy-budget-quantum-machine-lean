#!/usr/bin/env python3
"""A source identity check, not a kernel Comparator."""
import re, json, hashlib
from pathlib import Path
challenge=Path('Challenge.lean').read_text()
solution=Path('Solution.lean').read_text()
targets=json.loads(Path('comparator.json').read_text())['theorem_names']
for name in targets:
    n=name.split('.')[-1]
    def statement(text): return re.search(r'(?m)^theorem '+n+r'\b[\s\S]*? := by\n',text).group()
    a,b=statement(challenge),statement(solution)
    assert a==b,name
    print('EXACT SOURCE STATEMENT',name,hashlib.sha256(a.encode()).hexdigest())
for m in re.finditer(r'(?m)^(?:abbrev|def) [^\n]+(?:\n[ \t][^\n]*)*',challenge):
    assert m.group() in solution,m.group()
print('ALL targeted theorem headers and Challenge definition texts match literally. Not a kernel Comparator.')
