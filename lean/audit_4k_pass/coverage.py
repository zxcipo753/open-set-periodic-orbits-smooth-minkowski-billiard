import json
from pathlib import Path
roots=set(Path('.v3/roots.txt').read_text().splitlines())
names={0:''}
decls=set()
axioms=set()
with open('.v3/project.ndjson','rb') as stream:
    for i,line in enumerate(stream,1):
        if b'"in":' not in line and not line.startswith((b'{"def":',b'{"axiom":',b'{"thm":',b'{"inductive":',b'{"quot":',b'{"opaque":',b'{"meta":')): continue
        x=json.loads(line)
        if 'in' in x:
            a=x.get('str',x.get('num'))
            s=names[a['pre']]
            names[x['in']]=(s+'.' if s else '')+str(a.get('str',a.get('i')))
        elif 'inductive' in x:
            for family in x['inductive'].values():
                decls.update(names[t['name']] for t in family)
        elif 'meta' in x: print(x)
        else:
            name=names[next(iter(x.values()))['name']]
            decls.add(name)
            if 'axiom' in x: axioms.add(name)
print(i,'lines',len(decls),'declaration names',len(roots),'distinct roots',len(roots-decls),'missing')
print('Axioms',sorted(axioms))
assert axioms=={'propext','Classical.choice','Quot.sound'}
assert not roots-decls,sorted(roots-decls)[:10]
for n in ['main_theorems','V3.theorem_1','V3.theorem_2','V3.theorem_3','V3.corollary_1','V3.theorem_4','V3.theorem_5','V3.Triangle.Regular.Edge.boundary']:
    assert 'MinkowskiBilliard.'+n in roots,n
    print('Verified',n)
