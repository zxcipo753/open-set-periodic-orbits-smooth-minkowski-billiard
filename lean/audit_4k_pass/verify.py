import re,sys,hashlib
from pathlib import Path
a=Path('audit_4k_pass')
ok={'propext','Classical.choice','Quot.sound'}
def audit(source,log):
    s=(a/log).read_text()
    names=re.findall(r'^#print axioms (\S+)',Path(source).read_text(),re.M)
    deps=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s)
    deps.extend((x,'') for x in re.findall(r"'([^']+)' does not depend on any axioms",s))
    assert not re.search(r'(?i)\b(warning|error):',s)
    assert 'Build completed successfully' in s
    for name in names:
        assert any(n==name or n=='MinkowskiBilliard.'+name for n,v in deps), name
    for n,v in deps:
        assert not v or set(v.split(', '))<=ok,(n,v)
    print(log,len(names),'dependency requests verified')
    return s
s=Path('.v3/audit.lean').read_bytes()
assert hashlib.sha256(s).hexdigest()=='4dc8d023fd13050e9870d67924dc4df6908bfa776eae9a2919710574e82f502c'
assert s==Path('Audit.lean').read_bytes()
for f in [Path('MinkowskiBilliardLean.lean'),*Path('MinkowskiBilliardLean').rglob('*.lean')]:
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|trustCompiler)\b|set_option .*false',f.read_text()),f
print('Source and protected audit checks passed')
audit('MinkowskiBilliardLean/V3/EdgeGate.lean','gate.log')
if 'gate' in sys.argv: sys.exit(0)
t=audit('Audit.lean','audit.log')
for target in ['Theorem1','Theorem2','Theorem3','Corollary1','Theorem4','Theorem5']:
    assert re.search(r'Direct proofs of MinkowskiBilliard.V3.'+target+r': \[[^\]]+\]',t),target
print('All six direct V3 types inhabited')
mods=[f for f in Path('MinkowskiBilliardLean').rglob('*.lean') if f.stem not in ['R3Check','EdgeGate']]
assert int(Path('.v3/modules.txt').read_text())==len(mods)+1
print(len(mods)+1,'production modules including package root')
