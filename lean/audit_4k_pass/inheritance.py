from pathlib import Path
import hashlib
special={
'MinkowskiBilliardLean/V3.lean':b'public import MinkowskiBilliardLean.V3.Theorem4\npublic import MinkowskiBilliardLean.V3.EdgeClosure\n',
'lakefile.toml':b'\n[[lean_lib]]\nname = "Audit"\n'
}
n=0
for row in Path('.v3/round3.sha256').read_text().splitlines():
    digest,name=row.split('  ',1)
    b=Path(name).read_bytes()
    if name in special:
        assert b.endswith(special[name]),name
        b=b[:-len(special[name])]
        print('Verified appended integration lines in',name)
    assert hashlib.sha256(b).hexdigest()==digest,name
    n+=1
print('Verified',n,'inherited files, including the original content of both extended files')
assert Path('Audit.lean').read_bytes()==Path('.v3/audit.lean').read_bytes()
print('Root Audit.lean is byte-identical to the protected original')
