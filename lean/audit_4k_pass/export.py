import os,subprocess
from pathlib import Path
roots=list(dict.fromkeys(Path('.v3/roots.txt').read_text().splitlines()))
print('leanexport MinkowskiBilliardLean -- <all distinct entries from .v3/roots.txt>',len(roots),flush=True)
with open('.v3/project.ndjson','wb') as out:
    subprocess.run(['leanexport','MinkowskiBilliardLean','--',*roots],stdout=out,check=True)
print(os.path.getsize('.v3/project.ndjson'),'uncompressed bytes')
