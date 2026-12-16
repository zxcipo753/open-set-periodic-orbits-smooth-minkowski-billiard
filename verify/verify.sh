#!/bin/sh
# Run all finite checks offline with Python 3.8+ and assertions enabled.
set -eu
CDPATH='' cd -P "$(dirname "$0")"
export OMP_NUM_THREADS=1
printf '%s\n' '== Independent nonagon identities (verify.py) =='
python3 -B verify.py
printf '%s\n' '== Convex constructions and planar rigidity (verify_v3.py) =='
python3 -B verify_v3.py
printf '%s\n' '== Triangular returns and quadrics (verify_tail1.py) =='
python3 -B verify_tail1.py
printf '%s\n' 'All three programs completed successfully.'
