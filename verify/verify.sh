#!/bin/sh
# Both verifiers require Python 3.8 or newer with assertions enabled.
set -eu
CDPATH='' cd -P "$(dirname "$0")"
python3 -B verify.py
python3 -B verify_d3.py
