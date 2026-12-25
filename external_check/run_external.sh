#!/bin/sh
# Compiles and runs the two interval programs written by Gemini (Theorem 9, Proposition 11, Proposition 12).
# Usage: sh run_external.sh      (about 40 minutes on four cores; the programs leave two cores free)
set -e
cd "$(dirname "$0")"
cp ../data/crease_map.npz ../data/certificate_076.json ../data/certificate_069_no_overhang.json crease_numerics/
T=$(mktemp -d); PY=${PYTHON:-python3}; export PYTHONDONTWRITEBYTECODE=1
cp gemini_code/*.py gemini_code/*.cpp "$T/"; mkdir "$T/code"; mv "$T"/*.py "$T"/*.cpp "$T/code/"; cp -r crease_numerics "$T/"
cd "$T/code"; $PY export_certs_for_cpp.py; $PY export_crease_for_cpp.py
F="-O2 -std=c++17 -fopenmp -ffp-contract=off -frounding-math"
g++ $F part3a_rigorous_stable.cpp -o a; g++ $F part3b_rigorous_crease.cpp -o b
r=0; ./b . || r=1; ./a . || r=1
rm -r "$T"; exit $r
