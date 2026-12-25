#!/bin/sh
# Runs every program behind the paper and writes the results to outputs/.
# Usage: sh run_all.sh      (about six minutes on four cores)
# The programs written by Gemini are run by external_check/run_external.sh.
set -e
cd "$(dirname "$0")"
A=$PWD; O=$A/outputs; D=$A/data; V=$A/verify; S=$A/second_check; mkdir -p "$O"; T=$(mktemp -d)
PY=${PYTHON:-python3}; export PYTHONDONTWRITEBYTECODE=1
( $PY "$V/certify.py" "$D/crease_map.npz" 0.6474 18 2.5 > "$O/certify.txt" \
  && $PY "$V/check_contact_direction.py" > "$O/check_contact_direction.txt" ) & a=$!
( $PY "$V/certify_stable.py" > "$O/certify_stable.txt" ) & b=$!
( $PY "$V/certify_injective.py" 913 > "$O/certify_injective.txt" \
  && $PY "$V/check_identity.py" > "$O/check_identity.txt" \
  && $PY "$S/cert_injective.py" 913 2000 .999 > "$O/second_injective.txt" ) & c=$!
( g++ -O2 -std=c++17 "$S/tm.cpp" -o "$T/tm" && g++ -O2 -std=c++17 "$S/S_interval.cpp" -o "$T/S" \
  && cd "$T" && $PY "$S/prep.py" "$D/crease_map.npz" 3 > "$O/second_crease.txt" \
  && ./tm >> "$O/second_crease.txt" && ./S 1e-6 > "$O/second_noninjective.txt" ) & d=$!
( $PY "$V/verify3.py" "$D/certificate_076.json" 4 > "$O/verify3.txt" \
  && $PY "$V/verify5.py" "$D/certificate_069_no_overhang.json" 4 > "$O/verify5.txt" ) & e=$!
( g++ -O2 -march=native -ffp-contract=off -frounding-math -pthread "$S/audit_matrix.cpp" -o "$T/am" \
  && $PY "$S/prep_matrix.py" "$D/certificate_076.json" "$T/d.txt" > "$O/second_matrix.txt" \
  && "$T/am" "$T/d.txt" 4 >> "$O/second_matrix.txt" \
  && $PY "$S/prep_matrix.py" "$D/certificate_069_no_overhang.json" "$T/g.txt" > "$O/second_matrix_no_overhang.txt" \
  && SP=1 THMAX=1.578125 "$T/am" "$T/g.txt" 4 >> "$O/second_matrix_no_overhang.txt" ) & f=$!
r=0; for p in $a $b $c $d $e $f; do wait $p || r=1; done
rm -r "$T"
grep "PROVED\|VERIFIED\|PASS\|S <=" "$O"/*.txt | sed "s#$O/##" || true
[ $r = 0 ] && echo "ALL PROGRAMS SUCCEEDED" || echo "AT LEAST ONE PROGRAM FAILED"
exit $r
