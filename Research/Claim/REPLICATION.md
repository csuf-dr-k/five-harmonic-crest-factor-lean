# Five-harmonic crest-factor proof replication

The minimum absolute peak is $m_\star/\sqrt{10}\approx 0.7410848407$. The minimum conventional crest factor is $2m_\star/\sqrt{10}\approx 1.4821696814$. Here $m_\star$ is the last coordinate of the unique real tuple satisfying `CFM.Five.Contact.equations q = 0` and `CFM.Five.Contact.InBox q`. The signal has RMS $1/2$ for every phase choice.

From the release root, run `bash verify.sh` to perform the release checks. The source workspace uses the following commands.

```bash
lake --wfail build MathResearch
bash verify.sh Research/Claim/Main.lean
bash audit_theorem.sh Research/Claim/Main.lean CFM.Five.caseA
```

The pinned Lean and Mathlib dependencies are recorded in `lean-toolchain` and `lake-manifest.json`. The source proof includes the contraction and local secant certificates. The `MathResearch.CFM5` modules check the exterior cover and export its four chart theorems. The transitive axiom report permits `propext`, `Classical.choice`, and `Quot.sound`.

The shipped tree contains preorder split, witness, and local-leaf records for each phase chart. Its witness bounds replay with Python's exact fractions. These commands regenerate the eight checked data batches and their assembly from the shipped tree.

```bash
python3 Research/Claim/generators/replay_phase_cover.py \
  Research/Claim/certificate-inputs/phase-cover.tree
cover_dir=$(mktemp -d)
python3 Research/Claim/generators/emit_phase_cover.py \
  Research/Claim/certificate-inputs/phase-cover.tree --module-dir "$cover_dir"
for source in "$cover_dir"/*.lean; do
  cmp "$source" "MathResearch/CFM5/${source##*/}"
done
```

The following optional commands were replayed with Python 3.11.11 and SymPy 1.13.3. They emit the centered contraction block, epigraph coefficient and division lemmas, and secant entry bounds that appear in `Main.lean`.

```bash
python3 Research/Claim/generators/isolation_pilot.py --emit > /tmp/cfm5-isolation.lean
python3 Research/Claim/generators/epigraph_coefficients.py > /tmp/cfm5-epigraph.lean
python3 Research/Claim/generators/secant_bounds.py > /tmp/cfm5-secants.lean
```
