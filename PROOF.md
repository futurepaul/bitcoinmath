# Proof and audit guide

The proof modules come from the local `rhofloor` snapshot at `3a60e21ca1b4b3941b200b95472573f25c231af4`. The standalone packages retain the `RhoFloor` module paths and include the helpers needed by those imports.

- [Bitcoin suite](bitcoin-3338-pq-suite/PROOF.md) states the curve, oracle, reduction, and migration assumptions.
- [Binary-field suite](gf2n-aes-gcm-mc/PROOF.md) records which circuit restrictions each bound requires.
- [Full B₂ suite](b2-4n-floor-full/PROOF.md) describes the gate-elimination and disperser arguments and the curve pullback.

Each `Challenge.lean` gives a small statement interface using the independently built `ChallengeModel` declarations. Its theorem stubs are deliberate. `Solution.lean` exports the full port. The compiler runs `Audit.lean` against separate Challenge and Solution environments. It compares theorem statements, definition bodies, and inductive constructor signatures. It reports `Audit OK` when the shared declarations agree and every ported Solution declaration, including private declarations, uses only an allowed subset of `propext`, `Classical.choice`, and `Quot.sound`.

**These packages establish zero zero-day breaks of deployed cryptography.** The proofs certify the stated arithmetic, reductions, and complexity bounds within their formal hypotheses.
