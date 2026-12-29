# Numbered results

The identifiers below use the namespace `Critical`. Links go to the files
that prove each statement. The two main theorems quantify over the
parameters in [Statements.lean](Critical/Statements.lean).

| No. | Result | Lean declarations |
|---:|---|---|
| 1 | Gaussian maximum, strictness and blocks | [`large`](Critical/Large.lean) |
| 2 | Score tables and certified error | [`all`](Critical/All.lean) |
| 3 | Rank inequality and equality cases | [`rank_bound`](Critical/RankTheorem.lean) |
| 4 | Normalized increment and chord comparison | [`random_gap`](Critical/RankTheorem.lean) |
| 5 | Last-coordinate bound | [`last_coordinate`](Critical/RankTheorem.lean) |
| 6 | Pooling | [`pooling`](Critical/RankTheorem.lean) |
| 7 | Finite sandwich and integrality | [`Finite.sandwich`](Critical/Sandwich.lean), [`Finite.equal_exact`](Critical/Sandwich.lean) |
| 8 | Uniform binomial expansion | [`Edge.edge_uniform`](Critical/Edge.lean), [`Edge.edge`](Critical/Edge.lean) |
| 9 | First correction and optimizer location | [`Corr.correction`](Critical/Correction.lean) |
| 10 | Spare occurrences | [`spare`](Critical/Spare.lean) |
| 11 | Compact profiles and Boolean levels | [`Tree.limits`](Critical/Density.lean), [`Tree.compact_max`](Critical/Compact.lean), [`Tree.optimizer_limit`](Critical/Compact.lean), [`Tree.finite_iff`](Critical/Compact.lean) |
| 12 | Threshold, plateau and pivotal estimate | [`threshold`](Critical/Threshold.lean), [`pivotal`](Critical/Pivotal.lean) |
| 13 | Strict improvement at t = 1 for at least three rows | [`one`](Critical/One.lean) |
| 14 | Section expansion | [`Cert.section_expansion`](Critical/Expansion.lean) |
| 15 | Rounding and minimum cover | [`Cert.round_small`](Critical/Round.lean), [`Cert.cheapest`](Critical/Cover.lean), [`Cert.strictly_better`](Critical/Round.lean) |
| 16 | Finite certificate | [`Cert.certificate_complete`](Critical/Certificate.lean) |
| 17 | Continuity and persistence at faces | [`Face.continuity`](Critical/Continuity.lean), [`Face.limit_profile`](Critical/Continuity.lean), [`Face.outside_limit`](Critical/Continuity.lean), [`Face.face_polynomial`](Critical/FaceTransfer.lean) |
| 18 | Normal contact measure | [`Contact.normal_contact`](Critical/Contact.lean) |
| 19 | Lattice obstruction | [`Lattice.improve`](Critical/LatticeGain.lean), [`Lattice.lattice_contact`](Critical/LatticeContact.lean) |
| 20 | Two-row faces and odd reciprocal biases | [`TwoRow.face`](Critical/FaceTheorem.lean), [`TwoRow.face_odd`](Critical/FaceTheorem.lean) |
| 21 | Tail gap | [`TwoRow.tailgap`](Critical/TailGap.lean) |
| 22 | Profile and table attainment at faces | [`TwoRow.face_profiles`](Critical/FaceProfiles.lean) |
| 23 | Single-block obstruction | [`Obstruction.blocks`](Critical/Obstruction.lean) |
