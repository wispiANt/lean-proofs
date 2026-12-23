# Three shifts into a proper subfamily

Can a maximal 3-wise intersecting family shift into a proper subfamily of a canonical family without being isomorphic to that canonical family? On six points the answer is yes. Three ordinary shifts send 13 sets into a model of size 20. The first shift already loses 3-wise maximality.

This disproves Norihide Tokushige’s [Conjecture 3, p. 10](https://arxiv.org/pdf/2304.13466v3#page=10) and, at t = 1, the auxiliary [Lemma 4, p. 5](https://arxiv.org/pdf/2304.13466v3#page=5) in *Strong stability of 3-wise t-intersecting families*. The numbering and conclusions here refer to arXiv v3. No conclusion is drawn about the journal text, the single-shift Lemmas 2–3, Theorem 5 or the strong stability conjectures.

## Results

For positive r and t, n ≥ t and 0 ≤ i ≤ ⌊(n−t)/r⌋, write F for the subsets of [n] meeting [t+ri] in at least t+(r−1)i points. A maximal family G has at least t common points in every ordered selection of r members, repetitions allowed, and loses this property upon adding any nonmember. A shift replaces y by x < y wherever possible unless the replacement already belongs to the original family. A shifted H is fixed by every such shift.

| Declaration in ShiftExample | Result |
| --- | --- |
| six_points | For (n,r,t,i) = (6,3,1,1) there exist maximal G and shifted H reached from G by shifts with H strictly inside F, sizes 13 for G and 20 for F, and no ground permutation carrying G to F. |
| not_conjecture3 | The universal implication from maximality, reachability, shiftedness and H ⊆ F to G ≅ F is false. |
| not_lemma4 | The same universal implication restricted to r = 3 and i ∈ {0,1} is false. The witness uses t = 1 and i = 1. The lemma as printed in v3 has no larger lower bound on t. The example leaves t ≥ 2 open. |

[Proof and shift table](informal-proof.md) · [Statements](Challenge.lean) · [Definitions](ShiftExample.lean) · [Proofs](Solution.lean)

## Provenance

| Files | Origin and changes |
| --- | --- |
| Challenge.lean, ShiftExample.lean, Solution.lean | Written for this example. Independent copies of the same definitions allow separate imports. The three Challenge targets are intentional stubs. The proofs use Lean and Mathlib with no vendored proof code. |
| lean-toolchain, lakefile.toml, lake-manifest.json, comparator.json | [perfect-matching-diameter](https://github.com/wispiANt/lean-proofs/tree/38d67714853f76063e81831c9ba1c70c79833a7e/perfect-matching-diameter), Apache-2.0. Kept the toolchain and dependency pins, renamed the project and replaced the comparator target list. |
| README.md, informal-proof.md, formalization.yaml | Written for this package. The mathematical starting family is the balanced pair of linked cubes of [Balogh, Chen, Hendrey, Lund, Luo, Tompkins and Tran, p. 2](https://arxiv.org/pdf/2110.12708v2#page=2). Its maximality and size are known and checked here. |

PaperLib and LeanPool have related shift operations. See the pinned declarations in [formalization.yaml](formalization.yaml). No code from those projects is imported.

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The following reviews were separate from development checks. The Lean formalization was independently reviewed by Claude Opus 5.5 and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. The version supplied to Opus had the same Lean files and build inputs as this release. The version supplied to Astra had the same Lean files and build inputs as this release.

No human mathematical review is claimed.

## Verify

Use Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. From this folder run

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs/tree/38d67714853f76063e81831c9ba1c70c79833a7e) with the folder present, run

```sh
ruby --disable-gems scripts/validate-formalization.rb tokushige-shifts/formalization.yaml
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py tokushige-shifts
scripts/verify-comparator.sh tokushige-shifts
```

The probe requires PyYAML. The comparator uses Linux, bubblewrap and the release toolchain. All targets allow only propext, Classical.choice and Quot.sound.
