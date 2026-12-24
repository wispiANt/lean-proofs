# A starting-level ratio for semialternating paths is unbounded

William Evans and Noushin Saeedi conjecture in [Conjecture 4, p. 23](https://arxiv.org/pdf/1906.00191v1#page=23)
that the ratio of the largest to the smallest positive optimum over all
starting levels is bounded by a constant. Write L(i) for the maximum
size at starting level i. For integers C ≥ 1 and n > 3C,
the duals of the points (2ʲ, 4ʲ), 1 ≤ j ≤ 2n, with the first n red and the rest blue,
give two positive optima with L(n) = 2n > C L(2) and L(2) ≤ 6.

* `Evans.fixed` supplies a directed pseudoline crossing the whole arrangement.
  Both optimizations retain that path.
* `Evans.reoptimized` allows each selection its own path. The path need only
  cross the selected lines once each.

Size counts selected lines. The starting level counts selected lines
strictly below the path before the first selected crossing. The result
concerns Conjecture 4 alone. See the [proof](informal-proof.md).

## Verify

Use Lean v4.36.0 and [mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
Run `lake build` here. The two intentional placeholders in Challenge.lean
specify the targets. Solution.lean imports only Evans.lean directly.
From the [repository root](https://github.com/wispiANt/lean-proofs) run

```sh
python3 -I scripts/check-lean-sources.py evans
scripts/verify-comparator.sh evans
```

## Provenance

| Files | Origin | Changes and license |
| --- | --- | --- |
| Challenge.lean, Evans.lean, Solution.lean | Original formalization of the question and counterexample | Apache-2.0 under the repository license |
| Lean imports | Mathlib at the revision above | Unchanged dependency, Apache-2.0 |
| Package configuration | Lake and Comparator configuration for this project | Apache-2.0 |

No external proofs were copied or adapted. PaperLib's
[spoke theorem](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SimpleGraph/GeometricGraph/SpokeSet.lean#L593)
constructs spokes from a crossing family. It is independent of this argument.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the source statement, both path conventions and the Lean proofs.

No human mathematical review is claimed.
