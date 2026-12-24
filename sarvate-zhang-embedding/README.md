# Sarvate–Zhang embedding bounds and exact minima

A group-divisible triple system on `m` groups of size `n` and index `λ` has each cross-group pair in exactly `λ` blocks and no within-group pairs. The embedding problem asks for the fewest extra points needed to embed every such system into a balanced triple system of the same index. Blocks may repeat; the injection preserves block multiplicities.

We determine the least number of added points for every case left by Sarvate and Zhang (2024, §6): `m ≥ 3`, `m ≡ 1 or 3 (mod 6)`, `n ≡ 5 (mod 6)`, and `λ ≡ 1 or 5 (mod 6)`, allowing repeated blocks. The formula uses explicit branches at index one and group size five and an exact counting test otherwise. The full result is `SarvateZhang.exact_minimum`. The other eleven compared statements give the uniform upper bound, both strict inequalities against the published guesses, and named exact cases. The proof development also formalizes Bryant and Horsley’s proof of Lindner’s partial-Steiner-triple-system embedding theorem (their Theorem 7.5, in `BryantHorsley/`); that theorem is a dependency, not one of the twelve Comparator targets.

**Prior work.** At index one, Horsley (2014, Theorem 2) already gives an embedding with `(m−1)n+2` extra points when `m ≡ 1 (mod 6)`, `m ≥ 19`, or `m ≡ 3 (mod 6)`, `m ≥ 21`. With the edge and edge-colouring bounds this gives the exact index-one value for `n ≤ m` in those ranges. Repeating the leave fill gives the same upper bound at higher index, so it already refutes both guesses in the covered ranges. For five-point groups in those ranges where both small-size tests fail, the lower bound in §2 of `informal-proof.md` makes this value exact as well. This package gives the bound for all group counts and determines the minimum in every case; see §3 of `informal-proof.md` for the precise overlap. We did not locate a prior complete minimum formula or an earlier formalization of these embedding statements; this is not a claim of priority.

**Build and check.** The Lean toolchain and Mathlib revision are pinned by `lean-toolchain` and `lake-manifest.json`. Run `lake build` to build both entries. To check statement agreement and replay the solution proofs, use the separate Lean Comparator with the supplied `comparator.json`. Lean reports the twelve expected proof placeholders when building the challenge entry.

**Vendored code.** The files below come from [Traverso’s Steiner triple system code](https://github.com/jtraverso/counting-steiner-triple-systems/commit/52fda83038df7442c576e17edffba591db703cb8) under Apache-2.0. We extracted the dependencies of `STS.sts_exists_iff` and adjusted imports to use local modules. In `Construction.lean`, modular addition on `Fin n` supplies a Latin square in place of the counting bound. See [LICENSE](SarvateZhang/Vendor/LICENSE) and [NOTICE](SarvateZhang/Vendor/NOTICE).

| Upstream file | Local file |
| --- | --- |
| `RequestProject/Basic.lean` | `SarvateZhang/Vendor/Basic.lean` |
| `RequestProject/Construction.lean` | `SarvateZhang/Vendor/Construction.lean` |
| `RequestProject/Core.lean` | `SarvateZhang/Vendor/Core.lean` |
| `RequestProject/Defs.lean` | `SarvateZhang/Vendor/Defs.lean` |
| `RequestProject/Explicit.lean` | `SarvateZhang/Vendor/Explicit.lean` |
| `RequestProject/ExplicitData.lean` | `SarvateZhang/Vendor/ExplicitData.lean` |
| `RequestProject/NatBits.lean` | `SarvateZhang/Vendor/NatBits.lean` |
| `RequestProject/STSKernel.lean` | `SarvateZhang/Vendor/STSKernel.lean` |
| `RequestProject/UpperBound.lean` | `SarvateZhang/Vendor/UpperBound.lean` |

**Related formalizations.** [`PALOMAR-2026-10-22-000017`, v2](https://palomar-registry.org/entry?id=PALOMAR-2026-10-22-000017&version=2) (Traverso, *Counting Steiner triple systems*): the vendored code is adapted from it. [`PALOMAR-2026-10-28-000003`](https://palomar-registry.org/entry?id=PALOMAR-2026-10-28-000003&version=1) (Traverso, *Kirkman’s theorem on Steiner triple systems*): the same existence statement, formalized separately; not reused.

**Author:** wispiANt.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

AI review covered the Lean statements and their correspondence with the companion write-up.

No human mathematical review is claimed.

## References

- Dinesh G. Sarvate and Li Zhang, “An Open Problem in Embedding,” *J. Combin. Math. Combin. Comput.* **121** (2024), 53–57. [10.61091/jcmcc121-05](https://doi.org/10.61091/jcmcc121-05).
- Daniel Horsley, “Small Embeddings of Partial Steiner Triple Systems,” *J. Combin. Des.* **22**(8) (2014), 343–365. [10.1002/jcd.21359](https://doi.org/10.1002/jcd.21359).
- Darryn Bryant and Daniel Horsley, “A proof of Lindner’s conjecture on embeddings of partial Steiner triple systems,” *J. Combin. Des.* **17**(1) (2009), 63–89. [10.1002/jcd.20189](https://doi.org/10.1002/jcd.20189).
- L. D. Andersen, A. J. W. Hilton and E. Mendelsohn, “Embedding Partial Steiner Triple Systems,” *Proc. London Math. Soc.* (3) **41**(3) (1980), 557–576. [10.1112/plms/s3-41.3.557](https://doi.org/10.1112/plms/s3-41.3.557).
- Darryn Bryant, “Embeddings of partial Steiner triple systems,” *J. Combin. Theory Ser. A* **106**(1) (2004), 77–108. [10.1016/j.jcta.2004.01.004](https://doi.org/10.1016/j.jcta.2004.01.004).
- Darryn Bryant, “A conjecture on small embeddings of partial Steiner triple systems,” *J. Combin. Des.* **10**(5) (2002), 313–321. [10.1002/jcd.10017](https://doi.org/10.1002/jcd.10017).
- Jean Doyen and Richard M. Wilson, “Embeddings of Steiner triple systems,” *Discrete Math.* **5**(3) (1973), 229–239. [10.1016/0012-365X(73)90139-8](https://doi.org/10.1016/0012-365X(73)90139-8).
- Richard M. Wilson, “Nonisomorphic Steiner triple systems,” *Math. Z.* **135**(4) (1974), 303–313. [10.1007/BF01215371](https://doi.org/10.1007/BF01215371).
- T. P. Kirkman, “On a problem in combinations,” *Cambridge and Dublin Math. J.* **2** (1847), 191–204.
- Th. Skolem, “On certain distributions of integers in pairs with given differences,” *Math. Scand.* **5** (1957), 57–68. [10.7146/math.scand.a-10490](https://doi.org/10.7146/math.scand.a-10490).
- Edward S. O’Keefe, “Verification of a Conjecture of Th. Skolem,” *Math. Scand.* **9** (1961), 80–82. [10.7146/math.scand.a-10624](https://doi.org/10.7146/math.scand.a-10624).
- Charles J. Colbourn, Dean G. Hoffman and Rolf Rees, “A new class of group divisible designs with block size three,” *J. Combin. Theory Ser. A* **59**(1) (1992), 73–89. [10.1016/0097-3165(92)90099-G](https://doi.org/10.1016/0097-3165(92)90099-G).
- Gerhard Stern, “Tripelsysteme mit Untersystemen,” *Arch. Math.* **33** (1979), 204–208. [10.1007/BF01222747](https://doi.org/10.1007/BF01222747).
- J. Wang and L. Yin, “A class of group divisible designs with block size three and index λ,” *Australas. J. Combin.* **46** (2010), 51–66. [Full text](https://ajc.maths.uq.edu.au/pdf/46/ajc_v46_p051.pdf).
- Darryn Bryant and Geoffrey Martin, “Small embeddings for partial triple systems of odd index,” *J. Combin. Theory Ser. A* **119**(2) (2012), 283–309. [10.1016/j.jcta.2011.09.008](https://doi.org/10.1016/j.jcta.2011.09.008).

[Repository root](../)
