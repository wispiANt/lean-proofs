# Three distinct polytopes suffice for Alexandrov–Fenchel equality hardness

[Chan and Pak, §10.8, p. 29](https://arxiv.org/pdf/2309.05764v3#page=29) ask if the four distinct polytopes in their hardness result can be reduced to three. **Yes.** The repeated polytope in this construction has codimension one.

For even $n\ge4$, the input consists of three pairwise distinct compact convex polytopes $K,L,C$ in $\mathbb R^n$ containing the origin. Their dimensions are $n,n,n-1$. Write $C[n-2]$ for the remaining $n-2$ arguments of mixed volume. All three mixed volumes below are positive. The task is to decide

$$
 V(K,L,C[n-2])^2 = V(K,K,C[n-2]) V(L,L,C[n-2]).
$$

[ChanPak.three_polytope](Solution.lean) proves that any language in the polynomial hierarchy (PH) deciding this equality correctly on the promised inputs forces $\mathrm{PH}=\Sigma_j^p$ for a single finite $j$. Answers off the promise are unrestricted. A PH algorithm for the larger family with at most three distinct totally unimodular (TU) polytopes would work here too. To use it, decode the rows and write out the $n-2$ copies of $C$. Each block already contains $n$ columns, so this expansion costs polynomial time. This translation to explicit inequalities explains the restriction to the promised inputs. Lean proves the implication for the binary encoding below. The proof leaves PH noncollapse, the variant requiring three full-dimensional bodies and the separate Conjecture 10.1 outside its scope. Priority is undetermined.

## Reading the proof

[Challenge.lean](Challenge.lean) contains the independent statement and its definitions. It imports only Mathlib. [Solution.lean](Solution.lean) proves the target using [Hardness](ChanPak/Hardness.lean) and [BinaryWire](ChanPak/BinaryWire.lean). The [informal proof](informal-proof.md) explains the reduction from counting, the geometry and the running time.

Both entry points use the same polarization and wire definitions. The lemma `statement_iff` proves by reflexivity that the promise and bit test agree with the reduction. Both entry points give the recursive oracle transitions and hierarchy stable public names. In Solution, `aux_eq` checks every instruction by induction. The lemmas `run_eq` and `oracle_iff` preserve the machine and its time bound. Then `level_iff` and `ph_iff` identify the statement with PaperLib at every level and for the full hierarchy.

Each block gives two inequalities per body. A header stores six right sides from 0 to 3. Subsequent symbols record, for each coordinate, the positive and negative flags of each row. Each signed coordinate is optional. A symbol uses 13 bits, with one tag followed by six pairs, bodies in order and false row before true row. The header uses low bit first. A column uses positive flag first. Thus the dimension determines the repetitions without writing copies of the repeated system. The [matrix proof](ChanPak/Rows.lean) verifies total unimodularity. The code is injective on promised inputs, and a language rejecting all other strings satisfies the promise specification.

## Mathematical background

Chan and Pak prove the four-body bound in the paper cited above (§10.8, using Theorems 1.1 and 1.3). We use their extension ratios (§4.2) and comparison gadget (Lemma 7.3). Our proof bounds the cost of two continued fractions by averaging over common denominators. Compare their Proposition 8.5. For the later counting step, [Dittmer and Pak, §7.1, equation (7.1)](https://arxiv.org/abs/1802.06312v1) give a related formula for graph incidence orders. Here the upper elements represent triples, and interpolation recovers the number of perfect matchings.

## Provenance

| Files | Source and use | License |
|---|---|---|
| Solution.lean, ChanPak.lean, ChanPak/ and local parts of Challenge.lean | Project proofs and definitions. The marked-poset construction adapts Chan and Pak §§4, 7–8. | Apache-2.0 |
| Challenge.lean and the oracle and mixed-volume definitions in Solution.lean | [PaperLib](https://github.com/google-deepmind/formal-papers/tree/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib) at a83cc06f548cf3e81555fba2de928e8d66fbe8e5. Selected definitions from Geometry/Convex/MixedVolume/Basic, Computability/Complexity/PolynomialTime/Defs, Computability/Complexity/KarpReduction/Basic and Computability/CountingComplexity/{Oracle,OracleClasses}. Imports and namespaces assembled for standalone checking, with proofs omitted. The solution imports the original library for these notions, linear extensions, volume, machine computations and complexity theorems. | [Apache-2.0](LICENSE-PaperLib) |
| ChanPak/SystemsTU.lean and ChanPak/Rows.lean | Import the [Tau Ceti matrix criterion](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/LinearAlgebra/Matrix/Determinant/TotallyUnimodular.lean) at 8da081f38942c3b2b4930ac863f772106d6ef9d8. | Apache-2.0 |
| Throughout | [Mathlib](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) supplies measure theory, linear algebra, polynomial interpolation and Turing machines. | Apache-2.0 |

## Verify

Lean 4.37.0 and Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a are pinned. With the dependencies installed, run these commands from the [repository root](https://github.com/wispiANt/lean-proofs).

```sh
folder=chan-pak-three-polytopes
(cd "$folder" && lake exe cache get)
scripts/check-challenge.sh "$folder"
(cd "$folder" && lake build)
python3 -I scripts/axiom-probe.py "$folder"
scripts/verify-comparator.sh "$folder"
```

The challenge deliberately leaves the target open. The solution has no proof holes. Comparator checks the target against the independent statement. The permitted axioms are propext, Classical.choice and Quot.sound.

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development. No human mathematical review is claimed.
