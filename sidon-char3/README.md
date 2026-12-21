# Missing differences of a maximum Sidon set in characteristic 3

**Theorem.** Let V be a finite vector space over 𝔽₃ with |V| = n², and S ⊆ V a Sidon set with
|S| = n. Then 0 together with the nonzero vectors that are not differences of two elements of S
form a subgroup of V.

A Sidon set is one where a nonzero difference a − b of two of its elements determines a and b.
In a group of order n² such a set has at most about n elements; a set of size n misses exactly
n − 1 nonzero differences, and the theorem says these, with 0, form a subgroup.

**Context.** Huang, Tait and Won (*Sidon sets and 2-caps in 𝔽₃ⁿ*, Involve 12 (2019) 995–1003)
showed that the largest Sidon sets in 𝔽₃^d, d even, have size 3^{d/2} and asked (Question 3.7)
whether they are all affinely equivalent. Eberhard and Manners (*The apparent structure of
dense Sidon sets*, Electron. J. Combin. 30 (2023) P1.33, Conjecture 5.3) conjectured the same
subgroup property for Sidon sets of size p in 𝔽_p², p prime; its case p = 3 is immediate. The
theorem here extends the subgroup property from 𝔽₃² to every even dimension over 𝔽₃; it does
not address p > 3. It implies that every maximum Sidon set in
𝔽₃^{2k} is, after a linear change of coordinates, the graph of a planar function (not
formalized). Literature searches found no earlier statement of the general even-dimensional
result; this is not a claim of priority.

**Proof outline** (full write-up: `informal-proof.md`).
- In any abelian group of odd order n² with S Sidon of size n, the subgroup property holds as
  soon as every midpoint count #{s ∈ S : 2s − x ∈ S}, x ∉ S, is even
  (`SidonChar3.Proof.sub_notMem_diffs_of_parity`).
- In characteristic 3, s ↦ 2s − x is a fixed-point-free involution on those midpoints, so the
  counts are even (`SidonChar3.Proof.midpoint_even`).

**Files.**
- `Challenge.lean`: the statement (`SidonChar3.missing_add_subgroup`).
- `Solution.lean`: the statement proved by the library.
- `SidonChar3/Defs.lean`: the statement's definition of a Sidon set, repeated for the proof.
- `SidonChar3/Basic.lean`: the proof.
- `informal-proof.md`: the proof on paper.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification. Claude Fable 5.2 also contributed.

AI agent sessions (Claude Opus 5.5 working with Claude Fable 5.2, GPT-6.2 Astra,
GPT-6.2 Sol and Gemini 4 Neon) found the proof, wrote the informal write-up
and wrote this formalization, under human direction. A separate AI agent reviewed the
informal proof. See `formalization.yaml`.

[Repository root](../)
