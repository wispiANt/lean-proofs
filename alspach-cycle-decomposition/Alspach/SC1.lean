module

public import Alspach.SofG
public import Alspach.SCDec
public import Alspach.EvenEnc
public import Alspach.AsymChainLocal

@[expose] public section

/-!
# SC1: V Lemma 14 (`specialcase1`, arXiv:1204.3709 p. 7)

V Lemma 14: `n ≡ 4 (mod 6)`, `M_s = (3^{(5n-5)/3}, 5)`. V builds a `(3^{(5n-8)/3}, 4²)`-decomposition
of `⟨{1,2,3,4,6}⟩_n` whose two 4-cycles meet in exactly one vertex, adds Lemma 11's
`(M̄_s)`-decomposition of `K_n - ⟨{1,2,3,4,6}⟩_n`, and applies Lemma 13 (Asym Lemma 2.8, the
`(4,4)`-chain case) to turn the two 4-cycles into a 3-cycle and a 5-cycle.

* The circulant part: V's base cycles `(0,4,2,6), (2,3,5,8), (1,5,7), (3,4,7), (3,6,9), (4,5,6)`
  are a decomposition of the strip `J_4` (shape `s5`, V §6.1.3), and V's ten triangles
  `(x + 6i, y + 6i, z + 6i)` are, for each `i`, a translate by `4 + 6i` of a decomposition of `J_6`
  (both kernel-checked). Concatenation (`JFW.concat`) gives `J_{4+6k}`, and the fold
  (`JFW.fold_decomp`, separation by `SofG.sep_short`) gives `⟨{1,2,3,4,6}⟩_n`, `n = 4 + 6k ≥ 16`.
  The first base cycle is listed as `(6,0,4,2)` (the same cycle).
* `even_a28`: Asym 2.8 for even `n` on `{F} ∪ P` (EvenDefs), from `asym_2_8_local` on the
  encoding `enc F P` (EvenEnc) and `evenDecLoc_of_enc`, as `EvenAsym` does for 2.11 and 2.14.
* `sc1`: V Lemma 14, with V Lemma 11 (proved in KS34Main) as the hypothesis
  `KS34.Lemma11`. `M̄_s` is Lemma 11's list `shape n t q h = 3^{tn} 4^{qn} n^h`, `h ≥ 2`,
  `3t + 4q + h = ⌊(n-1)/2⌋ - 5`; the output is an even decomposition `{F} ∪ cs` of `K_n`
  (`n` is even) with lengths a permutation of `M̄_s ++ 3^{(5n-5)/3} ++ (5)`.
-/

namespace Alspach

namespace SC1

open Finset

/-! ## The strip `J_{4+6k}` of shape `s5` -/

section Strip

open Alspach.JFW

/-- V Lemma 14, the first set of cycles (`(0,4,2,6)` written from `6`). -/
def base : List (List ℕ) := [[6, 0, 4, 2], [2, 3, 5, 8], [1, 5, 7], [3, 4, 7], [3, 6, 9], [4, 5, 6]]

/-- V Lemma 14, the ten triangles for `i = 0`, translated by `-4`. -/
def block : List (List ℕ) :=
  [[0, 4, 6], [1, 5, 7], [2, 4, 8], [2, 3, 6], [3, 7, 9], [3, 4, 5], [5, 8, 11], [5, 6, 9],
    [6, 7, 8], [4, 7, 10]]

theorem base_dec : IsDecomp (edges .s5 4) base := isDecomp_strip (by decide +kernel)

theorem block_dec : IsDecomp (edges .s5 6) block := isDecomp_strip (by decide +kernel)

theorem strip (k : ℕ) : ∃ T : List (List ℕ),
    IsDecomp (edges .s5 (4 + 6 * k)) ([6, 0, 4, 2] :: [2, 3, 5, 8] :: T) ∧
      T.map List.length = List.replicate (4 + 10 * k) 3 := by
  induction k with
  | zero => exact ⟨[[1, 5, 7], [3, 4, 7], [3, 6, 9], [4, 5, 6]], base_dec, rfl⟩
  | succ k ih =>
    obtain ⟨T, hT, hl⟩ := ih
    obtain ⟨hd, -⟩ := concat hT block_dec
    refine ⟨T ++ block.map (List.map (fun v => 4 + 6 * k + v)), ?_, ?_⟩
    · rw [show 4 + 6 * (k + 1) = 4 + 6 * k + 6 by ring]
      exact hd
    · rw [List.map_append, map_length_map, hl,
        show block.map List.length = List.replicate 10 3 from rfl, List.replicate_append_replicate]
      rw [show 4 + 10 * k + 10 = 4 + 10 * (k + 1) by ring]

/-- The fold: `⟨{1,2,3,4,6}⟩_n`, `n = 4 + 6k ≥ 13`, decomposes into the two 4-cycles
`(6,0,4,2)`, `(2,3,5,8)` and `4 + 10k` triangles. -/
theorem circ (k : ℕ) (hk : 2 ≤ k) [NeZero (4 + 6 * k)] : ∃ T : List (List (ZMod (4 + 6 * k))),
    IsDecomp (circulant (4 + 6 * k) {1, 2, 3, 4, 6})
      (([6, 0, 4, 2] : List ℕ).map (fold (4 + 6 * k)) ::
        ([2, 3, 5, 8] : List ℕ).map (fold (4 + 6 * k)) :: T) ∧
      T.map List.length = List.replicate (4 + 10 * k) 3 := by
  obtain ⟨T, hT, hl⟩ := strip k
  have hn : Shape.s5.minOrder ≤ 4 + 6 * k := by show 13 ≤ 4 + 6 * k; omega
  have hsep : ∀ c ∈ [6, 0, 4, 2] :: [2, 3, 5, 8] :: T, ∀ i < Shape.s5.width, i ∈ c →
      i + (4 + 6 * k) ∉ c := by
    intro c hc
    refine SofG.sep_short hn hT hc ?_
    rcases List.mem_cons.1 hc with rfl | hc
    · decide
    rcases List.mem_cons.1 hc with rfl | hc
    · decide
    have : c.length ∈ List.replicate (4 + 10 * k) 3 := by
      rw [← hl]; exact List.mem_map.2 ⟨c, hc, rfl⟩
    rw [List.eq_of_mem_replicate this]; omega
  obtain ⟨hd, -⟩ := fold_decomp hn hT hsep
  rw [differences_s5] at hd
  exact ⟨T.map (List.map (fold (4 + 6 * k))), hd, by rw [map_length_map, hl]⟩

end Strip

/-! ## Asym Lemma 2.8 for even `n`, the `(4,4)`-chain case (V Lemma 13) -/

section EvenA28

open EvEnc

variable {V : Type*} [DecidableEq V] [Fintype V] {F : Finset (Sym2 V)} {P : List (List V)}

/-- **V Lemma 13** (Asym 2.8 special case), `n` even: if the leave of the even packing `{F} ∪ P` is
the two 4-cycles `(x₁ x₂ x₃ c)` and `(c y₁ y₂ y₃)` meeting only in `c`, then there is an
`(M, 3, 5)`-decomposition `{F'} ∪ Q ∪ {D₁, D₂}` with `Q` of the lengths of `P`. -/
theorem even_a28 (hP : IsEvenPacking F P) {x : List V} {c : V} {y : List V}
    (hx : x.length = 3) (hy : y.length = 3) (hnd : (x ++ c :: y).Nodup)
    (hL : evenLeave F P = cyc (x ++ [c]) ∪ cyc (c :: y)) :
    ∃ (F' : Finset (Sym2 V)) (Q : List (List V)) (D₁ D₂ : List V),
      IsEvenDecomp F' (Q ++ [D₁, D₂]) ∧ Q.map List.length = P.map List.length ∧
      D₁.length = 3 ∧ D₂.length = 5 := by
  have hC : IsChain (leave (completeEdges (Option V)) (enc F P)) [4, 4] := by
    rw [leave_enc hP, hL, ← cycs_chain2, ← cycs_map_some]
    have hm : (chain2 x c y).map (List.map some) =
        chain2 (x.map some) (some c) (y.map some) := by
      simp [chain2]
    rw [hm, cycs_chain2]
    refine isChain_two_iff.2 ⟨x.map some, some c, y.map some, by simp [hx], by simp [hy],
      by simp [hx], by simp [hy], ?_, rfl⟩
    have := hnd.map (Option.some_injective V)
    simpa using this
  obtain ⟨Q, D₁, D₂, hdec, hl, h1, h2, hD1, hD2, hE⟩ :=
    asym_2_8_local (some '' (Set.univ : Set V)) (enc_packing hP)
      (leaveIn_enc hP (U := Set.univ) (fun _ _ _ _ => Set.mem_univ _))
      (m1 := 3) (m2 := 5) (le_refl 3) (by norm_num) (by norm_num)
      (fun h => absurd h (by norm_num)) hC
  obtain ⟨F', Q', D₁', D₂', hd, hl', h1', h2', -⟩ :=
    evenDecLoc_of_enc Set.univ hP ⟨Q, D₁, D₂, hdec, hl, h1, h2, hD1, hD2, hE⟩
  exact ⟨F', Q', D₁', D₂', hd, hl', h1', h2'⟩

end EvenA28

/-! ## V Lemma 14 -/

theorem natCast_nodup {n : ℕ} [NeZero n] {l : List ℕ} (hl : l.Nodup) (hb : ∀ v ∈ l, v < n) :
    (l.map (fun v : ℕ => (v : ZMod n))).Nodup :=
  hl.map_on fun a ha b hb' h => eq_of_natCast_eq (hb a ha) (hb b hb') h

/-- **V Lemma 14** (`specialcase1`), given V Lemma 11. `n ≡ 4 (mod 6)`, `n ≥ 16`; `M̄_s` is
Lemma 11's `3^{tn} 4^{qn} n^h` for `S = {1,2,3,4,6}` and `M_s = (3^{(5n-5)/3}, 5)`. Then `K_n` has
an `(M̄_s, M_s)`-decomposition (`n` even: a 1-factor `F` and cycles `cs`). -/
theorem sc1 (h11 : KS34.Lemma11) {n : ℕ} [NeZero n] (hn6 : n % 6 = 4) (hn : 16 ≤ n)
    {t q h : ℕ} (hh : 2 ≤ h) (hs : 3 * t + 4 * q + h = (n - 1) / 2 - 5) :
    ∃ (F : Finset (Sym2 (ZMod n))) (cs : List (List (ZMod n))), IsEvenDecomp F cs ∧
      (cs.map List.length).Perm
        (KS34.shape n t q h ++ List.replicate ((5 * n - 5) / 3) 3 ++ [5]) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 + 6 * k := ⟨n / 6, by omega⟩
  have hk : 2 ≤ k := by omega
  obtain ⟨T, hT, hTl⟩ := circ k hk
  -- Lemma 11 on `K_n - ⟨S⟩_n`
  have hD := h11 (4 + 6 * k) {1, 2, 3, 4, 6} t q h (by simp only [KS34.sets11]; exact List.mem_cons_of_mem _ (List.mem_cons.2 (Or.inl rfl)))
    (by intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega) hh
    (by rw [show ({1, 2, 3, 4, 6} : Finset ℕ).card = 5 by decide]; exact hs)
    (by rintro ⟨-, hS, -⟩; exact absurd hS (by decide))
  obtain ⟨F, cs, hFsub, -, hPM, hcs, hcl⟩ := hD
  have hgS : ∀ s ∈ ({1, 2, 3, 4, 6} : Finset ℕ), 1 ≤ s ∧ 2 * s ≤ 4 + 6 * k := by
    intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega
  obtain ⟨-, hall⟩ := H4.combine hgS (KS34.good_comp _) Finset.sdiff_disjoint.symm hFsub hT hcs
  have hU : ({1, 2, 3, 4, 6} : Finset ℕ) ∪ KS34.comp (4 + 6 * k) {1, 2, 3, 4, 6} =
      Icc 1 ((4 + 6 * k) / 2) := by
    rw [KS34.comp, Finset.union_sdiff_of_subset]
    intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; rw [Finset.mem_Icc]
    omega
  rw [hU, ← completeEdges_eq_circulant, List.cons_append, List.cons_append] at hall
  obtain ⟨hpack, hleave⟩ := SC.leave_two hall
  have hEP : IsEvenPacking F (T ++ cs) := ⟨hPM (by omega), hpack⟩
  set f := JFW.fold (4 + 6 * k) with hf
  have hL : evenLeave F (T ++ cs) =
      cyc (([6, 0, 4] : List ℕ).map f ++ [f 2]) ∪ cyc (f 2 :: ([3, 5, 8] : List ℕ).map f) := by
    ext e
    rw [Finset.mem_union, mem_cyc, mem_cyc]
    exact hleave e
  have hnd : (([6, 0, 4] : List ℕ).map f ++ f 2 :: ([3, 5, 8] : List ℕ).map f).Nodup := by
    have := natCast_nodup (n := 4 + 6 * k) (l := [6, 0, 4, 2, 3, 5, 8]) (by decide)
      (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega)
    exact this
  obtain ⟨F', Q, D₁, D₂, hdec, hQ, h1, h2⟩ := even_a28 hEP (by simp) (by simp) hnd hL
  refine ⟨F', Q ++ [D₁, D₂], hdec, ?_⟩
  have hfive : (5 * (4 + 6 * k) - 5) / 3 = (4 + 10 * k) + 1 := by omega
  have hr : List.replicate (4 + 10 * k + 1) 3 = List.replicate (4 + 10 * k) 3 ++ [3] :=
    List.replicate_succ' ..
  rw [List.map_append, hQ, List.map_append, hTl, hfive, hr]
  simp only [List.map_cons, List.map_nil, h1, h2]
  calc List.Perm (List.replicate (4 + 10 * k) 3 ++ cs.map List.length ++ [3, 5])
        (cs.map List.length ++ List.replicate (4 + 10 * k) 3 ++ [3, 5]) :=
        List.perm_append_comm.append_right _
    _ = cs.map List.length ++ (List.replicate (4 + 10 * k) 3 ++ [3]) ++ [5] := by simp
    List.Perm _
        (KS34.shape (4 + 6 * k) t q h ++ (List.replicate (4 + 10 * k) 3 ++ [3]) ++ [5]) :=
      (hcl.append_right _).append_right _

end SC1

end Alspach
