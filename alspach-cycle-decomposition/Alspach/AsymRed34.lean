module

public import Alspach.AsymRed3233

@[expose] public section

/-!
# Asym Lemma 3.4, `n` odd

Bryant-Horsley 2010, Lemma 3.4 (p. 1269): if `2 ν₄(M) ≥ n - 5` and `K_n` has an
`(M, 3, 4, 4, 4)*`-decomposition, then it has an `(M, 5, 5, 5)*`-decomposition (here `n ≥ 9`).

Proof (the paper's, one change). Three 4-cycles `A`, `B`, `C` share a vertex `v` (pigeonhole,
`exists_vertex3`). Remove `A`, `B`: the leave is `A ∪ B`, `v` has degree 4, and `C` passes through `v`.
The paper makes the other vertices of degree 0 or 2 with one `(u, w)`-switch; here this is done by
2.15 steps away from vertices `u ≠ v` (`toOne`), which keep `v` and a 4-cycle through `v`
(`EquivOn` off `{u, w}`). The leave is then a `(3,5)`- or `(4,4)`-chain at `v` (`toXY`); a
`(4,4)`-chain `(a₁,a₂,a₃,v)·(v,b₁,b₂,b₃)` becomes a 3-cycle `X ∋ v` plus a 5-cycle `Y` by the
`(a₁, b₂)`-switch with origin `v`, whatever its terminus (`case44`). Finally add `Y`, remove a
3-cycle `Z` and a 4-cycle `C'' ∋ v`: the leave `X ∪ C'' ∪ Z` has 10 edges and `X`, `C''` meet at
`v`, so 2.16 (`reduce3`) gives two 5-cycles.
-/

namespace Alspach

namespace A3234

open Finset EF A31

section L34

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- 2.15 steps (isolated `w`, `u ≠ v` of degree `≥ 4`) down to excess 1, keeping `deg v = 4` and
a 4-cycle through `v`. -/
theorem toOne (v : V) (e : ℕ) (he : e ≤ Fintype.card V + 1) :
    ∀ X, 1 ≤ X → ∀ (P : List (List V)) (k : ℕ), IsPacking (completeEdges V) P →
      (leave (completeEdges V) P).card = e →
      (∀ x, Even (deg (leave (completeEdges V) P) x)) →
      deg (leave (completeEdges V) P) v = 4 →
      ex (leave (completeEdges V) P) = X → NComp (leave (completeEdges V) P) k →
      InCycle P v 4 →
      ∃ (P' : List (List V)) (k' : ℕ), IsPacking (completeEdges V) P' ∧
        P'.map List.length = P.map List.length ∧
        (leave (completeEdges V) P').card = e ∧
        deg (leave (completeEdges V) P') v = 4 ∧
        (∀ x, x ≠ v → deg (leave (completeEdges V) P') x = 0 ∨
          deg (leave (completeEdges V) P') x = 2) ∧
        NComp (leave (completeEdges V) P') k' ∧ InCycle P' v 4 := by
  intro X hX
  induction X, hX using Nat.le_induction with
  | base =>
    intro P k hP hcard hev hv hex hk hC
    obtain ⟨w, hw, h02⟩ := shape1 hev hex
    have hwv : w = v := by
      by_contra hne
      rcases h02 v (Ne.symm hne) with h | h <;> omega
    subst hwv
    exact ⟨P, k, hP, rfl, hcard, hw, h02, hk, hC⟩
  | succ X hX ih =>
    intro P k hP hcard hev hv hex hk hC
    have hu : ∃ u, u ≠ v ∧ 4 ≤ deg (leave (completeEdges V) P) u := by
      by_contra hno
      push_neg at hno
      have h3 : ex (leave (completeEdges V) P) = deg (leave (completeEdges V) P) v / 2 - 1 := by
        unfold ex
        exact Finset.sum_eq_single v
          (fun b _ hb => by
            have := hno b hb
            show deg (leave (completeEdges V) P) b / 2 - 1 = 0
            omega) (by simp)
      omega
    obtain ⟨u, huv, hu4⟩ := hu
    obtain ⟨w, hw⟩ := exists_iso (noLoop_leave P) hev (by omega) (by omega)
    obtain ⟨P', -, -, hP', hlen, hequiv, -, -, -, -, -, -, -, -, -, -, hdw, hdu, hdo, -, -, hiii⟩ :=
      asym_2_15_full hP (u := w) (v := u) (by omega)
    have hwu : w ≠ u := by rintro rfl; omega
    have hwv : w ≠ v := by rintro rfl; omega
    have hc' := card_leave_eq hP hP' hlen
    have hev' := even_step hdw hdu hdo hev
    have hex' := ex_step hwu hdo
    have hX' : ex (leave (completeEdges V) P') = X := by omega
    have hv' : deg (leave (completeEdges V) P') v = 4 := by
      rw [hdo v (Ne.symm hwv) (Ne.symm huv)]; exact hv
    have hC' : InCycle P' v 4 := hequiv.keepsOn v ⟨Ne.symm hwv, Ne.symm huv⟩ 4 hC
    rcases hiii hw k hk with hk' | hk'
    · obtain ⟨P'', k'', h1, h2, h3⟩ := ih P' k hP' (by omega) hev' hv' hX' hk' hC'
      exact ⟨P'', k'', h1, h2.trans hlen, h3⟩
    · obtain ⟨P'', k'', h1, h2, h3⟩ := ih P' (k + 1) hP' (by omega) hev' hv' hX' hk' hC'
      exact ⟨P'', k'', h1, h2.trans hlen, h3⟩

/-- The output of `toXY`: a decomposition `P' ++ [X, Y]`, `|X| = 3`, `|Y| = 5`, `v ∈ X`, and a
4-cycle of `P'` through `v`. -/
def XY (P : List (List V)) (v : V) : Prop :=
  ∃ (P' : List (List V)) (X Y : List V), IsDecomp (completeEdges V) (P' ++ [X, Y]) ∧
    P'.map List.length = P.map List.length ∧ X.length = 3 ∧ Y.length = 5 ∧ v ∈ X ∧
    InCycle P' v 4

/-- A `(4,4)`-chain `(a₁,a₂,a₃,v)·(v,b₁,b₂,b₃)`: the `(a₁, b₂)`-switch with origin `v` leaves a
3-cycle through `v` and a 5-cycle, whatever its terminus. -/
theorem case44 {P : List (List V)} (hP : IsPacking (completeEdges V) P) {a1 a2 a3 v b1 b2 b3 : V}
    (hnd : [a1, a2, a3, v, b1, b2, b3].Nodup)
    (hne : (edgesOf [[a1, a2, a3, v], [v, b1, b2, b3]]).Nodup)
    (hL : leave (completeEdges V) P = cycs [[a1, a2, a3, v], [v, b1, b2, b3]])
    (hC : InCycle P v 4) : XY P v := by
    have d_a1_a2 : a1 ≠ a2 := by intro h; subst h; simp at hnd
    have d_a2_a1 : a2 ≠ a1 := Ne.symm d_a1_a2
    have d_a1_a3 : a1 ≠ a3 := by intro h; subst h; simp at hnd
    have d_a3_a1 : a3 ≠ a1 := Ne.symm d_a1_a3
    have d_a1_v : a1 ≠ v := by intro h; subst h; simp at hnd
    have d_v_a1 : v ≠ a1 := Ne.symm d_a1_v
    have d_a1_b1 : a1 ≠ b1 := by intro h; subst h; simp at hnd
    have d_b1_a1 : b1 ≠ a1 := Ne.symm d_a1_b1
    have d_a1_b2 : a1 ≠ b2 := by intro h; subst h; simp at hnd
    have d_b2_a1 : b2 ≠ a1 := Ne.symm d_a1_b2
    have d_a1_b3 : a1 ≠ b3 := by intro h; subst h; simp at hnd
    have d_b3_a1 : b3 ≠ a1 := Ne.symm d_a1_b3
    have d_a2_a3 : a2 ≠ a3 := by intro h; subst h; simp at hnd
    have d_a3_a2 : a3 ≠ a2 := Ne.symm d_a2_a3
    have d_a2_v : a2 ≠ v := by intro h; subst h; simp at hnd
    have d_v_a2 : v ≠ a2 := Ne.symm d_a2_v
    have d_a2_b1 : a2 ≠ b1 := by intro h; subst h; simp at hnd
    have d_b1_a2 : b1 ≠ a2 := Ne.symm d_a2_b1
    have d_a2_b2 : a2 ≠ b2 := by intro h; subst h; simp at hnd
    have d_b2_a2 : b2 ≠ a2 := Ne.symm d_a2_b2
    have d_a2_b3 : a2 ≠ b3 := by intro h; subst h; simp at hnd
    have d_b3_a2 : b3 ≠ a2 := Ne.symm d_a2_b3
    have d_a3_v : a3 ≠ v := by intro h; subst h; simp at hnd
    have d_v_a3 : v ≠ a3 := Ne.symm d_a3_v
    have d_a3_b1 : a3 ≠ b1 := by intro h; subst h; simp at hnd
    have d_b1_a3 : b1 ≠ a3 := Ne.symm d_a3_b1
    have d_a3_b2 : a3 ≠ b2 := by intro h; subst h; simp at hnd
    have d_b2_a3 : b2 ≠ a3 := Ne.symm d_a3_b2
    have d_a3_b3 : a3 ≠ b3 := by intro h; subst h; simp at hnd
    have d_b3_a3 : b3 ≠ a3 := Ne.symm d_a3_b3
    have d_v_b1 : v ≠ b1 := by intro h; subst h; simp at hnd
    have d_b1_v : b1 ≠ v := Ne.symm d_v_b1
    have d_v_b2 : v ≠ b2 := by intro h; subst h; simp at hnd
    have d_b2_v : b2 ≠ v := Ne.symm d_v_b2
    have d_v_b3 : v ≠ b3 := by intro h; subst h; simp at hnd
    have d_b3_v : b3 ≠ v := Ne.symm d_v_b3
    have d_b1_b2 : b1 ≠ b2 := by intro h; subst h; simp at hnd
    have d_b2_b1 : b2 ≠ b1 := Ne.symm d_b1_b2
    have d_b1_b3 : b1 ≠ b3 := by intro h; subst h; simp at hnd
    have d_b3_b1 : b3 ≠ b1 := Ne.symm d_b1_b3
    have d_b2_b3 : b2 ≠ b3 := by intro h; subst h; simp at hnd
    have d_b3_b2 : b3 ≠ b2 := Ne.symm d_b2_b3
    have hcyc : ∀ {l : List V}, l.Nodup → 3 ≤ l.length → IsCycleList l := fun h1 h2 => ⟨h1, h2⟩
    have hav : s(a1, v) ∈ leave (completeEdges V) P := by
      rw [hL]; simp [mem_cycs, cycleEdges_cons, Sym2.eq_iff]
    have hbv : s(b2, v) ∉ leave (completeEdges V) P := by
      rw [hL]; simp [mem_cycs, cycleEdges_cons, Sym2.eq_iff, d_a1_a2, d_a2_a1, d_a1_a3, d_a3_a1, d_a1_v, d_v_a1, d_a1_b1, d_b1_a1, d_a1_b2, d_b2_a1, d_a1_b3, d_b3_a1, d_a2_a3, d_a3_a2, d_a2_v, d_v_a2, d_a2_b1, d_b1_a2, d_a2_b2, d_b2_a2, d_a2_b3, d_b3_a2, d_a3_v, d_v_a3, d_a3_b1, d_b1_a3, d_a3_b2, d_b2_a3, d_a3_b3, d_b3_a3, d_v_b1, d_b1_v, d_v_b2, d_b2_v, d_v_b3, d_b3_v, d_b1_b2, d_b2_b1, d_b1_b3, d_b3_b1, d_b2_b3, d_b3_b2]
    have hZ : InZ (leave (completeEdges V) P) a1 b2 v := ⟨d_v_a1, d_v_b2, Or.inl ⟨hav, hbv⟩⟩
    obtain ⟨P', hP', hlen, hequiv, hZt, htv, hL', -⟩ := switch_spec d_a1_b2 hP hZ
    generalize pairZ a1 b2 P v = t at hZt htv hL'
    have hC' : InCycle P' v 4 := hequiv.keepsOn v ⟨d_v_a1, d_v_b2⟩ 4 hC
    have hcard : (leave (completeEdges V) P).card = 8 := by
      rw [hL, card_cycs hne]; simp
    have key : t = a2 ∨ t = b1 ∨ t = b3 := by
      obtain ⟨hta1, htb2, hx⟩ := hZt
      by_contra hno
      push_neg at hno
      obtain ⟨hta2, htb1, htb3⟩ := hno
      have h1 : s(a1, t) ∉ leave (completeEdges V) P := by
        rw [hL]; simp [mem_cycs, cycleEdges_cons, Sym2.eq_iff, d_a1_a2, d_a2_a1, d_a1_a3, d_a3_a1, d_a1_v, d_v_a1, d_a1_b1, d_b1_a1, d_a1_b2, d_b2_a1, d_a1_b3, d_b3_a1, d_a2_a3, d_a3_a2, d_a2_v, d_v_a2, d_a2_b1, d_b1_a2, d_a2_b2, d_b2_a2, d_a2_b3, d_b3_a2, d_a3_v, d_v_a3, d_a3_b1, d_b1_a3, d_a3_b2, d_b2_a3, d_a3_b3, d_b3_a3, d_v_b1, d_b1_v, d_v_b2, d_b2_v, d_v_b3, d_b3_v, d_b1_b2, d_b2_b1, d_b1_b3, d_b3_b1, d_b2_b3, d_b3_b2, hta1, htb2, hta2, htb1, htb3, htv]
      have h2 : s(b2, t) ∉ leave (completeEdges V) P := by
        rw [hL]; simp [mem_cycs, cycleEdges_cons, Sym2.eq_iff, d_a1_a2, d_a2_a1, d_a1_a3, d_a3_a1, d_a1_v, d_v_a1, d_a1_b1, d_b1_a1, d_a1_b2, d_b2_a1, d_a1_b3, d_b3_a1, d_a2_a3, d_a3_a2, d_a2_v, d_v_a2, d_a2_b1, d_b1_a2, d_a2_b2, d_b2_a2, d_a2_b3, d_b3_a2, d_a3_v, d_v_a3, d_a3_b1, d_b1_a3, d_a3_b2, d_b2_a3, d_a3_b3, d_b3_a3, d_v_b1, d_b1_v, d_v_b2, d_b2_v, d_v_b3, d_b3_v, d_b1_b2, d_b2_b1, d_b1_b3, d_b3_b1, d_b2_b3, d_b3_b2, hta1, htb2, hta2, htb1, htb3, htv]
      rcases hx with ⟨h, -⟩ | ⟨h, -⟩
      · exact h1 h
      · exact h2 h
    have fin : ∀ X Y : List V, IsCycleList X → IsCycleList Y → X.length = 3 → Y.length = 5 →
        v ∈ X → leave (completeEdges V) P' ⊆ cycs [X, Y] → XY P v := by
      intro X Y hX hY hX3 hY5 hvX hsub
      have hlen' : (edgesOf [X, Y]).length ≤ (leave (completeEdges V) P').card := by
        rw [length_edgesOf, card_leave_eq hP hP' hlen, hcard]; simp [hX3, hY5]
      obtain ⟨hLeq, hnd'⟩ := RG.eq_of_sub_card hsub hlen'
      have hL2 : leave (completeEdges V) P' = cyc X ∪ cyc Y := by
        rw [hLeq]; show cycs [X, Y] = _; simp only [cycs_cons, cycs_nil, Finset.union_empty]
      exact ⟨P', X, Y, CL.decomp_of_leave_pair hP' hX hY (disj_of_nodup2 hnd') hL2, hlen, hX3,
        hY5, hvX, hC'⟩
    rcases key with h | h | h
    · rw [h] at hL'
      refine fin [v, b1, b2] [a2, a3, v, b3, b2] (hcyc (by simp [d_a1_a2, d_a2_a1, d_a1_a3, d_a3_a1, d_a1_v, d_v_a1, d_a1_b1, d_b1_a1, d_a1_b2, d_b2_a1, d_a1_b3, d_b3_a1, d_a2_a3, d_a3_a2, d_a2_v, d_v_a2, d_a2_b1, d_b1_a2, d_a2_b2, d_b2_a2, d_a2_b3, d_b3_a2, d_a3_v, d_v_a3, d_a3_b1, d_b1_a3, d_a3_b2, d_b2_a3, d_a3_b3, d_b3_a3, d_v_b1, d_b1_v, d_v_b2, d_b2_v, d_v_b3, d_b3_v, d_b1_b2, d_b2_b1, d_b1_b3, d_b3_b1, d_b2_b3, d_b3_b2]) (by simp))
          (hcyc (by simp [d_a1_a2, d_a2_a1, d_a1_a3, d_a3_a1, d_a1_v, d_v_a1, d_a1_b1, d_b1_a1, d_a1_b2, d_b2_a1, d_a1_b3, d_b3_a1, d_a2_a3, d_a3_a2, d_a2_v, d_v_a2, d_a2_b1, d_b1_a2, d_a2_b2, d_b2_a2, d_a2_b3, d_b3_a2, d_a3_v, d_v_a3, d_a3_b1, d_b1_a3, d_a3_b2, d_b2_a3, d_a3_b3, d_b3_a3, d_v_b1, d_b1_v, d_v_b2, d_b2_v, d_v_b3, d_b3_v, d_b1_b2, d_b2_b1, d_b1_b3, d_b3_b1, d_b2_b3, d_b3_b2]) (by simp)) rfl rfl (by simp) ?_
      intro e he
      rw [hL', Finset.mem_symmDiff, hL] at he
      simp only [mem_cycs, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, cycleEdges_cons, List.cons_append, List.nil_append, pe_cons_cons, pe_single,
        Finset.mem_insert, Finset.mem_singleton, false_or, or_assoc, exists_false] at he ⊢
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Sym2.eq_iff, d_a1_a2, d_a2_a1, d_a1_a3, d_a3_a1, d_a1_v, d_v_a1, d_a1_b1, d_b1_a1, d_a1_b2, d_b2_a1, d_a1_b3, d_b3_a1, d_a2_a3, d_a3_a2, d_a2_v, d_v_a2, d_a2_b1, d_b1_a2, d_a2_b2, d_b2_a2, d_a2_b3, d_b3_a2, d_a3_v, d_v_a3, d_a3_b1, d_b1_a3, d_a3_b2, d_b2_a3, d_a3_b3, d_b3_a3, d_v_b1, d_b1_v, d_v_b2, d_b2_v, d_v_b3, d_b3_v, d_b1_b2, d_b2_b1, d_b1_b3, d_b3_b1, d_b2_b3, d_b3_b2] at h2 ⊢
      · rcases h1 with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff, d_a1_a2, d_a2_a1, d_a1_a3, d_a3_a1, d_a1_v, d_v_a1, d_a1_b1, d_b1_a1, d_a1_b2, d_b2_a1, d_a1_b3, d_b3_a1, d_a2_a3, d_a3_a2, d_a2_v, d_v_a2, d_a2_b1, d_b1_a2, d_a2_b2, d_b2_a2, d_a2_b3, d_b3_a2, d_a3_v, d_v_a3, d_a3_b1, d_b1_a3, d_a3_b2, d_b2_a3, d_a3_b3, d_b3_a3, d_v_b1, d_b1_v, d_v_b2, d_b2_v, d_v_b3, d_b3_v, d_b1_b2, d_b2_b1, d_b1_b3, d_b3_b1, d_b2_b3, d_b3_b2] at h2 ⊢
    · rw [h] at hL'
      refine fin [v, b2, b3] [a1, a2, a3, v, b1] (hcyc (by simp [d_a1_a2, d_a2_a1, d_a1_a3, d_a3_a1, d_a1_v, d_v_a1, d_a1_b1, d_b1_a1, d_a1_b2, d_b2_a1, d_a1_b3, d_b3_a1, d_a2_a3, d_a3_a2, d_a2_v, d_v_a2, d_a2_b1, d_b1_a2, d_a2_b2, d_b2_a2, d_a2_b3, d_b3_a2, d_a3_v, d_v_a3, d_a3_b1, d_b1_a3, d_a3_b2, d_b2_a3, d_a3_b3, d_b3_a3, d_v_b1, d_b1_v, d_v_b2, d_b2_v, d_v_b3, d_b3_v, d_b1_b2, d_b2_b1, d_b1_b3, d_b3_b1, d_b2_b3, d_b3_b2]) (by simp))
          (hcyc (by simp [d_a1_a2, d_a2_a1, d_a1_a3, d_a3_a1, d_a1_v, d_v_a1, d_a1_b1, d_b1_a1, d_a1_b2, d_b2_a1, d_a1_b3, d_b3_a1, d_a2_a3, d_a3_a2, d_a2_v, d_v_a2, d_a2_b1, d_b1_a2, d_a2_b2, d_b2_a2, d_a2_b3, d_b3_a2, d_a3_v, d_v_a3, d_a3_b1, d_b1_a3, d_a3_b2, d_b2_a3, d_a3_b3, d_b3_a3, d_v_b1, d_b1_v, d_v_b2, d_b2_v, d_v_b3, d_b3_v, d_b1_b2, d_b2_b1, d_b1_b3, d_b3_b1, d_b2_b3, d_b3_b2]) (by simp)) rfl rfl (by simp) ?_
      intro e he
      rw [hL', Finset.mem_symmDiff, hL] at he
      simp only [mem_cycs, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, cycleEdges_cons, List.cons_append, List.nil_append, pe_cons_cons, pe_single,
        Finset.mem_insert, Finset.mem_singleton, false_or, or_assoc, exists_false] at he ⊢
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Sym2.eq_iff, d_a1_a2, d_a2_a1, d_a1_a3, d_a3_a1, d_a1_v, d_v_a1, d_a1_b1, d_b1_a1, d_a1_b2, d_b2_a1, d_a1_b3, d_b3_a1, d_a2_a3, d_a3_a2, d_a2_v, d_v_a2, d_a2_b1, d_b1_a2, d_a2_b2, d_b2_a2, d_a2_b3, d_b3_a2, d_a3_v, d_v_a3, d_a3_b1, d_b1_a3, d_a3_b2, d_b2_a3, d_a3_b3, d_b3_a3, d_v_b1, d_b1_v, d_v_b2, d_b2_v, d_v_b3, d_b3_v, d_b1_b2, d_b2_b1, d_b1_b3, d_b3_b1, d_b2_b3, d_b3_b2] at h2 ⊢
      · rcases h1 with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff, d_a1_a2, d_a2_a1, d_a1_a3, d_a3_a1, d_a1_v, d_v_a1, d_a1_b1, d_b1_a1, d_a1_b2, d_b2_a1, d_a1_b3, d_b3_a1, d_a2_a3, d_a3_a2, d_a2_v, d_v_a2, d_a2_b1, d_b1_a2, d_a2_b2, d_b2_a2, d_a2_b3, d_b3_a2, d_a3_v, d_v_a3, d_a3_b1, d_b1_a3, d_a3_b2, d_b2_a3, d_a3_b3, d_b3_a3, d_v_b1, d_b1_v, d_v_b2, d_b2_v, d_v_b3, d_b3_v, d_b1_b2, d_b2_b1, d_b1_b3, d_b3_b1, d_b2_b3, d_b3_b2] at h2 ⊢
    · rw [h] at hL'
      refine fin [v, b1, b2] [a1, a2, a3, v, b3] (hcyc (by simp [d_a1_a2, d_a2_a1, d_a1_a3, d_a3_a1, d_a1_v, d_v_a1, d_a1_b1, d_b1_a1, d_a1_b2, d_b2_a1, d_a1_b3, d_b3_a1, d_a2_a3, d_a3_a2, d_a2_v, d_v_a2, d_a2_b1, d_b1_a2, d_a2_b2, d_b2_a2, d_a2_b3, d_b3_a2, d_a3_v, d_v_a3, d_a3_b1, d_b1_a3, d_a3_b2, d_b2_a3, d_a3_b3, d_b3_a3, d_v_b1, d_b1_v, d_v_b2, d_b2_v, d_v_b3, d_b3_v, d_b1_b2, d_b2_b1, d_b1_b3, d_b3_b1, d_b2_b3, d_b3_b2]) (by simp))
          (hcyc (by simp [d_a1_a2, d_a2_a1, d_a1_a3, d_a3_a1, d_a1_v, d_v_a1, d_a1_b1, d_b1_a1, d_a1_b2, d_b2_a1, d_a1_b3, d_b3_a1, d_a2_a3, d_a3_a2, d_a2_v, d_v_a2, d_a2_b1, d_b1_a2, d_a2_b2, d_b2_a2, d_a2_b3, d_b3_a2, d_a3_v, d_v_a3, d_a3_b1, d_b1_a3, d_a3_b2, d_b2_a3, d_a3_b3, d_b3_a3, d_v_b1, d_b1_v, d_v_b2, d_b2_v, d_v_b3, d_b3_v, d_b1_b2, d_b2_b1, d_b1_b3, d_b3_b1, d_b2_b3, d_b3_b2]) (by simp)) rfl rfl (by simp) ?_
      intro e he
      rw [hL', Finset.mem_symmDiff, hL] at he
      simp only [mem_cycs, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, cycleEdges_cons, List.cons_append, List.nil_append, pe_cons_cons, pe_single,
        Finset.mem_insert, Finset.mem_singleton, false_or, or_assoc, exists_false] at he ⊢
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Sym2.eq_iff, d_a1_a2, d_a2_a1, d_a1_a3, d_a3_a1, d_a1_v, d_v_a1, d_a1_b1, d_b1_a1, d_a1_b2, d_b2_a1, d_a1_b3, d_b3_a1, d_a2_a3, d_a3_a2, d_a2_v, d_v_a2, d_a2_b1, d_b1_a2, d_a2_b2, d_b2_a2, d_a2_b3, d_b3_a2, d_a3_v, d_v_a3, d_a3_b1, d_b1_a3, d_a3_b2, d_b2_a3, d_a3_b3, d_b3_a3, d_v_b1, d_b1_v, d_v_b2, d_b2_v, d_v_b3, d_b3_v, d_b1_b2, d_b2_b1, d_b1_b3, d_b3_b1, d_b2_b3, d_b3_b2] at h2 ⊢
      · rcases h1 with rfl | rfl | rfl | rfl <;> simp [Sym2.eq_iff, d_a1_a2, d_a2_a1, d_a1_a3, d_a3_a1, d_a1_v, d_v_a1, d_a1_b1, d_b1_a1, d_a1_b2, d_b2_a1, d_a1_b3, d_b3_a1, d_a2_a3, d_a3_a2, d_a2_v, d_v_a2, d_a2_b1, d_b1_a2, d_a2_b2, d_b2_a2, d_a2_b3, d_b3_a2, d_a3_v, d_v_a3, d_a3_b1, d_b1_a3, d_a3_b2, d_b2_a3, d_a3_b3, d_b3_a3, d_v_b1, d_b1_v, d_v_b2, d_b2_v, d_v_b3, d_b3_v, d_b1_b2, d_b2_b1, d_b1_b3, d_b3_b1, d_b2_b3, d_b3_b2] at h2 ⊢

/-- One vertex `v` of degree 4, the others 0 or 2, 8 edges: a `(3,5)`-chain at `v` is `X ∪ Y`
already; a `(4,4)`-chain goes through `case44`. -/
theorem toXY {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hcard : (leave (completeEdges V) P).card = 8) {v : V}
    (hv : deg (leave (completeEdges V) P) v = 4)
    (h02 : ∀ x, x ≠ v → deg (leave (completeEdges V) P) x = 0 ∨
      deg (leave (completeEdges V) P) x = 2)
    {k : ℕ} (hk : NComp (leave (completeEdges V) P) k) (hC : InCycle P v 4) : XY P v := by
  have h3 := three_mul_le_card (noLoop_leave P) hv h02 hk
  obtain ⟨x, y, B, hnd, hch, -, -, -, hLe, hBk⟩ :=
    classify_one_deg4_ncomp (noLoop_leave P) hv h02 hk
  have hB : B = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hB
  have hL : leave (completeEdges V) P = cycs (chain2 x v y) := by
    rw [hLe, cycs_nil, Finset.union_empty]
  have hX := hch.isCycle (x ++ [v]) (by simp [chain2])
  have hY := hch.isCycle (v :: y) (by simp [chain2])
  have hne := hch.nodup_edgesOf
  have hc8 : (x ++ [v]).length + (v :: y).length = 8 := by
    rw [← hcard, hL, card_cycs hne]; simp [chain2]
  have hL2 : leave (completeEdges V) P = cyc (x ++ [v]) ∪ cyc (v :: y) := by
    rw [hL]; simp only [chain2, cycs_cons, cycs_nil, Finset.union_empty]
  have hdisj : Disjoint (cyc (x ++ [v])) (cyc (v :: y)) := disj_of_nodup2 hne
  have hx3 := hX.2
  have hy3 := hY.2
  by_cases h35 : (x ++ [v]).length = 3
  · exact ⟨P, x ++ [v], v :: y, CL.decomp_of_leave_pair hP hX hY hdisj hL2, rfl, h35,
      by omega, by simp, hC⟩
  by_cases h53 : (v :: y).length = 3
  · exact ⟨P, v :: y, x ++ [v], CL.decomp_of_leave_pair hP hY hX hdisj.symm
      (by rw [hL2, Finset.union_comm]), rfl, h53, by omega, by simp, hC⟩
  have hx : x.length = 3 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at h35 h53 hc8 hx3 hy3
    omega
  have hy : y.length = 3 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at h35 h53 hc8 hx3 hy3
    omega
  obtain ⟨a1, a2, a3, rfl⟩ := List.length_eq_three.1 hx
  obtain ⟨b1, b2, b3, rfl⟩ := List.length_eq_three.1 hy
  exact case44 hP (by simpa only [List.cons_append, List.nil_append] using hnd)
    (by simpa only [chain2, List.cons_append, List.nil_append] using hne)
    (by rw [hL]; simp only [chain2, List.cons_append, List.nil_append]) hC

theorem sum_countP_mem {F : List (List V)} (hF : ∀ c ∈ F, c.Nodup) :
    ∑ v, F.countP (fun c => decide (v ∈ c)) = (F.map List.length).sum := by
  induction F with
  | nil => simp
  | cons c F ih =>
    have hc : ∑ v : V, (if v ∈ c then 1 else 0) = c.length := by
      rw [Finset.sum_boole, Nat.cast_id]
      have : (Finset.univ.filter (fun v => v ∈ c)) = c.toFinset := by ext; simp
      rw [this, List.toFinset_card_of_nodup (hF c List.mem_cons_self)]
    simp only [List.countP_cons, decide_eq_true_eq, Finset.sum_add_distrib, List.map_cons,
      List.sum_cons]
    rw [ih (fun d hd => hF d (List.mem_cons_of_mem _ hd)), hc]
    ring

/-- Pigeonhole: more than `2n` vertex occurrences put some vertex in three of the cycles. -/
theorem exists_vertex3 {F : List (List V)} (hF : ∀ c ∈ F, c.Nodup)
    (hlen : 2 * Fintype.card V < (F.map List.length).sum) :
    ∃ v, 3 ≤ F.countP (fun c => decide (v ∈ c)) := by
  by_contra hno
  push_neg at hno
  have h := sum_countP_mem hF
  have h2 : ∑ v : V, F.countP (fun c => decide (v ∈ c)) ≤ ∑ _v : V, 2 :=
    Finset.sum_le_sum (fun v _ => by have := hno v; omega)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  omega

theorem mem_erase_of_sublist3 {α : Type*} [BEq α] [LawfulBEq α] {T : List α} {X Y Z : α}
    (h : [X, Y, Z].Sublist T) : X ∈ T ∧ Y ∈ T.erase X ∧ Z ∈ (T.erase X).erase Y := by
  refine ⟨h.subset (by simp), ?_, ?_⟩
  · have h2 := h.erase X
    simp only [List.erase_cons_head] at h2
    exact h2.subset (by simp)
  · have h2 := (h.erase X).erase Y
    simp only [List.erase_cons_head] at h2
    exact h2.subset (by simp)

/-- **Asym Lemma 3.4** (`n` odd, `n ≥ 9`). If `2 ν₄(M) ≥ n - 5` and `K_n` has an
`(M, 3, 4, 4, 4)*`-decomposition `P ++ [A, B, C, D]` (`M` the lengths of `P`), then it has an
`(M, 5, 5, 5)*`-decomposition `Q ++ [D₁, D₂, D₃]`. -/
theorem asym_3_4 {P : List (List V)} {A B C D : List V}
    (hD : IsDecomp (completeEdges V) (P ++ [A, B, C, D]))
    (hA : A.length = 3) (hB : B.length = 4) (hC : C.length = 4) (hDl : D.length = 4)
    (hnu : Fintype.card V ≤ 2 * (P.map List.length).count 4 + 5) (hn : 9 ≤ Fintype.card V) :
    ∃ (Q : List (List V)) (D₁ D₂ D₃ : List V), IsDecomp (completeEdges V) (Q ++ [D₁, D₂, D₃]) ∧
      Q.map List.length = P.map List.length ∧ D₁.length = 5 ∧ D₂.length = 5 ∧
      D₃.length = 5 := by
  set T := P ++ [A, B, C, D] with hT
  have hTl : T.map List.length = P.map List.length ++ [3, 4, 4, 4] := by
    simp [hT, hA, hB, hC, hDl]
  set F := T.filter (fun c => decide (c.length = 4)) with hF
  have hFl : ∀ c ∈ F, c.length = 4 := fun c hc => by
    simpa [hF] using (List.mem_filter.1 hc).2
  have hFn : F.length = (P.map List.length).count 4 + 3 := by
    rw [hF, ← List.countP_eq_length_filter, countP_eq_count, hTl, List.count_append]
    simp
  have hsum : 2 * Fintype.card V < (F.map List.length).sum := by
    rw [sum_map_const hFl, hFn]; omega
  obtain ⟨v, hv3⟩ := exists_vertex3
    (fun c hc => nodup_of_mem hD (List.filter_sublist.subset hc)) hsum
  set G := F.filter (fun c => decide (v ∈ c)) with hG
  have hGn : 3 ≤ G.length := by rw [hG, ← List.countP_eq_length_filter]; exact hv3
  obtain ⟨A', B', C', G', hGe⟩ : ∃ A' B' C' G', G = A' :: B' :: C' :: G' := by
    rcases h : G with _ | ⟨A', _ | ⟨B', _ | ⟨C', G'⟩⟩⟩
    · rw [h] at hGn; simp at hGn
    · rw [h] at hGn; simp at hGn
    · rw [h] at hGn; simp at hGn
    · exact ⟨A', B', C', G', rfl⟩
  have hGF : G.Sublist F := List.filter_sublist
  have hmemG : ∀ c ∈ G, c.length = 4 ∧ v ∈ c := fun c hc =>
    ⟨hFl c (hGF.subset hc), by simpa [hG] using (List.mem_filter.1 hc).2⟩
  have hA' := hmemG A' (by rw [hGe]; simp)
  have hB' := hmemG B' (by rw [hGe]; simp)
  have hC' := hmemG C' (by rw [hGe]; simp)
  have hsub : [A', B', C'].Sublist T := by
    have h1 : [A', B', C'].Sublist G := by
      rw [hGe]; exact List.sublist_append_left [A', B', C'] G'
    exact (h1.trans hGF).trans List.filter_sublist
  obtain ⟨hA'T, hB'T, hC'T⟩ := mem_erase_of_sublist3 hsub
  set P1 := (T.erase A').erase B' with hP1def
  have hp := perm2 hA'T hB'T
  have hD1 : IsDecomp (completeEdges V) (P1 ++ [A', B']) :=
    isDecomp_perm hD (hp.trans (List.perm_append_comm (l₁ := [A', B']) (l₂ := P1)))
  obtain ⟨hP1, hcyc, hnd, hL⟩ := split_decomp hD1
  have hdeg : ∀ x, deg (leave (completeEdges V) P1) x =
      2 * ((if x ∈ A' then 1 else 0) + (if x ∈ B' then 1 else 0)) := fun x => by
    rw [hL, deg_cycs hcyc hnd, countP_mem_cons, countP_mem_cons, List.countP_nil]; omega
  have hcard8 : (leave (completeEdges V) P1).card = 8 := by
    rw [hL, card_cycs hnd]; simp [hA'.1, hB'.1]
  have hev : ∀ x, Even (deg (leave (completeEdges V) P1) x) := fun x => by
    rw [hdeg x]; exact even_two_mul _
  have hv4 : deg (leave (completeEdges V) P1) v = 4 := by
    rw [hdeg v, if_pos hA'.2, if_pos hB'.2]
  have hk1 : NComp (leave (completeEdges V) P1) 1 := by
    rw [hL]
    have : cycs [A', B'] = cyc A' ∪ cyc B' := by
      simp only [cycs_cons, cycs_nil, Finset.union_empty]
    rw [this]
    exact EF.ncomp_one (oneComp_union (oneComp_cyc (hcyc A' (by simp)))
      (oneComp_cyc (hcyc B' (by simp))) (exists_edge_of_mem (hcyc A' (by simp)) hA'.2)
      (exists_edge_of_mem (hcyc B' (by simp)) hB'.2))
  have hC1 : InCycle P1 v 4 := ⟨C', hC'T, hC'.1, hC'.2⟩
  have hX1 : 1 ≤ ex (leave (completeEdges V) P1) := by
    have := single_le_ex (leave (completeEdges V) P1) v; omega
  obtain ⟨P2, k2, hP2, hlen2, hcard2, hv2, h022, hk2, hC2⟩ :=
    toOne v 8 (by omega) _ hX1 P1 1 hP1 hcard8 hev hv4 rfl hk1 hC1
  obtain ⟨P3, X, Y, hD3, hlen3, hX3, hY5, hvX, C3, hC3P3, hC3l, hvC3⟩ :=
    toXY hP2 hcard2 hv2 h022 hk2 hC2
  have hTp : (T.map List.length).Perm (4 :: 4 :: P1.map List.length) := by
    have := hp.map List.length
    simpa [hA'.1, hB'.1] using this
  have hP3l : P3.map List.length = P1.map List.length := hlen3.trans hlen2
  have hZ : 0 < P3.countP (fun c => decide (c.length = 3)) := by
    rw [countP_eq_count, hP3l]
    have := hTp.count_eq 3
    rw [hTl] at this
    simp at this
    omega
  obtain ⟨Z, hZP3, hZ3⟩ := List.countP_pos_iff.1 hZ
  have hZ3' : Z.length = 3 := by simpa using hZ3
  have hZC : Z ≠ C3 := fun h => by rw [h] at hZ3'; omega
  have hp3 := perm2 hC3P3 ((List.mem_erase_of_ne hZC).2 hZP3)
  set R := (P3.erase C3).erase Z with hRdef
  have hpd : (P3 ++ [X, Y]).Perm ((R ++ [Y]) ++ [X, C3, Z]) := by
    refine (hp3.append_right _).trans ?_
    rw [List.perm_iff_count]
    intro a
    simp only [List.cons_append, List.count_cons, List.count_append, List.count_nil]
    ring
  have hRl : (R.map List.length).Perm (P.map List.length) := by
    have h1 : (P3.map List.length).Perm (4 :: 3 :: R.map List.length) := by
      have := hp3.map List.length
      simpa [hC3l, hZ3'] using this
    rw [hP3l] at h1
    have h2 : (T.map List.length).Perm (4 :: 4 :: 4 :: 3 :: R.map List.length) :=
      hTp.trans ((h1.cons 4).cons 4)
    rw [hTl] at h2
    have h3 : (P.map List.length ++ [3, 4, 4, 4]).Perm (R.map List.length ++ [3, 4, 4, 4]) := by
      refine h2.trans ?_
      rw [List.perm_iff_count]
      intro a
      simp only [List.cons_append, List.count_cons, List.count_append, List.count_nil]
      ring
    exact ((List.perm_append_right_iff _).1 h3).symm
  have hGoal : Goal (P ++ [Y]) 5 5 :=
    reduce3 (isDecomp_perm hD3 hpd)
      (by rw [List.map_append, List.map_append]; exact hRl.append_right _) ⟨v, hvX, hvC3⟩
      (by rw [hX3, hC3l, hZ3']) (by norm_num) le_rfl (by norm_num) (by omega)
      (Or.inl (by norm_num))
  obtain ⟨Q, D₁, D₂, h1, h2, h3, h4⟩ := hGoal
  rw [List.map_append] at h2
  obtain ⟨Q1, Q2, rfl, hQ1, hQ2⟩ := List.map_eq_append_iff.1 h2
  obtain ⟨E, rfl⟩ : ∃ E, Q2 = [E] := by
    rcases Q2 with _ | ⟨E, _ | ⟨E', Q2⟩⟩ <;> simp at hQ2
    exact ⟨E, rfl⟩
  have hE : E.length = 5 := by simpa [hY5] using hQ2
  exact ⟨Q1, E, D₁, D₂, by simpa using h1, hQ1, hE, h3, h4⟩

end L34

end A3234

end Alspach
