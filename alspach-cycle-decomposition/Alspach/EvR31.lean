module

public import Alspach.EvR41Base

@[expose] public section

/-!
# Asym Lemma 3.1, `n` even (packings `{F} ∪ P` with a 1-factor `F`)

The odd proof (AsymRed31.lean, namespace `A31`) carried over: `IsPacking (completeEdges V) P`
becomes `IsEvenPacking F P`, `leave` becomes `evenLeave`, and the steps call the even forms
`even_2_15_full`, `even_2_11`, `even_2_14`, `even_switch_spec` (EvR41Base). The packing-free
helpers of `A31` (`ex`, `nv`, `shape1/2`, `deg3`, `ncomp2`, ...) are reused as they are.
Ported theorems keep their odd names with the suffix `E`.
-/

namespace Alspach

namespace EvR

open Finset EF A31 EvEnc

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Excess 1 (the leave `L‡`): Asym 2.14, with Case 3a / 3b giving `k + 1 ≤ h, m + m'`. -/
theorem stage1E {F : Finset (Sym2 V)} {P : List (List V)} (hP : IsEvenPacking F P) {h M k : ℕ}
    (hh : 3 ≤ h) (hM : 3 ≤ M) (h2h : M ≤ 2 * h)
    (hcard : (evenLeave F P).card = h + M) {w : V}
    (hw : deg (evenLeave F P) w = 4)
    (h02 : ∀ v, v ≠ w →
      deg (evenLeave F P) v = 0 ∨ deg (evenLeave F P) v = 2)
    (hk : NComp (evenLeave F P) k) (hk2 : 2 ≤ k)
    (hinv : M < h → k + h + 1 ≤ h + M) : GoalE P h M := by
  have h3 := three_mul_le_card (noLoop_evenLeave F P) hw h02 hk
  have hk1 : k + 1 ≤ h ∧ k + 1 ≤ M := by
    by_cases hc : M < h
    · have := hinv hc
      omega
    · omega
  exact even_2_14 hP hh hM hk1.1 hk1.2 hcard hw h02 hk (fun h1 => absurd h1 (by omega))

/-- Two vertices of degree 4: Asym 2.11 if the leave is connected, else one more 2.15 step. -/
theorem stage2E {F : Finset (Sym2 V)} {P : List (List V)} (hP : IsEvenPacking F P) {h M k : ℕ}
    (hh : 3 ≤ h) (hM : 3 ≤ M) (h2h : M ≤ 2 * h) (hn : h + M ≤ Fintype.card V + 1)
    (hcard : (evenLeave F P).card = h + M) {u v : V} (huv : u ≠ v)
    (hu : deg (evenLeave F P) u = 4) (hv : deg (evenLeave F P) v = 4)
    (h02 : ∀ x, x ≠ u → x ≠ v →
      deg (evenLeave F P) x = 0 ∨ deg (evenLeave F P) x = 2)
    (hk : NComp (evenLeave F P) k)
    (hinv : M < h → k + h + 2 ≤ h + M) : GoalE P h M := by
  by_cases hk1 : k = 1
  · subst hk1
    exact even_2_11 hP hh hM (by omega) hcard (oneComp_of_ncomp_one hk) huv hu hv h02
  obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < (evenLeave F P).card)
  have hk0 := EF.NComp.pos hk he
  obtain ⟨y, hy⟩ := exists_isolated (noLoop_evenLeave F P) huv hu hv h02 (by omega)
  obtain ⟨F', P', -, -, hP', hlen, -, -, -, -, -, -, -, -, -, -, -, hdy, hdv, hdo, -, -, hiii⟩ :=
    even_2_15_full hP (u := y) (v := v) (by omega)
  have hyv : y ≠ v := by rintro rfl; omega
  have hyu : y ≠ u := by rintro rfl; omega
  have hc' := evenLeave_card_eq' hP hP' hlen
  have hu' : deg (evenLeave F' P') u = 4 := by rw [hdo u (Ne.symm hyu) huv]; exact hu
  have h02' : ∀ x, x ≠ u → deg (evenLeave F' P') x = 0 ∨
      deg (evenLeave F' P') x = 2 := by
    intro x hxu
    by_cases hxy : x = y
    · subst hxy; right; omega
    by_cases hxv : x = v
    · subst hxv; right; omega
    rw [hdo x hxy hxv]
    exact h02 x hxu hxv
  rcases hiii hy k hk with hk' | hk'
  · exact GoalE.of hlen (stage1E hP' hh hM h2h (by omega) hu' h02' hk' (by omega)
      (fun hc => by have := hinv hc; omega))
  · exact GoalE.of hlen (stage1E hP' hh hM h2h (by omega) hu' h02' hk' (by omega)
      (fun hc => by have := hinv hc; omega))

/-- One vertex of degree 6: the 2.15 step towards a neighbour (claim (i)) gives two of degree 4. -/
theorem stage2'E {F : Finset (Sym2 V)} {P : List (List V)} (hP : IsEvenPacking F P) {h M k : ℕ}
    (hh : 3 ≤ h) (hM : 3 ≤ M) (h2h : M ≤ 2 * h) (hn : h + M ≤ Fintype.card V + 1)
    (hcard : (evenLeave F P).card = h + M) {v : V}
    (hv : deg (evenLeave F P) v = 6)
    (h02 : ∀ x, x ≠ v →
      deg (evenLeave F P) x = 0 ∨ deg (evenLeave F P) x = 2)
    (hk : NComp (evenLeave F P) k)
    (hinv : M < h → k + h + 2 ≤ h + M) : GoalE P h M := by
  obtain ⟨e, he, hve⟩ := deg_pos_iff.1 (by omega : 0 < deg (evenLeave F P) v)
  obtain ⟨u, rfl⟩ : ∃ u, e = s(v, u) := ⟨Sym2.Mem.other hve, (Sym2.other_spec hve).symm⟩
  have huv : u ≠ v := by
    rintro rfl
    exact noLoop_evenLeave F P _ he (Sym2.mk_isDiag_iff.2 rfl)
  have hu : deg (evenLeave F P) u = 2 := by
    have hpos := deg_pos_iff.2 ⟨_, he, Sym2.mem_mk_right v u⟩
    rcases h02 u huv with h0 | h0 <;> omega
  have huvL : s(u, v) ∈ evenLeave F P := by rw [Sym2.eq_swap]; exact he
  obtain ⟨F', P', -, -, hP', hlen, -, -, -, -, -, -, -, -, -, -, -, hdu, hdv, hdo, hi, -, -⟩ :=
    even_2_15_full hP (u := u) (v := v) (by omega)
  have hc' := evenLeave_card_eq' hP hP' hlen
  exact GoalE.of hlen (stage2E hP' hh hM h2h hn (by omega) huv (by omega) (by omega)
    (fun x hxu hxv => by rw [hdo x hxu hxv]; exact h02 x hxv) (hi huvL k hk) hinv)

/-- Excess `X ≥ 2`: 2.15 steps (isolated `u`, `deg v ≥ 4`) down to excess 2. -/
theorem reduceXE {h M : ℕ} (hh : 3 ≤ h) (hM : 3 ≤ M) (h2h : M ≤ 2 * h)
    (hn : h + M ≤ Fintype.card V + 1) :
    ∀ X, 2 ≤ X → ∀ (F : Finset (Sym2 V)) (P : List (List V)) (k : ℕ), IsEvenPacking F P →
      (evenLeave F P).card = h + M →
      (∀ v, Even (deg (evenLeave F P) v)) →
      ex (evenLeave F P) = X → NComp (evenLeave F P) k →
      (M < h → k + h + X ≤ h + M) → GoalE P h M := by
  intro X hX
  induction X, hX using Nat.le_induction with
  | base =>
    intro F P k hP hcard hev hex hk hinv
    rcases shape2 hev hex with ⟨v, hv, h02⟩ | ⟨u, v, huv, hu, hv, h02⟩
    · exact stage2'E hP hh hM h2h hn hcard hv h02 hk hinv
    · exact stage2E hP hh hM h2h hn hcard huv hu hv h02 hk hinv
  | succ X hX ih =>
    intro F P k hP hcard hev hex hk hinv
    obtain ⟨v, hv⟩ := exists_big (L := evenLeave F P) (by omega)
    obtain ⟨u, hu⟩ := exists_iso (noLoop_evenLeave F P) hev (by omega) (by omega)
    obtain ⟨F', P', -, -, hP', hlen, -, -, -, -, -, -, -, -, -, -, -, hdu, hdv, hdo, -, -, hiii⟩ :=
      even_2_15_full hP (u := u) (v := v) (by omega)
    have huv : u ≠ v := by rintro rfl; omega
    have hc' := evenLeave_card_eq' hP hP' hlen
    have hev' := even_step hdu hdv hdo hev
    have hex' := ex_step huv hdo
    have hX' : ex (evenLeave F' P') = X := by omega
    rcases hiii hu k hk with hk' | hk'
    · exact GoalE.of hlen (ih F' P' k hP' (by omega) hev' hX' hk'
        (fun hc => by have := hinv hc; omega))
    · exact GoalE.of hlen (ih F' P' (k + 1) hP' (by omega) hev' hX' hk'
        (fun hc => by have := hinv hc; omega))

/-- Any excess `X ≥ 1`, with `k ≥ 2` when `X = 1`. -/
theorem fromXE {F : Finset (Sym2 V)} {P : List (List V)} (hP : IsEvenPacking F P) {h M k X : ℕ}
    (hh : 3 ≤ h) (hM : 3 ≤ M) (h2h : M ≤ 2 * h) (hn : h + M ≤ Fintype.card V + 1)
    (hcard : (evenLeave F P).card = h + M)
    (hev : ∀ v, Even (deg (evenLeave F P) v))
    (hex : ex (evenLeave F P) = X) (hX : 1 ≤ X)
    (hk : NComp (evenLeave F P) k) (hk1 : X = 1 → 2 ≤ k)
    (hinv : M < h → k + h + X ≤ h + M) : GoalE P h M := by
  rcases Nat.lt_or_ge X 2 with hX2 | hX2
  · obtain rfl : X = 1 := by omega
    obtain ⟨w, hw, h02⟩ := shape1 hev hex
    exact stage1E hP hh hM h2h hcard hw h02 hk (hk1 rfl) hinv
  · exact reduceXE hh hM h2h hn X hX2 F P k hP hcard hev hex hk hinv

/-- Asym's "neither Case 1 nor Case 2", with two meeting pairs: the leave is connected. -/
theorem hub_caseE {F : Finset (Sym2 V)} {P : List (List V)} (hP : IsEvenPacking F P) {C Z X Y : List V}
    {M : ℕ} (hC : IsCycleList C) (hZ : IsCycleList Z) (hX : IsCycleList X) (hY : IsCycleList Y)
    (hL : evenLeave F P = cyc Z ∪ (cyc X ∪ cyc Y))
    (hCL : cyc C ⊆ evenLeave F P)
    (hcard : (evenLeave F P).card = C.length + M) (hM : 3 ≤ M)
    (h2h : M ≤ 2 * C.length) (hn : C.length + M ≤ Fintype.card V + 1)
    (hdeg : ∀ v, deg (evenLeave F P) v = 2 * ((if v ∈ Z then 1 else 0) +
      (if v ∈ X then 1 else 0) + (if v ∈ Y then 1 else 0)))
    (hZX : ∃ a ∈ Z, a ∈ X) (hZY : ∃ a ∈ Z, a ∈ Y) : GoalE P C.length M := by
  have hh := hC.2
  have hev : ∀ v, Even (deg (evenLeave F P) v) := fun v => by
    rw [hdeg v]; exact even_two_mul _
  have hce := card_eq_nv_add_ex (noLoop_evenLeave F P) hev
  have hk : NComp (evenLeave F P) 1 := by
    rw [hL]; exact ncomp_one (oneComp3 hZ hX hY hZX hZY)
  have hex2 : 2 ≤ ex (evenLeave F P) := by
    obtain ⟨a, haZ, haX⟩ := hZX
    obtain ⟨b, hbZ, hbY⟩ := hZY
    have ha := hdeg a
    have hb := hdeg b
    rw [if_pos haZ, if_pos haX] at ha
    rw [if_pos hbZ, if_pos hbY] at hb
    by_cases hab : a = b
    · rw [← hab] at hbY
      rw [if_pos hbY] at ha
      have := single_le_ex (evenLeave F P) a
      omega
    · have := pair_le_ex (evenLeave F P) hab
      omega
  have hnv := nv_ge1 hC hCL
  by_cases hsp : M < C.length ∧ nv (evenLeave F P) = C.length
  · -- the paper's special case `k₀ = 1, r = m + m'`: `C` passes through every vertex of `L₀`
    obtain ⟨hMh, hnvC⟩ := hsp
    have hfe : C.toFinset = univ.filter (fun v => deg (evenLeave F P) v ≠ 0) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro v hv
        rw [Finset.mem_filter]
        have := two_le_deg_of_mem hC hCL (List.mem_toFinset.1 hv)
        exact ⟨mem_univ _, by omega⟩
      · rw [List.toFinset_card_of_nodup hC.1]
        exact hnvC.le
    have hall : ∀ e ∈ evenLeave F P, ∀ a ∈ e, a ∈ C := by
      intro e he a ha
      have hpos := deg_pos_iff.2 ⟨e, he, ha⟩
      have : a ∈ univ.filter (fun v => deg (evenLeave F P) v ≠ 0) :=
        Finset.mem_filter.2 ⟨mem_univ _, by omega⟩
      rw [← hfe] at this
      exact List.mem_toFinset.1 this
    obtain ⟨v, hv⟩ := exists_big (L := evenLeave F P) (by omega)
    obtain ⟨u, hu⟩ := exists_iso (noLoop_evenLeave F P) hev (by omega) hex2
    obtain ⟨F', P', -, -, hP', hlen, -, -, -, -, -, -, -, -, -, -, -, hdu, hdv, hdo, -, hii, -⟩ :=
      even_2_15_full hP (u := u) (v := v) (by omega)
    have huv : u ≠ v := by rintro rfl; omega
    have hk' := hii hu (notCut_of_cycle (noLoop_evenLeave F P) hC hCL hall v) 1 hk
    have hc' := evenLeave_card_eq' hP hP' hlen
    have hev' := even_step hdu hdv hdo hev
    have hex' := ex_step huv hdo
    exact GoalE.of hlen (fromXE hP' hh hM h2h hn (by omega) hev' rfl (by omega) hk'
      (fun h1 => by omega) (fun _ => by omega))
  · exact fromXE hP hh hM h2h hn hcard hev rfl (by omega) hk (fun h1 => by omega)
      (fun hMh => by
        have : nv (evenLeave F P) ≠ C.length := fun h => hsp ⟨hMh, h⟩
        omega)

/-- Asym's Case 2 and its excess-`≥ 2` relatives: one cycle `Z` apart, `X` and `Y` meeting. -/
theorem lone_caseE {F : Finset (Sym2 V)} {P : List (List V)} (hP : IsEvenPacking F P) {C Z X Y c : List V}
    {M : ℕ} (hC : IsCycleList C) (hZ : IsCycleList Z) (hX : IsCycleList X) (hY : IsCycleList Y)
    (hL : evenLeave F P = cyc Z ∪ (cyc X ∪ cyc Y))
    (hCL : cyc C ⊆ evenLeave F P)
    (hcard : (evenLeave F P).card = C.length + M) (hM : 3 ≤ M)
    (h2h : M ≤ 2 * C.length) (hn : C.length + M ≤ Fintype.card V + 1)
    (hdeg : ∀ v, deg (evenLeave F P) v = 2 * ((if v ∈ Z then 1 else 0) +
      (if v ∈ X then 1 else 0) + (if v ∈ Y then 1 else 0)))
    (hsX : ∀ a ∈ Z, a ∉ X) (hsY : ∀ a ∈ Z, a ∉ Y) (hXY : ∃ a ∈ X, a ∈ Y)
    (hc : IsCycleList c) (hcL : cyc c ⊆ evenLeave F P) (hcC : ∀ a ∈ c, a ∉ C) :
    GoalE P C.length M := by
  have hh := hC.2
  have hev : ∀ v, Even (deg (evenLeave F P) v) := fun v => by
    rw [hdeg v]; exact even_two_mul _
  have hce := card_eq_nv_add_ex (noLoop_evenLeave F P) hev
  have hk : NComp (evenLeave F P) 2 := by
    rw [hL]; exact ncomp2 hZ hX hY hsX hsY hXY
  have hex1 : 1 ≤ ex (evenLeave F P) := by
    obtain ⟨a, haX, haY⟩ := hXY
    have ha := hdeg a
    rw [if_pos haX, if_pos haY] at ha
    have := single_le_ex (evenLeave F P) a
    omega
  have hnv := nv_ge2 hC hc hCL hcL hcC
  have hc3 := hc.2
  exact fromXE hP hh hM h2h hn hcard hev rfl hex1 hk (fun _ => le_refl 2) (fun _ => by omega)

/-- Case 1, terminus a neighbour `w` of `z`: the leave is `C` plus one `(m + m')`-cycle. -/
theorem case1bE {F F' : Finset (Sym2 V)} {P P' : List (List V)} (hP : IsEvenPacking F P)
    (hP' : IsEvenPacking F' P') (hlen : P'.map List.length = P.map List.length)
    {C : List V} (hC : IsCycleList C) {y x x' z w w' : V} {r s : List V}
    (hD : IsCycleList (y :: x :: (r ++ [x']))) (hD' : IsCycleList (z :: w :: (s ++ [w'])))
    (hCD : ∀ a ∈ C, a ∉ y :: x :: (r ++ [x'])) (hCD' : ∀ a ∈ C, a ∉ z :: w :: (s ++ [w']))
    (hDD' : ∀ a ∈ y :: x :: (r ++ [x']), a ∉ z :: w :: (s ++ [w']))
    (hL : evenLeave F P =
      cyc C ∪ cyc (y :: x :: (r ++ [x'])) ∪ cyc (z :: w :: (s ++ [w'])))
    (hcard : (evenLeave F P).card =
      C.length + (y :: x :: (r ++ [x'])).length + (z :: w :: (s ++ [w'])).length)
    (hL' : evenLeave F' P' = symmDiff (evenLeave F P)
      {s(y, x), s(z, x), s(y, w), s(z, w)}) :
    GoalE P C.length ((y :: x :: (r ++ [x'])).length + (z :: w :: (s ++ [w'])).length) := by
  have hperm : (x :: (r ++ x' :: y :: w :: (s ++ [w', z]))).Perm
      ((y :: x :: (r ++ [x'])) ++ (z :: w :: (s ++ [w']))) := by
    have h1 : x :: (r ++ x' :: y :: w :: (s ++ [w', z])) =
        (x :: (r ++ [x'])) ++ y :: ((w :: (s ++ [w'])) ++ [z]) := by simp
    rw [h1]
    exact List.perm_middle.trans
      ((List.perm_append_singleton z _).append_left (y :: x :: (r ++ [x'])))
  have hEn : (x :: (r ++ x' :: y :: w :: (s ++ [w', z]))).Nodup :=
    hperm.nodup_iff.2 (List.nodup_append.2 ⟨hD.1, hD'.1,
      fun a ha b hb hab => hDD' a ha (hab ▸ hb)⟩)
  have hEc : IsCycleList (x :: (r ++ x' :: y :: w :: (s ++ [w', z]))) :=
    ⟨hEn, by simp only [List.length_cons, List.length_append, List.length_nil]; omega⟩
  have hmemE : ∀ e, e ∈ cyc (x :: (r ++ x' :: y :: w :: (s ++ [w', z]))) ↔
      e ∈ pe (x :: (r ++ [x'])) ∨ e = s(x', y) ∨ e = s(y, w) ∨ e ∈ pe (w :: (s ++ [w'])) ∨
        e = s(w', z) ∨ e = s(z, x) := by
    intro e
    have hl : (r ++ x' :: y :: w :: (s ++ [w', z])) ++ [x] =
        r ++ x' :: y :: w :: (s ++ [w', z, x]) := by simp
    rw [mem_cyc, cycleEdges_cons, hl, pe_cons_split x r x' (y :: w :: (s ++ [w', z, x])),
      pe_cons_cons, pe_cons_cons, pe_cons_split w s w' [z, x]]
    simp only [pe_cons_cons, pe_single, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, or_assoc]
  have hsub : evenLeave F' P' ⊆
      cycs [C, x :: (r ++ x' :: y :: w :: (s ++ [w', z]))] := by
    intro e he
    rw [cycs_cons, cycs_cons, cycs_nil, Finset.union_empty, Finset.mem_union, hmemE]
    rw [hL', Finset.mem_symmDiff, hL] at he
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_cyc_cons3] at he
    tauto
  have hlen' : (edgesOf [C, x :: (r ++ x' :: y :: w :: (s ++ [w', z]))]).length ≤
      (evenLeave F' P').card := by
    rw [length_edgesOf, evenLeave_card_eq' hP hP' hlen, hcard]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_append, List.length_nil]
    omega
  obtain ⟨hLeq, hnd⟩ := RG.eq_of_sub_card hsub hlen'
  have hL2 : evenLeave F' P' =
      cyc C ∪ cyc (x :: (r ++ x' :: y :: w :: (s ++ [w', z]))) := by
    rw [hLeq]
    show cycs _ = _
    simp only [cycs_cons, cycs_nil, Finset.union_empty]
  refine ⟨F', P', C, x :: (r ++ x' :: y :: w :: (s ++ [w', z])), hP'.oneFactor,
    CL.decomp_of_leave_pair hP'.packing hC hEc (disj_of_nodup2 hnd) hL2, hlen, rfl, ?_⟩
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

/-- Case 1, terminus the other neighbour `x'` of `y`: the leave is `C` plus an `(m, m')`-chain
(the cycle `D` with `y` replaced by `z`, and `D'`); Asym 2.14 with `k = 2`. -/
theorem case1aE {F F' : Finset (Sym2 V)} {P P' : List (List V)} (hP : IsEvenPacking F P)
    (hP' : IsEvenPacking F' P') (hlen : P'.map List.length = P.map List.length)
    {C : List V} (hC : IsCycleList C) {y x x' z w w' : V} {r s : List V}
    (hD : IsCycleList (y :: x :: (r ++ [x']))) (hD' : IsCycleList (z :: w :: (s ++ [w'])))
    (hCD : ∀ a ∈ C, a ∉ y :: x :: (r ++ [x'])) (hCD' : ∀ a ∈ C, a ∉ z :: w :: (s ++ [w']))
    (hDD' : ∀ a ∈ y :: x :: (r ++ [x']), a ∉ z :: w :: (s ++ [w']))
    (hL : evenLeave F P =
      cyc C ∪ cyc (y :: x :: (r ++ [x'])) ∪ cyc (z :: w :: (s ++ [w'])))
    (hcard : (evenLeave F P).card =
      C.length + (y :: x :: (r ++ [x'])).length + (z :: w :: (s ++ [w'])).length)
    (hL' : evenLeave F' P' = symmDiff (evenLeave F P)
      {s(y, x), s(z, x), s(y, x'), s(z, x')}) :
    GoalE P C.length ((y :: x :: (r ++ [x'])).length + (z :: w :: (s ++ [w'])).length) := by
  rw [Sym2.eq_swap (a := y) (b := x'), Sym2.eq_swap (a := z) (b := x')] at hL'
  have hzD' : z ∈ z :: w :: (s ++ [w']) := by simp
  have hzD : z ∉ x :: (r ++ [x']) := fun h => hDD' z (List.mem_cons_of_mem _ h) hzD'
  have hDz : IsCycleList (z :: x :: (r ++ [x'])) :=
    ⟨List.nodup_cons.2 ⟨hzD, (List.nodup_cons.1 hD.1).2⟩, by simp⟩
  have hsub : evenLeave F' P' ⊆
      cycs [C, z :: x :: (r ++ [x']), z :: w :: (s ++ [w'])] := by
    intro e he
    rw [cycs3, Finset.mem_union, Finset.mem_union, mem_cyc_cons3, mem_cyc_cons3]
    rw [hL', Finset.mem_symmDiff, hL] at he
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_cyc_cons3] at he
    tauto
  have hlen' : (edgesOf [C, z :: x :: (r ++ [x']), z :: w :: (s ++ [w'])]).length ≤
      (evenLeave F' P').card := by
    rw [length_edgesOf, evenLeave_card_eq' hP hP' hlen, hcard]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_append, List.length_nil]
    omega
  obtain ⟨hLeq, hnd⟩ := RG.eq_of_sub_card hsub hlen'
  have hL3 : evenLeave F' P' =
      cycs [C, z :: x :: (r ++ [x']), z :: w :: (s ++ [w'])] := hLeq
  have hcyc : ∀ c ∈ [C, z :: x :: (r ++ [x']), z :: w :: (s ++ [w'])], IsCycleList c := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact hC
    · exact hDz
    · exact hD'
  have hdeg : ∀ v, deg (evenLeave F' P') v =
      2 * ((if v ∈ C then 1 else 0) + (if v ∈ z :: x :: (r ++ [x']) then 1 else 0) +
        (if v ∈ z :: w :: (s ++ [w']) then 1 else 0)) := fun v => by
    rw [hL3]; exact deg3 hcyc hnd v
  have hzDz : z ∈ z :: x :: (r ++ [x']) := by simp
  have hzC : z ∉ C := fun h => hCD' z h hzD'
  have hw : deg (evenLeave F' P') z = 4 := by
    have := hdeg z
    rw [if_neg hzC, if_pos hzDz, if_pos hzD'] at this
    omega
  have h02 : ∀ v, v ≠ z → deg (evenLeave F' P') v = 0 ∨
      deg (evenLeave F' P') v = 2 := by
    intro v hvz
    rw [hdeg v]
    have h1 : v ∈ C → v ∉ z :: x :: (r ++ [x']) := by
      intro hv hv'
      rcases List.mem_cons.1 hv' with h | h
      · exact hvz h
      · exact hCD v hv (List.mem_cons_of_mem _ h)
    have h2 : v ∈ C → v ∉ z :: w :: (s ++ [w']) := hCD' v
    have h3 : v ∈ z :: x :: (r ++ [x']) → v ∉ z :: w :: (s ++ [w']) := by
      intro hv hv'
      rcases List.mem_cons.1 hv with h | h
      · exact hvz h
      · exact hDD' v (List.mem_cons_of_mem _ h) hv'
    split_ifs <;> first | omega | (exfalso; tauto)
  have hk : NComp (evenLeave F' P') 2 := by
    have h := ncomp2 hC hDz hD' (fun a ha h => by
        rcases List.mem_cons.1 h with h | h
        · exact hCD' a ha (h ▸ hzD')
        · exact hCD a ha (List.mem_cons_of_mem _ h))
      (fun a ha => hCD' a ha) ⟨z, hzDz, hzD'⟩
    rw [hL3]
    simpa only [cycs_cons, cycs_nil, Finset.union_empty] using h
  have hc' := evenLeave_card_eq' hP hP' hlen
  have hh := hC.2
  have hm := hD.2
  have hm' := hD'.2
  exact GoalE.of hlen (even_2_14 hP' hh (by omega) (k := 2) (by omega) (by omega)
    (by rw [hc', hcard]; omega) hw h02 hk (fun h1 => absurd h1 (by omega)))

/-- Asym 3.1, Case 1: the three cycles are pairwise vertex-disjoint. -/
theorem case1E {F : Finset (Sym2 V)} {P : List (List V)} (hP : IsEvenPacking F P) {C D D' : List V}
    (hC : IsCycleList C) (hD : IsCycleList D) (hD' : IsCycleList D')
    (hL : evenLeave F P = cyc C ∪ cyc D ∪ cyc D')
    (hcard : (evenLeave F P).card = C.length + D.length + D'.length)
    (hCD : ∀ a ∈ C, a ∉ D) (hCD' : ∀ a ∈ C, a ∉ D') (hDD' : ∀ a ∈ D, a ∉ D') :
    GoalE P C.length (D.length + D'.length) := by
  obtain ⟨y, x, r, x', rfl⟩ := cons3 hD
  obtain ⟨z, w1, s, w2, rfl⟩ := cons3 hD'
  have hyD : y ∈ y :: x :: (r ++ [x']) := by simp
  have hzD' : z ∈ z :: w1 :: (s ++ [w2]) := by simp
  have hyt : y ∉ x :: (r ++ [x']) := (List.nodup_cons.1 hD.1).1
  have hzt : z ∉ w1 :: (s ++ [w2]) := (List.nodup_cons.1 hD'.1).1
  have hNy : ∀ v, s(y, v) ∈ evenLeave F P → v = x ∨ v = x' := by
    intro v h
    rw [hL] at h
    rcases Finset.mem_union.1 h with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact absurd hyD (hCD y (mem_of_mem_cycleEdges (mem_cyc.1 h) (Sym2.mem_mk_left _ _)))
      · rcases mem_cyc_cons3.1 h with h | h | h
        · exact Or.inl (Sym2.congr_right.1 h)
        · exact absurd (mem_of_mem_pe h (Sym2.mem_mk_left _ _)) hyt
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact absurd (show y ∈ x :: (r ++ [x']) by rw [h1]; simp) hyt
          · exact Or.inr h2
    · exact absurd (mem_of_mem_cycleEdges (mem_cyc.1 h) (Sym2.mem_mk_left _ _)) (hDD' y hyD)
  have hNz : ∀ v, s(z, v) ∈ evenLeave F P → v = w1 ∨ v = w2 := by
    intro v h
    rw [hL] at h
    rcases Finset.mem_union.1 h with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact absurd hzD' (hCD' z (mem_of_mem_cycleEdges (mem_cyc.1 h) (Sym2.mem_mk_left _ _)))
      · exact absurd hzD' (hDD' z (mem_of_mem_cycleEdges (mem_cyc.1 h) (Sym2.mem_mk_left _ _)))
    · rcases mem_cyc_cons3.1 h with h | h | h
      · exact Or.inl (Sym2.congr_right.1 h)
      · exact absurd (mem_of_mem_pe h (Sym2.mem_mk_left _ _)) hzt
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact absurd (show z ∈ w1 :: (s ++ [w2]) by rw [h1]; simp) hzt
        · exact Or.inr h2
  have hyz : y ≠ z := fun h => hDD' y hyD (h ▸ hzD')
  have hxD : x ∈ y :: x :: (r ++ [x']) := by simp
  have hxy : x ≠ y := fun h => hyt (h ▸ (by simp : x ∈ x :: (r ++ [x'])))
  have hxz : x ≠ z := fun h => hDD' x hxD (h ▸ hzD')
  have hyxL : s(y, x) ∈ evenLeave F P := by
    rw [hL]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_cyc_cons3.2 (Or.inl rfl)))
  have hzxL : s(z, x) ∉ evenLeave F P := fun h => by
    rcases hNz x h with h | h
    · exact hDD' x hxD (by rw [h]; simp)
    · exact hDD' x hxD (by rw [h]; simp)
  have hZ : InZ (evenLeave F P) y z x := ⟨hxy, hxz, Or.inl ⟨hyxL, hzxL⟩⟩
  obtain ⟨F', P', v, hP', hlenP, -, hZv, hvne, hL', -⟩ := even_switch_spec hyz hP hZ
  obtain ⟨-, -, hxor⟩ := hZv
  rcases hxor with ⟨hyv, -⟩ | ⟨hzv, -⟩
  · rcases hNy v hyv with h | h
    · exact absurd h hvne
    · rw [h] at hL'
      exact case1aE hP hP' hlenP hC hD hD' hCD hCD' hDD' hL hcard hL'
  · rcases hNz v hzv with h | h
    · rw [h] at hL'
      exact case1bE hP hP' hlenP hC hD hD' hCD hCD' hDD' hL hcard hL'
    · rw [h] at hL'
      obtain ⟨hcr, hpr⟩ := rev3 (z := z) (w := w1) (w' := w2) (s := s)
      have hD'r : IsCycleList (z :: w2 :: (s.reverse ++ [w1])) :=
        ⟨hpr.nodup_iff.2 hD'.1, by rw [hpr.length_eq]; exact hD'.2⟩
      have hres := case1bE hP hP' hlenP hC hD hD'r hCD
        (fun a ha h => hCD' a ha (hpr.mem_iff.1 h))
        (fun a ha h => hDD' a ha (hpr.mem_iff.1 h)) (by rw [hcr]; exact hL)
        (by rw [hpr.length_eq]; exact hcard) hL'
      rwa [hpr.length_eq] at hres

/-- **Asym Lemma 3.1** (`n` even). If `h ≥ (m + m')/2`, `m + m' + h ≤ n + 1` and `K_n` has an
`(M, h, m, m')*`-decomposition `P ++ [C, D, D']` (`|C| = h`, `|D| = m`, `|D'| = m'`), then it has
an `(M, h, m + m')*`-decomposition `Q ++ [D₁, D₂]` (`Q` with the lengths `M` of `P`). -/
theorem asym_3_1E {F : Finset (Sym2 V)} {P : List (List V)} {C D D' : List V} {h m m' : ℕ}
    (hF : IsOneFactor F) (hD : IsDecomp (completeEdges V \ F) (P ++ [C, D, D']))
    (hCl : C.length = h) (hDl : D.length = m) (hD'l : D'.length = m')
    (h2 : m + m' ≤ 2 * h) (hn : m + m' + h ≤ Fintype.card V + 1) :
    GoalE P h (m + m') := by
  subst hCl hDl hD'l
  obtain ⟨hP, hcyc, hnd, hL⟩ := even_split_decomp hF hD
  have hC := hcyc C (by simp)
  have hDc := hcyc D (by simp)
  have hD'c := hcyc D' (by simp)
  have hcard : (evenLeave F P).card = C.length + (D.length + D'.length) := by
    rw [hL, card_cycs hnd]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have hL3 : evenLeave F P = cyc C ∪ cyc D ∪ cyc D' := by rw [hL, cycs3]
  have hdeg0 : ∀ v, deg (evenLeave F P) v = 2 * ((if v ∈ C then 1 else 0) +
      (if v ∈ D then 1 else 0) + (if v ∈ D' then 1 else 0)) := fun v => by
    rw [hL]; exact deg3 hcyc hnd v
  have hM : 3 ≤ D.length + D'.length := by have := hDc.2; omega
  have hn' : C.length + (D.length + D'.length) ≤ Fintype.card V + 1 := by omega
  have hCL : cyc C ⊆ evenLeave F P := by
    rw [hL3]; intro e he; simp [he]
  have hDL : cyc D ⊆ evenLeave F P := by
    rw [hL3]; intro e he; simp [he]
  have hD'L : cyc D' ⊆ evenLeave F P := by
    rw [hL3]; intro e he; simp [he]
  have perm : ∀ {Z X Y : List V}, (∀ e, e ∈ cyc C ∪ cyc D ∪ cyc D' ↔
      e ∈ cyc Z ∪ (cyc X ∪ cyc Y)) → evenLeave F P = cyc Z ∪ (cyc X ∪ cyc Y) :=
    fun hiff => by rw [hL3]; ext e; exact hiff e
  by_cases hCD : ∃ a ∈ C, a ∈ D
  · by_cases hCD' : ∃ a ∈ C, a ∈ D'
    · exact hub_caseE hP hC hC hDc hD'c (perm (fun e => by simp only [Finset.mem_union]; tauto))
        hCL hcard hM h2 hn' (fun v => by rw [hdeg0 v]) hCD hCD'
    · by_cases hDD' : ∃ a ∈ D, a ∈ D'
      · exact hub_caseE hP hC hDc hC hD'c (perm (fun e => by simp only [Finset.mem_union]; tauto))
          hCL hcard hM h2 hn' (fun v => by rw [hdeg0 v]; omega)
          (by obtain ⟨a, h1, h2⟩ := hCD; exact ⟨a, h2, h1⟩) hDD'
      · exact lone_caseE hP hC hD'c hC hDc (perm (fun e => by simp only [Finset.mem_union]; tauto))
          hCL hcard hM h2 hn' (fun v => by rw [hdeg0 v]; omega)
          (fun a ha h => hCD' ⟨a, h, ha⟩) (fun a ha h => hDD' ⟨a, h, ha⟩) hCD
          hD'c hD'L (fun a ha h => hCD' ⟨a, h, ha⟩)
  · by_cases hCD' : ∃ a ∈ C, a ∈ D'
    · by_cases hDD' : ∃ a ∈ D, a ∈ D'
      · exact hub_caseE hP hC hD'c hC hDc (perm (fun e => by simp only [Finset.mem_union]; tauto))
          hCL hcard hM h2 hn' (fun v => by rw [hdeg0 v]; omega)
          (by obtain ⟨a, h1, h2⟩ := hCD'; exact ⟨a, h2, h1⟩)
          (by obtain ⟨a, h1, h2⟩ := hDD'; exact ⟨a, h2, h1⟩)
      · exact lone_caseE hP hC hDc hC hD'c (perm (fun e => by simp only [Finset.mem_union]; tauto))
          hCL hcard hM h2 hn' (fun v => by rw [hdeg0 v]; omega)
          (fun a ha h => hCD ⟨a, h, ha⟩) (fun a ha h => hDD' ⟨a, ha, h⟩) hCD'
          hDc hDL (fun a ha h => hCD ⟨a, h, ha⟩)
    · by_cases hDD' : ∃ a ∈ D, a ∈ D'
      · exact lone_caseE hP hC hC hDc hD'c (perm (fun e => by simp only [Finset.mem_union]; tauto))
          hCL hcard hM h2 hn' (fun v => by rw [hdeg0 v]) (fun a ha h => hCD ⟨a, ha, h⟩)
          (fun a ha h => hCD' ⟨a, ha, h⟩) hDD' hDc hDL (fun a ha h => hCD ⟨a, h, ha⟩)
      · have := case1E hP hC hDc hD'c hL3 (by omega) (fun a ha h => hCD ⟨a, ha, h⟩)
          (fun a ha h => hCD' ⟨a, ha, h⟩) (fun a ha h => hDD' ⟨a, ha, h⟩)
        exact this


end EvR

end Alspach
