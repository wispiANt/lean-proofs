module

public import Alspach.LiftDegree

@[expose] public section

namespace Alspach
namespace Dean

open Finset SimpleGraph


/-! ## Connectivity -/

section Conn
variable {m : ℕ} [NeZero m] {H1 : Finset (Sym2 (ZMod m))} {x p q : ℕ} [NeZero x]

/-- `H1` minus the vertex `c = q`: one step. -/
def R1 (H1 : Finset (Sym2 (ZMod m))) (q : ℕ) (i i' : ZMod m) : Prop :=
  s(i, i') ∈ H1 ∧ i ≠ (q : ZMod m) ∧ i' ≠ (q : ZMod m)

/-- `H2` minus the edges `ab`, `de`: one step. -/
def R2 (H1 : Finset (Sym2 (ZMod m))) (p q : ℕ) (i i' : ZMod m) : Prop :=
  s(i, i') ∈ circulant m {p, q} ∧ s(i, i') ∉ H1 ∧ s(i, i') ≠ s(cA m p q, cB m q) ∧
    s(i, i') ≠ s(0, (p : ZMod m))

/-- A column outside the five special ones. -/
abbrev NS (p q c : ℕ) : Prop := c ≠ 0 ∧ c ≠ p ∧ c ≠ q ∧ c ≠ 2 * q - p ∧ c ≠ 2 * q

variable (h : Hyp m x p q)
include h

theorem fcol_pt0 (i : ZMod m) {j : ℕ} (hj : j < x) :
    fcol H1 x p q (pt m x i j) 0 = if j + 1 = x then 2 else vcol p q i j := by
  rw [fcol0, row_pt i hj, colm_pt i hj]

theorem reachV {k : ℕ} {i : ZMod m} {j : ℕ} (hj : j + 1 < x) (hc : vcol p q i j = k) :
    (G H1 x p q k).Reachable (pt m x i j) (pt m x i (j + 1)) := by
  have := reach_of_fcol h (H1 := H1) (t := 0) (v := pt m x i j) (k := k)
    (by rw [fcol_pt0 h i (by omega), if_neg (by omega), hc])
  rwa [δf0, pt_succ] at this

theorem reachP {k : ℕ} {i : ZMod m} {j : ℕ} (hj : j < x) (hc : hcolP H1 x p q i j = k) :
    (G H1 x p q k).Reachable (pt m x i j) (pt m x (i + (p : ZMod m)) j) := by
  have := reach_of_fcol h (t := 1) (v := pt m x i j) (k := k)
    (by rw [fcol1, row_pt i hj, colm_pt i hj, hc])
  rwa [δf1, ← pt_add] at this

theorem reachQ {k : ℕ} {i : ZMod m} {j : ℕ} (hj : j < x) (hc : hcolQ H1 x q i j = k) :
    (G H1 x p q k).Reachable (pt m x i j) (pt m x (i + (q : ZMod m)) j) := by
  have := reach_of_fcol h (t := 2) (v := pt m x i j) (k := k)
    (by rw [fcol2, row_pt i hj, colm_pt i hj, hc])
  rwa [δf2, ← pt_add] at this

/-- An edge `{i, i'}` of `⟨{p,q}⟩_m` lifts to row `j` if its colour there is right. -/
theorem reach_edge {k : ℕ} {i i' : ZMod m} {j : ℕ} (hj : j < x)
    (he : s(i, i') ∈ circulant m {p, q})
    (hP : ∀ u, s(i, i') = s(u, u + (p : ZMod m)) → hcolP H1 x p q u j = k)
    (hQ : ∀ u, s(i, i') = s(u, u + (q : ZMod m)) → hcolQ H1 x q u j = k) :
    (G H1 x p q k).Reachable (pt m x i j) (pt m x i' j) := by
  obtain ⟨-, s, hs, hs'⟩ := mk_mem_circulant.1 he
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
  · exact reachP h hj (hP i rfl)
  · exact (reachP h hj (hP i' Sym2.eq_swap)).symm
  · exact reachQ h hj (hQ i rfl)
  · exact (reachQ h hj (hQ i' Sym2.eq_swap)).symm

theorem reach_rtc {k : ℕ} {R : ZMod m → ZMod m → Prop}
    (hstep : ∀ i i' j, j < x → R i i' → (G H1 x p q k).Reachable (pt m x i j) (pt m x i' j))
    {i i' : ZMod m} (hr : Relation.ReflTransGen R i i') {j : ℕ} (hj : j < x) :
    (G H1 x p q k).Reachable (pt m x i j) (pt m x i' j) := by
  induction hr with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hstep _ _ j hj hbc)

/-! ### `J1'` -/

theorem J1_connected (hW : WPath H1 p q) (hH1 : H1 ⊆ circulant m {p, q})
    (hc1 : ∀ i : ZMod m, i ≠ (q : ZMod m) → Relation.ReflTransGen (R1 H1 q) i 0) :
    (G H1 x p q 0).Connected := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
    n20⟩ := specials_ne h
  have hx := x_pos (x := x)
  have hstep : ∀ i i' j, j < x → R1 H1 q i i' →
      (G H1 x p q 0).Reachable (pt m x i j) (pt m x i' j) := by
    rintro i i' j hj ⟨hii, hi, hi'⟩
    refine reach_edge h hj (hH1 hii) ?_ ?_
    · intro u hu
      rw [hu] at hii
      unfold hcolP
      rw [if_neg, if_neg, if_pos hii]
      · rintro ⟨rfl, -⟩; exact hW.de (by simpa using hii)
      · rintro ⟨rfl, -⟩; exact hW.ab (by rwa [cA_add_p h] at hii)
    · intro u hu
      have hu' := hu
      rw [hu] at hii
      unfold hcolQ
      rw [if_neg, if_neg, if_pos hii]
      · rintro ⟨rfl, -⟩
        rcases Sym2.eq_iff.1 hu' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hi rfl
        · exact hi' rfl
      · rintro ⟨rfl, -⟩
        rcases Sym2.eq_iff.1 hu' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hi' (by simp)
        · exact hi (by simp)
  have hC : ∀ i, i ≠ (q : ZMod m) → ∀ j, j < x →
      (G H1 x p q 0).Reachable (pt m x i j) (pt m x 0 j) :=
    fun i hi j hj => reach_rtc h hstep (hc1 i hi) hj
  have hA : ∀ j, j < x → (G H1 x p q 0).Reachable (pt m x q j) (pt m x q 0) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      exact (reachV h hj (by simp [vcol])).symm.trans (ih (by omega))
  have hB : (G H1 x p q 0).Reachable (pt m x q 0) (pt m x (cB m q) 0) := by
    have := reachQ h hx (H1 := H1) (i := q) (j := 0) (k := 0) (by
      rw [hcolQ_q h hW]; simp)
    rwa [q_add_q] at this
  have hD : ∀ j, j < x → (G H1 x p q 0).Reachable (pt m x 0 j) (pt m x 0 0) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      refine Reachable.trans ?_ (ih (by omega))
      rcases Nat.mod_two_eq_zero_or_one j with hpar | hpar
      · exact (reachV h hj (by simp [vcol, n2, hpar])).symm
      · have h1 := reachV h hj (H1 := H1) (i := cB m q) (k := 0) (by
          simp [vcol, n19, show j % 2 ≠ 0 by omega])
        exact ((hC _ n19 _ (by omega)).symm.trans h1.symm).trans (hC _ n19 _ (by omega))
  have hall : ∀ v, (G H1 x p q 0).Reachable v (pt m x 0 0) := by
    intro v
    rw [← pt_colm_row v]
    have hj := row_lt v
    by_cases hi : colm m x v = (q : ZMod m)
    · rw [hi]
      exact ((hA _ hj).trans hB).trans (hC _ n19 0 hx)
    · exact (hC _ hi _ hj).trans (hD _ hj)
  exact ⟨fun u v => (hall u).trans (hall v).symm⟩

/-! ### `J2'` -/

theorem J2_connected (hW : WPath H1 p q)
    (hc2 : ∀ i : ZMod m, Relation.ReflTransGen (R2 H1 p q) i (cA m p q) ∨
      Relation.ReflTransGen (R2 H1 p q) i (cB m q))
    (hc3 : (Relation.ReflTransGen (R2 H1 p q) (cA m p q) 0 ∧
        Relation.ReflTransGen (R2 H1 p q) (cB m q) p) ∨
      (Relation.ReflTransGen (R2 H1 p q) (cA m p q) p ∧
        Relation.ReflTransGen (R2 H1 p q) (cB m q) 0)) :
    (G H1 x p q 1).Connected := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
    n20⟩ := specials_ne h
  have hx := x_pos (x := x)
  have hstep : ∀ i i' j, j < x → R2 H1 p q i i' →
      (G H1 x p q 1).Reachable (pt m x i j) (pt m x i' j) := by
    rintro i i' j hj ⟨hcirc, hn, hab, hde⟩
    refine reach_edge h hj hcirc ?_ ?_
    · intro u hu
      rw [hu] at hn hab hde
      unfold hcolP
      rw [if_neg, if_neg, if_neg hn]
      · rintro ⟨rfl, -⟩; exact hde (by simp)
      · rintro ⟨rfl, -⟩; exact hab (by rw [cA_add_p h])
    · intro u hu
      rw [hu] at hn
      unfold hcolQ
      rw [if_neg, if_neg, if_neg hn]
      · rintro ⟨rfl, -⟩; exact hn (by rw [q_add_q]; exact hW.cb)
      · rintro ⟨rfl, -⟩; exact hn (by simpa using hW.dc)
  have hR : ∀ {i i'}, Relation.ReflTransGen (R2 H1 p q) i i' → ∀ j, j < x →
      (G H1 x p q 1).Reachable (pt m x i j) (pt m x i' j) :=
    fun hr j hj => reach_rtc h hstep hr hj
  have hde0 : (G H1 x p q 1).Reachable (pt m x 0 0) (pt m x p 0) := by
    have := reachP h hx (H1 := H1) (i := 0) (j := 0) (k := 1) (by
      rw [hcolP_0 h hW]; simp)
    rwa [zero_add] at this
  have hrow0 : (G H1 x p q 1).Reachable (pt m x (cB m q) 0) (pt m x (cA m p q) 0) := by
    rcases hc3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ((hR h2 0 hx).trans hde0.symm).trans (hR h1 0 hx).symm
    · exact ((hR h2 0 hx).trans hde0).trans (hR h1 0 hx).symm
  have hAB : ∀ j, j < x →
      (G H1 x p q 1).Reachable (pt m x (cA m p q) j) (pt m x (cA m p q) 0) ∧
      (G H1 x p q 1).Reachable (pt m x (cB m q) j) (pt m x (cA m p q) 0) := by
    intro j hj
    induction j with
    | zero => exact ⟨Reachable.refl _, hrow0⟩
    | succ j ih =>
      obtain ⟨ihA, ihB⟩ := ih (by omega)
      rcases Nat.mod_two_eq_zero_or_one j with hpar | hpar
      · exact ⟨(reachV h hj (by simp [vcol, n15, n13, hpar])).symm.trans ihA,
          (reachV h hj (by simp [vcol, n19, n17, hpar])).symm.trans ihB⟩
      · have hodd : j % 2 ≠ 0 := by omega
        have hf : ∀ f : ZMod m, (Relation.ReflTransGen (R2 H1 p q) f (cA m p q) ∨
            Relation.ReflTransGen (R2 H1 p q) f (cB m q)) →
            (G H1 x p q 1).Reachable (pt m x f j) (pt m x (cA m p q) 0) := by
          rintro f (hf | hf)
          · exact (hR hf j (by omega)).trans ihA
          · exact (hR hf j (by omega)).trans ihB
        have hd : (G H1 x p q 1).Reachable (pt m x 0 (j + 1)) (pt m x (cA m p q) 0) :=
          (reachV h hj (by simp [vcol, n2, n4, hodd])).symm.trans (hf 0 (hc2 0))
        have he : (G H1 x p q 1).Reachable (pt m x p (j + 1)) (pt m x (cA m p q) 0) :=
          (reachV h hj (by simp [vcol, n6, n8, hodd])).symm.trans (hf p (hc2 p))
        rcases hc3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨(hR h1 _ hj).trans hd, (hR h2 _ hj).trans he⟩
        · exact ⟨(hR h1 _ hj).trans he, (hR h2 _ hj).trans hd⟩
  have hall : ∀ v, (G H1 x p q 1).Reachable v (pt m x (cA m p q) 0) := by
    intro v
    rw [← pt_colm_row v]
    have hj := row_lt v
    rcases hc2 (colm m x v) with hr | hr
    · exact (hR hr _ hj).trans (hAB _ hj).1
    · exact (hR hr _ hj).trans (hAB _ hj).2
  exact ⟨fun u v => (hall u).trans (hall v).symm⟩

/-! ### `J3'` -/

theorem vcol_ns {c : ℕ} (hc : c < m) (hns : NS p q c) (j : ℕ) :
    vcol p q ((c : ZMod m)) j = 2 := by
  have hp := h.p_pos
  have hpq := h.p_lt_q
  have hqm := h.two_q_lt
  obtain ⟨h0, h1, h2, h3, h4⟩ := hns
  have e0 : (c : ZMod m) ≠ 0 := by
    rw [← Nat.cast_zero]; exact ne_cast hc (by omega) h0
  have e1 : (c : ZMod m) ≠ p := ne_cast hc (by omega) h1
  have e2 : (c : ZMod m) ≠ q := ne_cast hc (by omega) h2
  have e3 : (c : ZMod m) ≠ cA m p q := ne_cast hc (by omega) h3
  have e4 : (c : ZMod m) ≠ cB m q := ne_cast hc (by omega) h4
  simp [vcol, e0, e1, e2, e3, e4]

/-- A run of consecutive vertices `lo, ..., hi` whose edges are all in `J3'`. -/
theorem run {lo hi : ℕ} (hle : lo ≤ hi) (hhi : hi ≤ m * x)
    (hgood : ∀ u, lo ≤ u → u < hi → u % x + 1 = x ∨ (u / x < m ∧ NS p q (u / x))) :
    (G H1 x p q 2).Reachable ((lo : ℕ) : ZMod (m * x)) ((hi : ℕ) : ZMod (m * x)) := by
  induction hi, hle using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    refine (ih (by omega) (fun u h1 h2 => hgood u h1 (by omega))).trans ?_
    have hval : ((n : ℕ) : ZMod (m * x)).val = n := ZMod.val_natCast_of_lt (by omega)
    have hc : fcol H1 x p q ((n : ℕ) : ZMod (m * x)) 0 = 2 := by
      rw [fcol0, row, colm, hval]
      rcases hgood n hn (by omega) with h1 | ⟨h1, h2⟩
      · rw [if_pos h1]
      · split_ifs
        · rfl
        · exact vcol_ns h h1 h2 _
    have := reach_of_fcol h hc
    rwa [δf0, ← Nat.cast_succ] at this

/-- Walking forward from `u` to the top of the next special column `c'`. -/
theorem to_special {u c' : ℕ} (hc' : c' ≤ m) (hcu : u / x < c')
    (hns : ∀ c'', u / x ≤ c'' → c'' < c' → NS p q c'') :
    (G H1 x p q 2).Reachable ((u : ℕ) : ZMod (m * x)) (((c' * x : ℕ)) : ZMod (m * x)) := by
  have hx := x_pos (x := x)
  have hu : u < c' * x := (Nat.div_lt_iff_lt_mul hx).1 hcu
  refine run h hu.le (Nat.mul_le_mul_right x hc') ?_
  intro w hw1 hw2
  right
  have hlo : u / x ≤ w / x := Nat.div_le_div_right hw1
  have hhi : w / x < c' := (Nat.div_lt_iff_lt_mul hx).2 hw2
  exact ⟨by omega, hns _ hlo hhi⟩

/-- The long paths of `J3'` between consecutive special columns `c < c'`. -/
theorem long {c c' : ℕ} (hcc : c < c') (hc' : c' ≤ m)
    (hns : ∀ c'', c < c'' → c'' < c' → NS p q c'') :
    (G H1 x p q 2).Reachable (((c * x + (x - 1) : ℕ)) : ZMod (m * x))
      (((c' * x : ℕ)) : ZMod (m * x)) := by
  have hx := x_pos (x := x)
  have h2 : (c + 1) * x = c * x + x := by ring
  have h1 : c * x + (x - 1) ≤ c' * x := by
    have : (c + 1) * x ≤ c' * x := Nat.mul_le_mul_right x hcc
    omega
  refine run h h1 (Nat.mul_le_mul_right x hc') ?_
  intro u hu1 hu2
  by_cases hu : u < (c + 1) * x
  · left
    have : u = (x - 1) + c * x := by omega
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · right
    have hlo : c + 1 ≤ u / x := (Nat.le_div_iff_mul_le hx).2 (by omega)
    have hhi : u / x < c' := (Nat.div_lt_iff_lt_mul hx).2 hu2
    exact ⟨by omega, hns _ (by omega) hhi⟩

theorem J3_connected : (G H1 x p q 2).Connected := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19,
    n20⟩ := specials_ne h
  have hx := x_pos (x := x)
  have hp := h.p_pos
  have hpq := h.p_lt_q
  have hqm := h.two_q_lt
  have hcA : cA m p q = ((2 * q - p : ℕ) : ZMod m) := rfl
  have hcB : cB m q = ((2 * q : ℕ) : ZMod m) := rfl
  have h0 : (0 : ZMod m) = ((0 : ℕ) : ZMod m) := Nat.cast_zero.symm
  have pc : ∀ {c : ℕ}, c < m → ∀ j, pt m x (c : ZMod m) j = ((c * x + j : ℕ) : ZMod (m * x)) :=
    fun hc j => pt_natCast hc j
  -- long paths
  have L1 : (G H1 x p q 2).Reachable (pt m x 0 (x - 1)) (pt m x p 0) := by
    rw [h0, pc (by omega), pc (by omega), Nat.add_zero]
    have := long h (H1 := H1) (c := 0) (c' := p) hp (by omega)
      (fun c'' h1 h2 => ⟨by omega, by omega, by omega, by omega, by omega⟩)
    simpa using this
  have L2 : (G H1 x p q 2).Reachable (pt m x p (x - 1)) (pt m x q 0) := by
    rw [pc (by omega), pc (by omega), Nat.add_zero]
    exact long h (c := p) (c' := q) hpq (by omega)
      (fun c'' h1 h2 => ⟨by omega, by omega, by omega, by omega, by omega⟩)
  have L3 : (G H1 x p q 2).Reachable (pt m x q (x - 1)) (pt m x (cA m p q) 0) := by
    rw [hcA, pc (by omega), pc (by omega), Nat.add_zero]
    exact long h (c := q) (c' := 2 * q - p) (by omega) (by omega)
      (fun c'' h1 h2 => ⟨by omega, by omega, by omega, by omega, by omega⟩)
  have L4 : (G H1 x p q 2).Reachable (pt m x (cA m p q) (x - 1)) (pt m x (cB m q) 0) := by
    rw [hcA, hcB, pc (by omega), pc (by omega), Nat.add_zero]
    exact long h (c := 2 * q - p) (c' := 2 * q) (by omega) (by omega)
      (fun c'' h1 h2 => ⟨by omega, by omega, by omega, by omega, by omega⟩)
  have L5 : (G H1 x p q 2).Reachable (pt m x (cB m q) (x - 1)) (pt m x 0 0) := by
    rw [hcB, h0, pc (by omega), pc (by omega), Nat.add_zero, Nat.zero_mul, Nat.cast_zero]
    have := long h (H1 := H1) (c := 2 * q) (c' := m) (by omega) le_rfl
      (fun c'' h1 h2 => ⟨by omega, by omega, by omega, by omega, by omega⟩)
    simpa [ZMod.natCast_self] using this
  -- gadget edges
  have Gcd : ∀ j, j < x → swE x j → (G H1 x p q 2).Reachable (pt m x 0 j) (pt m x q j) := by
    intro j hj hs
    have := reachQ h hj (H1 := H1) (i := 0) (k := 2) (by unfold hcolQ; simp [hs])
    rwa [zero_add] at this
  have Gde : ∀ j, j < x → swO x j → (G H1 x p q 2).Reachable (pt m x 0 j) (pt m x p j) := by
    intro j hj hs
    have := reachP h hj (H1 := H1) (i := 0) (k := 2) (by unfold hcolP; simp [n3, hs])
    rwa [zero_add] at this
  have Gab : ∀ j, j < x → swE x j →
      (G H1 x p q 2).Reachable (pt m x (cA m p q) j) (pt m x (cB m q) j) := by
    intro j hj hs
    have := reachP h hj (H1 := H1) (i := cA m p q) (k := 2) (by unfold hcolP; simp [hs])
    rwa [cA_add_p h] at this
  have Gcb : ∀ j, j < x → swO x j →
      (G H1 x p q 2).Reachable (pt m x q j) (pt m x (cB m q) j) := by
    intro j hj hs
    have := reachQ h hj (H1 := H1) (i := q) (k := 2) (by unfold hcolQ; simp [n9, hs])
    rwa [q_add_q] at this
  have Ga : ∀ j, j % 2 = 1 → j + 1 < x →
      (G H1 x p q 2).Reachable (pt m x (cA m p q) j) (pt m x (cA m p q) (j + 1)) := by
    intro j hpar hj
    exact reachV h hj (by simp [vcol, n15, n16, n13, n14, show j % 2 ≠ 0 by omega])
  have Ge : ∀ j, j % 2 = 0 → j + 1 < x →
      (G H1 x p q 2).Reachable (pt m x p j) (pt m x p (j + 1)) := by
    intro j hpar hj
    exact reachV h hj (by simp [vcol, n6, n5, n7, n8, hpar])
  -- middle rows are internally connected, and connected to `e_0`
  have rowc : ∀ j, 1 ≤ j → j + 1 < x →
      (G H1 x p q 2).Reachable (pt m x 0 j) (pt m x p j) ∧
      (G H1 x p q 2).Reachable (pt m x q j) (pt m x p j) ∧
      (G H1 x p q 2).Reachable (pt m x (cB m q) j) (pt m x p j) ∧
      (G H1 x p q 2).Reachable (pt m x (cA m p q) j) (pt m x p j) := by
    intro j hj1 hj2
    have sE : swE x j := Or.inr hj2
    have sO : swO x j := by
      show (j % 2 = 1 ∧ j + 1 < x) ∨ (j % 2 = 0 ∧ 0 < j); omega
    have d := Gde j (by omega) sO
    have c := (Gcd j (by omega) sE).symm.trans d
    have b := (Gcb j (by omega) sO).symm.trans c
    exact ⟨d, c, b, (Gab j (by omega) sE).trans b⟩
  have mid : ∀ j, 1 ≤ j → j + 1 < x → (G H1 x p q 2).Reachable (pt m x p j) (pt m x p 0) := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base => intro h2; exact (Ge 0 rfl (by omega)).symm
    | succ j hj ih =>
      intro h2
      rcases Nat.mod_two_eq_zero_or_one j with hpar | hpar
      · exact (Ge j hpar (by omega)).symm.trans (ih (by omega))
      · have r1 := (rowc j hj (by omega)).2.2.2
        have r2 := (rowc (j + 1) (by omega) h2).2.2.2
        exact ((r2.symm.trans (Ga j hpar (by omega)).symm).trans r1).trans (ih (by omega))
  -- the special vertices of rows `0` and `x - 1`
  have hrows : ∀ X : ZMod m, (X = 0 ∨ X = p ∨ X = q ∨ X = cA m p q ∨ X = cB m q) →
      (G H1 x p q 2).Reachable (pt m x X 0) (pt m x 0 0) ∧
      (G H1 x p q 2).Reachable (pt m x X (x - 1)) (pt m x 0 0) := by
    rcases Nat.lt_or_ge x 2 with hx2 | hx2
    · have hx1 : x - 1 = 0 := by omega
      rw [hx1] at L1 L2 L3 L4 L5 ⊢
      have e0 := L1.symm
      have c0 := L2.symm.trans e0
      have a0 := L3.symm.trans c0
      have b0 := L4.symm.trans a0
      rintro X (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨Reachable.refl _, Reachable.refl _⟩
      · exact ⟨e0, e0⟩
      · exact ⟨c0, c0⟩
      · exact ⟨a0, a0⟩
      · exact ⟨b0, b0⟩
    · have c0 := (Gcd 0 hx (Or.inr (by omega))).symm
      have ab0 := Gab 0 hx (Or.inr (by omega))
      have eL := L2.trans c0
      rcases Nat.mod_two_eq_zero_or_one (x - 1) with hpar | hpar
      · have sO : swO x (x - 1) := by
          show ((x - 1) % 2 = 1 ∧ x - 1 + 1 < x) ∨ ((x - 1) % 2 = 0 ∧ 0 < x - 1); omega
        have cL := (Gcb (x - 1) (by omega) sO).trans L5
        have a0 := L3.symm.trans cL
        have b0 := ab0.symm.trans a0
        have aL := L4.trans b0
        have dL := (Gde (x - 1) (by omega) sO).trans eL
        have e0 := L1.symm.trans dL
        rintro X (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨Reachable.refl _, dL⟩
        · exact ⟨e0, eL⟩
        · exact ⟨c0, cL⟩
        · exact ⟨a0, aL⟩
        · exact ⟨b0, L5⟩
      · have sE : swE x (x - 1) := Or.inl hpar
        have aL := (Gab (x - 1) (by omega) sE).trans L5
        have b0 := L4.symm.trans aL
        have a0 := ab0.trans b0
        have cL := L3.trans a0
        have dL := (Gcd (x - 1) (by omega) sE).trans cL
        have e0 := L1.symm.trans dL
        rintro X (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨Reachable.refl _, dL⟩
        · exact ⟨e0, eL⟩
        · exact ⟨c0, cL⟩
        · exact ⟨a0, aL⟩
        · exact ⟨b0, L5⟩
  have hspecial : ∀ X : ZMod m, (X = 0 ∨ X = p ∨ X = q ∨ X = cA m p q ∨ X = cB m q) →
      ∀ j, j < x → (G H1 x p q 2).Reachable (pt m x X j) (pt m x 0 0) := by
    intro X hX j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact (hrows X hX).1
    by_cases hjl : j = x - 1
    · rw [hjl]; exact (hrows X hX).2
    have e0 := (hrows p (Or.inr (Or.inl rfl))).1
    have hm := (mid j hj0 (by omega)).trans e0
    obtain ⟨d, c, b, a⟩ := rowc j hj0 (by omega)
    rcases hX with rfl | rfl | rfl | rfl | rfl
    · exact d.trans hm
    · exact hm
    · exact c.trans hm
    · exact a.trans hm
    · exact b.trans hm
  -- every vertex
  have hall : ∀ v, (G H1 x p q 2).Reachable v (pt m x 0 0) := by
    intro v
    set u := v.val with hu
    have hvu : v = ((u : ℕ) : ZMod (m * x)) := (ZMod.natCast_zmod_val v).symm
    have hum : u < m * x := ZMod.val_lt v
    obtain ⟨c, hc⟩ : ∃ c, u / x = c := ⟨_, rfl⟩
    have hcm : u / x < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hum)
    have hpt : v = pt m x ((u / x : ℕ) : ZMod m) (u % x) := by
      rw [pc hcm, Nat.div_add_mod', hvu]
    have hj : u % x < x := Nat.mod_lt _ hx
    by_cases hs : u / x = 0 ∨ u / x = p ∨ u / x = q ∨ u / x = 2 * q - p ∨ u / x = 2 * q
    · rw [hpt]
      refine hspecial _ ?_ _ hj
      rcases hs with hs | hs | hs | hs | hs <;> rw [hs]
      · exact Or.inl Nat.cast_zero
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rw [hvu]
      have tgt : ∀ c', c' < m → (c' = 0 ∨ c' = p ∨ c' = q ∨ c' = 2 * q - p ∨ c' = 2 * q) →
          (G H1 x p q 2).Reachable (((c' * x : ℕ)) : ZMod (m * x)) (pt m x 0 0) := by
        intro c' hc' hsp
        have := hspecial ((c' : ℕ) : ZMod m) (by
          rcases hsp with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl Nat.cast_zero
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))) 0 hx
        rwa [pc hc', Nat.add_zero] at this
      rcases Nat.lt_or_ge (u / x) p with h1 | h1
      · exact (to_special h (c' := p) (by omega) h1 (fun c'' h2 h3 =>
          ⟨by omega, by omega, by omega, by omega, by omega⟩)).trans
          (tgt p (by omega) (Or.inr (Or.inl rfl)))
      rcases Nat.lt_or_ge (u / x) q with h2 | h2
      · exact (to_special h (c' := q) (by omega) h2 (fun c'' h3 h4 =>
          ⟨by omega, by omega, by omega, by omega, by omega⟩)).trans
          (tgt q (by omega) (Or.inr (Or.inr (Or.inl rfl))))
      rcases Nat.lt_or_ge (u / x) (2 * q - p) with h3 | h3
      · exact (to_special h (c' := 2 * q - p) (by omega) h3 (fun c'' h4 h5 =>
          ⟨by omega, by omega, by omega, by omega, by omega⟩)).trans
          (tgt _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      rcases Nat.lt_or_ge (u / x) (2 * q) with h4 | h4
      · exact (to_special h (c' := 2 * q) (by omega) h4 (fun c'' h5 h6 =>
          ⟨by omega, by omega, by omega, by omega, by omega⟩)).trans
          (tgt _ (by omega) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · have := to_special h (H1 := H1) (u := u) (c' := m) le_rfl hcm (fun c'' h5 h6 =>
          ⟨by omega, by omega, by omega, by omega, by omega⟩)
        have h00 : pt m x 0 0 = ((m * x : ℕ) : ZMod (m * x)) := by
          rw [ZMod.natCast_self, h0, pc (by omega)]; simp
        rw [h00]; exact this
  exact ⟨fun u v => (hall u).trans (hall v).symm⟩

end Conn

end Dean
end Alspach
