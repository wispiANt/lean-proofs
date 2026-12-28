module

public import FixedProof.Greedy.Core

@[expose] public section

/-! Lemma 31 for abstract designations: the change of the mean at a random start, and the conclusion. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Greedy
variable {M M' r K B L : ℕ} {e : ℕ → ℕ}
variable {Δ : Type*} [Fintype Δ] {ω : Δ → ℝ} {G : Δ → Acc M M'} {S Q : ℝ}

theorem Tc_sum (G : Acc M M') (i : ℕ) (p p' : ℤ) [∀ l, Decidable (At K e G i p p' l)] :
    (Tc K B L e G i p p' : ℝ) = -(B : ℝ) + ∑ l ∈ Ioc (-(B : ℤ)) L, if At K e G i p p' l then (1 : ℝ) else 0 := by
  unfold Tc
  rw [sum_boole]; push_cast; congr 3; ext; simp

namespace Law
variable (w : Law M M' r K B L e ω G S Q)
include w

/-- one start against the next, for one offset of the row -/
theorem term_le {a : ℕ} (h1 : 1 ≤ a) (h2 : a + 2 ≤ r) {j l : ℤ} (hj1 : -(a * B : ℤ) < j) (hj2 : j ≤ a * L) (hl1 : -(B : ℤ) < l) (hl2 : l ≤ L)
    (Fl : ℤ → Δ → Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → ℝ)
    (hF : ∀ j' : ℤ, -(a * B : ℤ) ≤ j' → j' ≤ a * L → ∀ δ π π', Fl j' δ π π' =
      if l ≤ Tc K B L e (tw (G δ) π π') a (a * K + j') (E e a - j') then 1 else 0) :
    |Ew M M' ω (fun δ π π' => ((if j ≤ J K B L e (tw (G δ) π π') a then (1 : ℝ) else 0) - if j ≤ 0 then 1 else 0) *
      (Fl j δ π π' - Fl (j - 1) δ π π'))| ≤ (4 * r : ℝ) ^ 4 / M *
      (√(Ew M M' ω fun δ π π' => ((if j ≤ J K B L e (tw (G δ) π π') a then (1 : ℝ) else 0) - if j ≤ 0 then 1 else 0) ^ 2) *
        √(Ew M M' ω fun δ π π' => (Fl j δ π π' - if l ≤ 0 then 1 else 0) ^ 2)) := by
  classical
  have s := w.size
  have hr := s.hr
  have a1 := s.rB; have a2 := s.MZ; have a3 := Sizes.mulK (r := r) (K := K) (a := a + 1) (by omega); have a4 := s.LB; have a5 := s.BK
  have a6 := Sizes.mulB (r := r) (B := B) (a := a) (by omega); have a7 := s.mulL (a := a) (by omega)
  have a8 : ((a + 1 : ℕ) : ℤ) * K = a * K + K := by push_cast; ring
  have r1 : (0 : ℤ) ≤ r * r := by positivity
  have r3 : 3 * (B : ℤ) ≤ r * B := by gcongr; exact_mod_cast hr
  have b1 : (K : ℤ) ≤ a * K := by
    have : (1 : ℤ) * K ≤ a * K := by gcongr; exact_mod_cast h1
    linarith
  have b2 := E_mono e (show 1 ≤ a by omega); rw [E_succ, E_zero] at b2
  have b3 := s.re (i := 0) (by omega)
  have aB : (0 : ℤ) ≤ a * B := by positivity
  have aB' : (a : ℤ) * B ≤ a * K - a * r := by
    have : (a : ℤ) * (B + r) ≤ a * K := by gcongr; exact_mod_cast a5
    linarith
  have ar : (1 : ℤ) ≤ a * r := by exact_mod_cast Nat.mul_pos h1 (by omega)
  have rm : ∀ j' : ℤ, -(a * B : ℤ) ≤ j' → j' ≤ a * L → Room M M' K B L e a (a * K + j') (E e a - j') := fun j' x1 x2 =>
    s.room (by omega) (by omega) (by omega) (by omega)
  obtain ⟨q1, q2, q3, q4⟩ := rm j hj1.le hj2
  obtain ⟨q1', q2', q3', q4'⟩ := rm (j - 1) (by omega) (by omega)
  have hLe := s.Le (i := a) (by omega)
  -- the sets
  set P := iv M 0 (a * K + j) with hP
  set P' := iv M' 0 (E e a - j) with hP'
  set Y := iv M (a * K + j) (a * K + j + K + l) with hY
  set Y' := iv M' (E e a - j) (E e a - j + e a - l) with hY'
  set Y₁ := iv M (a * K + (j - 1)) (a * K + (j - 1) + K + l) with hY₁
  set Y₁' := iv M' (E e a - (j - 1)) (E e a - (j - 1) + e a - l) with hY₁'
  let U : Δ → Finset (Fin M) → Finset (Fin M') → ℝ := fun δ X X' => (if Feas K e (G δ) a j X X' then 1 else 0) - if j ≤ 0 then 1 else 0
  let V : Δ → Finset (Fin M) → Finset (Fin M') → ℝ := fun δ X X' => (if G δ a l X X' then 1 else 0) - if l ≤ 0 then 1 else 0
  have eU : ∀ δ π π', ((if j ≤ J K B L e (tw (G δ) π π') a then (1 : ℝ) else 0) - if j ≤ 0 then 1 else 0) = U δ (π • P) (π' • P') := fun δ π π' => by
    simp only [U]; congr 1
    exact if_congr ((le_J s ((w.rules δ).tw π π') h1 (by omega) hj1 hj2).trans Feas_tw) rfl rfl
  have eV : ∀ δ π π', Fl j δ π π' - (if l ≤ 0 then 1 else 0) = V δ (π • Y) (π' • Y') := fun δ π π' => by
    rw [hF j hj1.le hj2]; simp only [V]; congr 1
    exact if_congr (le_Tc ((w.rules δ).tw π π') (by omega) (rm j hj1.le hj2) hLe) rfl rfl
  have eV₁ : ∀ δ π π', Fl (j - 1) δ π π' - (if l ≤ 0 then 1 else 0) = V δ (π • Y₁) (π' • Y₁') := fun δ π π' => by
    rw [hF (j - 1) (by omega) (by omega)]; simp only [V]; congr 1
    exact if_congr (le_Tc ((w.rules δ).tw π π') (by omega) (rm (j - 1) (by omega) (by omega)) hLe) rfl rfl
  have eD : ∀ δ π π', Fl j δ π π' - Fl (j - 1) δ π π' = V δ (π • Y) (π' • Y') - V δ (π • Y₁) (π' • Y₁') := fun δ π π' => by
    rw [← eV, ← eV₁]; ring
  simp only [eU, eV, eD]
  -- the sizes
  have cP : (P.card : ℤ) = a * K + j := by rw [hP, card_iv le_rfl (by omega) (by omega)]; ring
  have cY : (Y.card : ℤ) = K + l := by rw [hY, card_iv (by omega) (by omega) (by omega)]; ring
  have cY₁ : (Y₁.card : ℤ) = K + l := by rw [hY₁, card_iv (by omega) (by omega) (by omega)]; ring
  have cY' : (Y'.card : ℤ) = e a - l := by rw [hY', card_iv (by omega) (by omega) (by omega)]; ring
  have cY₁' : (Y₁'.card : ℤ) = e a - l := by rw [hY₁', card_iv (by omega) (by omega) (by omega)]; ring
  have rr : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have MR : (M : ℝ) = r * K + 1 := by exact_mod_cast a2
  have hp : 1 / (4 * r : ℝ) * M ≤ K / 2 := by
    rw [MR, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; nlinarith
  have K5 : 5 * (B : ℝ) + 9 ≤ K := by
    have h3 : (3 : ℤ) ≤ r := by exact_mod_cast hr
    have h9 : (9 : ℤ) ≤ r * r := by nlinarith
    have : 5 * (B : ℤ) + 9 ≤ K := by omega
    exact_mod_cast this
  have f1 : (K : ℤ) - B ≤ a * K + j := by
    have x1 : (0 : ℤ) ≤ ((a : ℤ) - 1) * (K - B) := mul_nonneg (by omega) (by omega)
    have x2 : ((a : ℤ) - 1) * (K - B) = a * K - a * B - K + B := by ring
    omega
  have f1' : (K : ℝ) - B ≤ a * K + j := by exact_mod_cast f1
  have f2 : (a * K + j : ℤ) + (K + l) ≤ r * K - K + 2 * B := by omega
  have f2' : (a * K + j : ℝ) + (K + l) ≤ r * K - K + 2 * B := by exact_mod_cast f2
  have f3 : (P.card : ℝ) = a * K + j := by exact_mod_cast cP
  have f4 : (Y.card : ℝ) = K + l := by exact_mod_cast cY
  have f5 : -(B : ℝ) < l := by exact_mod_cast hl1
  have key := list_le w.nonneg (p₁ := 1 / (4 * r)) (by positivity) (M := M) (by omega) (P := P) (Q := Y) (Q₁ := Y₁)
    (disjoint_left.mpr fun x h h' => by rw [hP, mem_iv] at h; rw [hY, mem_iv] at h'; omega)
    (by
      have : P ∩ Y₁ = iv M (a * K + j - 1) (a * K + j) := by
        ext x; rw [mem_inter, hP, hY₁, mem_iv, mem_iv, mem_iv]; omega
      have h3 := card_iv (M := M) (p := a * K + j - 1) (q := a * K + j) (by omega) (by omega) (by omega)
      rw [this]; omega)
    (by omega)
    (by rw [f3]; linarith)
    (by rw [f4]; linarith)
    (by rw [f3, f4]; linarith)
    (P' := P') (Q' := Y') (Q₁' := Y₁')
    (disjoint_left.mpr fun x h h' => by rw [hP', mem_iv] at h; rw [hY', mem_iv] at h'; omega)
    (disjoint_left.mpr fun x h h' => by rw [hP', mem_iv] at h; rw [hY₁', mem_iv] at h'; omega)
    (by omega) U V
  refine key.trans_eq ?_
  congr 1
  have : (M : ℝ) ≠ 0 := by rw [MR]; positivity
  field_simp

/-- the mean of the cutoff at the random start `J a` -/
theorem start_le {a : ℕ} (h2 : a + 2 ≤ r) :
    |Ew M M' ω (fun δ π π' => (Tc K B L e (tw (G δ) π π') a (a * K + J K B L e (tw (G δ) π π') a) (E e a - J K B L e (tw (G δ) π π') a) : ℝ)) -
      Ew M M' ω (fun δ π π' => (Tc K B L e (tw (G δ) π π') a 0 0 : ℝ))| ≤ (4 * r : ℝ) ^ 4 / M * (2 * W r Q S) ^ 2 := by
  classical
  have s := w.size
  have hr := s.hr
  have k0 : (0 : ℝ) ≤ (4 * r : ℝ) ^ 4 / M := by positivity
  rcases Nat.eq_zero_or_pos a with rfl | h1
  · simp only [J_zero, E_zero, Nat.cast_zero, zero_mul, add_zero, sub_self, abs_zero]; positivity
  have a6 := Sizes.mulB (r := r) (B := B) (a := a) (by omega); have a7 := s.mulL (a := a) (by omega)
  have a4 := s.LB; have a5 := s.BK
  have r3 : 3 * (B : ℤ) ≤ r * B := by gcongr; exact_mod_cast hr
  have aB : (0 : ℤ) ≤ a * B := by positivity
  have aL : (0 : ℤ) ≤ a * L := by positivity
  have rm : ∀ j' : ℤ, -(a * B : ℤ) ≤ j' → j' ≤ a * L → Room M M' K B L e a (a * K + j') (E e a - j') := fun j' x1 x2 =>
    s.room (by omega) (by omega) (by omega) (by omega)
  have hLe := s.Le (i := a) (by omega)
  let Fl : ℤ → ℤ → Δ → Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → ℝ := fun l j δ π π' =>
    if l ≤ Tc K B L e (tw (G δ) π π') a (a * K + j) (E e a - j) then 1 else 0
  have eT : ∀ j : ℤ, -(a * B : ℤ) ≤ j → j ≤ a * L → ∀ δ π π', (Tc K B L e (tw (G δ) π π') a (a * K + j) (E e a - j) : ℝ) =
      -(B : ℝ) + ∑ l ∈ Ioc (-(B : ℤ)) L, Fl l j δ π π' := fun j x1 x2 δ π π' => by
    rw [Tc_sum]
    congr 1
    exact sum_congr rfl fun l _ => if_congr (le_Tc ((w.rules δ).tw π π') (by omega) (rm j x1 x2) hLe).symm rfl rfl
  -- the telescoping sum
  have tel : ∀ δ π π', (Tc K B L e (tw (G δ) π π') a (a * K + J K B L e (tw (G δ) π π') a) (E e a - J K B L e (tw (G δ) π π') a) : ℝ) -
      Tc K B L e (tw (G δ) π π') a (a * K + 0) (E e a - 0) = ∑ j ∈ Ioc (-((a * B : ℕ) : ℤ)) (a * L : ℕ), ∑ l ∈ Ioc (-(B : ℤ)) L,
        ((if j ≤ J K B L e (tw (G δ) π π') a then (1 : ℝ) else 0) - if j ≤ 0 then 1 else 0) * (Fl l j δ π π' - Fl l (j - 1) δ π π') := fun δ π π' => by
    have h3 := J_ge (K := K) (B := B) (L := L) (e := e) (G := tw (G δ) π π') a
    have h4 := J_le (K := K) (B := B) (L := L) (e := e) (G := tw (G δ) π π') a
    have := telescope (fun j => (Tc K B L e (tw (G δ) π π') a (a * K + j) (E e a - j) : ℝ)) (A := -((a * B : ℕ) : ℤ)) (A' := (a * L : ℕ))
      (J := J K B L e (tw (G δ) π π') a) (by push_cast; exact h3) (by push_cast; exact h4) (by push_cast; omega) (by push_cast; omega)
    rw [this]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_Ioc] at hj; push_cast at hj
    rw [eT j (by omega) (by omega), eT (j - 1) (by omega) (by omega), ← mul_sum, sum_sub_distrib]; ring
  have e0 : Ew M M' ω (fun δ π π' => (Tc K B L e (tw (G δ) π π') a (a * K + 0) (E e a - 0) : ℝ)) =
      Ew M M' ω fun δ π π' => (Tc K B L e (tw (G δ) π π') a 0 0 : ℝ) := w.move (by omega) (rm 0 (by omega) aL) fun t => (t : ℝ)
  rw [← e0, ← Ew_sub, Ew_congr tel, Ew_sum]
  simp only [Ew_sum]
  set X : ℤ → ℝ := fun j => √(Ew M M' ω fun δ π π' =>
    ((if j ≤ J K B L e (tw (G δ) π π') a then (1 : ℝ) else 0) - if j ≤ 0 then 1 else 0) ^ 2) with hX
  set Y : ℤ → ℤ → ℝ := fun j l => √(Ew M M' ω fun δ π π' => (Fl l j δ π π' - if l ≤ 0 then 1 else 0) ^ 2) with hY
  have W0 : 0 ≤ W r Q S := by unfold W; have := w.hS; positivity
  calc _ ≤ ∑ j ∈ Ioc (-((a * B : ℕ) : ℤ)) (a * L : ℕ), ∑ l ∈ Ioc (-(B : ℤ)) L, (4 * r : ℝ) ^ 4 / M * (X j * Y j l) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_))
        rw [mem_Ioc] at hj hl; push_cast at hj
        exact w.term_le h1 h2 (by omega) (by omega) hl.1 hl.2 (Fl l) fun _ _ _ _ _ _ => rfl
    _ = (4 * r : ℝ) ^ 4 / M * ∑ j ∈ Ioc (-((a * B : ℕ) : ℤ)) (a * L : ℕ), X j * ∑ l ∈ Ioc (-(B : ℤ)) L, Y j l := by
        simp only [mul_sum]
    _ ≤ (4 * r : ℝ) ^ 4 / M * ∑ j ∈ Ioc (-((a * B : ℕ) : ℤ)) (a * L : ℕ), X j * (2 * W r Q S) := by
        gcongr with j hj
        rw [mem_Ioc] at hj; push_cast at hj
        exact w.sum_T (by omega) (rm j (by omega) (by omega))
    _ ≤ (4 * r : ℝ) ^ 4 / M * (2 * W r Q S * (2 * W r Q S)) := by
        rw [← sum_mul]; gcongr; exact w.sum_J h1 (by omega)
    _ = _ := by ring

/-- **Lemma 31** for abstract designations -/
theorem greedy : ∑ i ∈ range r, Ew M M' ω (fun δ π π' => (Tc K B L e (tw (G δ) π π') i 0 0 : ℝ)) ≤
    r * ((4 * r : ℝ) ^ 4 / M * (2 * W r Q S) ^ 2) := by
  have s := w.size
  have hr := s.hr
  set κ := (4 * r : ℝ) ^ 4 / M * (2 * W r Q S) ^ 2 with hκ
  have k0 : 0 ≤ κ := by positivity
  have ind : ∀ a : ℕ, a + 1 ≤ r → ∑ i ∈ range a, Ew M M' ω (fun δ π π' => (Tc K B L e (tw (G δ) π π') i 0 0 : ℝ)) - a * κ ≤
      Ew M M' ω fun δ π π' => (J K B L e (tw (G δ) π π') a : ℝ) := by
    intro a
    induction a with
    | zero => intro _; simp only [range_zero, sum_empty, J_zero]; unfold Ew; simp
    | succ a ih =>
      intro ha
      have h1 := ih (by omega)
      have h2 := (abs_le.mp (w.start_le (a := a) (by omega))).1
      have h3 : Ew M M' ω (fun δ π π' => (J K B L e (tw (G δ) π π') a : ℝ) +
          (Tc K B L e (tw (G δ) π π') a (a * K + J K B L e (tw (G δ) π π') a) (E e a - J K B L e (tw (G δ) π π') a) : ℝ)) ≤
          Ew M M' ω fun δ π π' => (J K B L e (tw (G δ) π π') (a + 1) : ℝ) :=
        Ew_mono w.nonneg fun δ _ π π' => by exact_mod_cast J_succ s ((w.rules δ).tw π π') (by omega)
      rw [Ew_add] at h3
      rw [sum_range_succ]; push_cast; rw [← hκ] at h2; linarith
  have h1 := ind (r - 1) (by omega)
  have h2 : Ew M M' ω (fun δ π π' => (J K B L e (tw (G δ) π π') (r - 1) : ℝ) +
      (Tc K B L e (tw (G δ) (π * Fin.revPerm) (π' * Fin.revPerm)) (r - 1) 0 0 : ℝ)) ≤ Ew M M' ω fun _ _ _ => 0 :=
    Ew_mono w.nonneg fun δ hδ π π' => by
      have hno : ¬ Feas K e (tw (G δ) π π') r 1 univ univ := by
        rw [Feas_tw, smul_finset_univ, smul_finset_univ]; exact w.none δ hδ
      exact_mod_cast J_last s ((w.rules δ).tw π π') hno (lastCut s (w.rules δ) π π')
  rw [Ew_add, Ew_move (Φ := fun δ π π' => (Tc K B L e (tw (G δ) π π') (r - 1) 0 0 : ℝ)) Fin.revPerm Fin.revPerm,
    show Ew M M' ω (fun _ _ _ => 0) = 0 by unfold Ew; simp] at h2
  have h3 := sum_range_succ (fun i => Ew M M' ω (fun δ π π' => (Tc K B L e (tw (G δ) π π') i 0 0 : ℝ))) (r - 1)
  rw [Nat.sub_add_cancel (by omega)] at h3
  rw [h3]
  have : ((r - 1 : ℕ) : ℝ) * κ ≤ r * κ := by gcongr; omega
  linarith

end Law
end Last.Greedy
