module

public import FixedProof.Greedy.Side

@[expose] public section

/-! Lemma 32. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m d K B L r t u : ℕ}
open Test (pos kap st layers)

/-! ## Rows with repeats are uniform chains -/

/-- the rotation of the outside positions that takes the last `D` positions to the first ones -/
theorem exists_turn {D : ℕ} (h : m + D ≤ n) : ∃ τ : Equiv.Perm (Fin n), ∀ x : Fin n,
    (τ x).val = if x.val < m then x.val else if x.val < m + D then x.val + (n - D - m) else x.val - D := by
  refine ⟨⟨fun x => ⟨if x.val < m then x.val else if x.val < m + D then x.val + (n - D - m) else x.val - D, ?_⟩,
    fun x => ⟨if x.val < m then x.val else if n - D ≤ x.val then x.val - (n - D - m) else x.val + D, ?_⟩, fun x => ?_, fun x => ?_⟩, fun x => rfl⟩
  · have := x.2; split <;> [skip; split] <;> omega
  · have := x.2; split <;> [skip; split] <;> omega
  · have := x.2; ext; dsimp only; split_ifs <;> omega
  · have := x.2; ext; dsimp only; split_ifs <;> omega

/-- a rotation takes the positions of a chain to those of a row with `D` repeats -/
theorem Frame.exists_row (s : Frame r n t u d m K L) {D : ℕ} (hD : D ≤ u + t - 1) :
    ∃ τ ∈ sides n m, (∀ x, (τ x).val = if x.val < m then x.val else if x.val < m + D then x.val + (n - D - m) else x.val - D) ∧
      ∀ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ), τ • start n m d (rank K l) = rowPos n m d D (rank K l) := by
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b4 := s.K3; have b5 := s.N3'; have b6 := s.mn
  obtain ⟨τ, hτ⟩ := exists_turn (n := n) (m := m) (D := D) (by omega)
  refine ⟨τ, fun x => by rw [hτ]; split <;> [skip; split] <;> omega, hτ, fun l hl => ?_⟩
  rw [mem_Ioc] at hl
  have e1 : ((rank K l : ℕ) : ℤ) = K + l := by unfold rank; omega
  ext x
  obtain ⟨x, rfl⟩ := τ.surjective x
  rw [mem_smul', mem_startS (by omega)]
  have := x.2
  simp only [rowPos, mem_filter, mem_univ, true_and, hτ]
  split_ifs <;> omega

theorem Test.exists_row (s : Frame r n t u d m K L) (f : Test n m d K ((r - 1) * L) L) {D : ℕ} (hD : D ≤ u + t - 1) :
    ∃ τ ∈ sides n m, (∀ x, (τ x).val = if x.val < m then x.val else if x.val < m + D then x.val + (n - D - m) else x.val - D) ∧
      ∀ σ, f.rowCut D σ = f.cut (σ * τ) := by
  classical
  obtain ⟨τ, h1, h2, h3⟩ := s.exists_row hD
  refine ⟨τ, h1, h2, fun σ => ?_⟩
  unfold rowCut cut
  congr 2
  exact congrArg card (filter_congr fun l hl => by rw [← h3 l hl, chain_eq, mul_smul])

theorem pt_turn {τ : Equiv.Perm (Fin n)} (h : τ ∈ sides n m) (Φ : Equiv.Perm (Fin n) → ℝ) (x z : Fin n) :
    pt m (fun σ => Φ (σ * τ)) x (τ z) = pt m Φ x z := by
  unfold pt; exact avg_mul_right h fun σ => Φ σ * if σ z = x then 1 else 0

/-! ## Conditional means of the cutoff -/

namespace Test
variable (f : Test n m d K ((r - 1) * L) L) (s : Frame r n t u d m K L)

/-- the row never contains the label -/
def Never (n m d K L r : ℕ) (I : Finset (Fin n)) (z : Fin n) : Prop := z ∈ I ∧ ∀ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ), z ∉ pos n m d K I l
/-- the row always contains the label -/
def Always (n m d K L r : ℕ) (I : Finset (Fin n)) (z : Fin n) : Prop := z ∈ I ∧ ∀ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ), z ∈ pos n m d K I l

include s in
theorem pt_cut {I : Finset (Fin n)} (hI : IsSide n m I) {x z : Fin n} (hx : x ∈ I) (hz : z ∈ I) :
    I.card * pt m (fun σ => (f.cut σ : ℝ)) x z = avg n m (fun σ => (f.cut σ : ℝ)) +
      ∑ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) L, ((if z ∈ pos n m d K I l then 1 else 0) - ((pos n m d K I l).card : ℝ) / I.card) * f.al I x l := by
  have M0 : (I.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨x, hx⟩).ne'
  have h1 : I.card * pt m (fun σ => (f.cut σ : ℝ)) x z = -(((r - 1) * L : ℕ) : ℝ) + ∑ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) L, I.card * pt m (f.fl l) x z := by
    rw [← mul_one (-(((r - 1) * L : ℕ) : ℝ)), ← pt_one hI hx hz, ← mul_sum, mul_left_comm, ← mul_add]
    congr 1
    unfold pt
    rw [← avg_mul, ← avg_sum, ← avg_add]
    refine avg_congr fun σ _ => ?_
    dsimp only
    rw [f.cut_sum, add_mul, sum_mul]; ring
  have h2 : avg n m (fun σ => (f.cut σ : ℝ)) = -(((r - 1) * L : ℕ) : ℝ) + ∑ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) L, avg n m (f.fl l) := by
    have h := avg_const (n := n) (m := m) (-(((r - 1) * L : ℕ) : ℝ))
    rw [← avg_sum]; nth_rw 1 [← h]
    rw [← avg_add]; exact avg_congr fun σ _ => f.cut_sum σ
  rw [h1, h2, add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  have w := f.two hI hx l
  rw [w.mean]
  unfold al
  split
  case isTrue h => rw [w.h1 z h]; field_simp; ring
  case isFalse h => rw [w.h2 z (mem_sdiff.mpr ⟨hz, h⟩)]; field_simp; ring

/-- the cutoff does not change when two positions outside all sets, or inside all sets, are exchanged -/
theorem cut_swap {I : Finset (Fin n)} {z z' : Fin n}
    (h : Never n m d K L r I z ∧ Never n m d K L r I z' ∨ Always n m d K L r I z ∧ Always n m d K L r I z') (σ : Equiv.Perm (Fin n)) :
    f.cut (σ * Equiv.swap z z') = f.cut σ := by
  have : ((f.cut (σ * Equiv.swap z z') : ℤ) : ℝ) = (f.cut σ : ℤ) := by
    rw [f.cut_sum, f.cut_sum]; congr 1
    refine sum_congr rfl fun l hl => ?_
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact f.fl_swap h.1 h'.1 (iff_of_false (h.2 l hl) (h'.2 l hl)) σ
    · exact f.fl_swap h.1 h'.1 (iff_of_true (h.2 l hl) (h'.2 l hl)) σ
  exact_mod_cast this

include s in
/-- moments given the position of one label -/
theorem pt_pow_le {I : Finset (Fin n)} (hI : IsSide n m I) {x z : Fin n} (hx : x ∈ I) (Z : Finset (Fin n)) (hz : z ∈ Z)
    (hZ : (∀ z' ∈ Z, Never n m d K L r I z') ∨ ∀ z' ∈ Z, Always n m d K L r I z') :
    Z.card * pt m (fun σ => (f.cut σ : ℝ) ^ 4) x z ≤ avg n m fun σ => (f.cut σ : ℝ) ^ 4 := by
  have ZI : Z ⊆ I := fun z' h => hZ.elim (fun H => (H z' h).1) fun H => (H z' h).1
  rw [← pt_sum hI hx, ← nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum fun z' hz' => le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg ZI fun z' _ _ => pt_nonneg (fun σ _ => by positivity) x z')
  refine pt_swap ((side_iff hI (ZI hz)).mp (ZI hz')) fun σ _ => ?_
  rw [f.cut_swap (hZ.imp (fun H => ⟨H z hz, H z' hz'⟩) fun H => ⟨H z hz, H z' hz'⟩) σ]

end Test

/-- the uniform designation given that the label `x` is a hole (inside) or a repeat (outside) -/
noncomputable def gx (n m t u : ℕ) (x : Fin n) (H R : Finset (Fin n)) : ℝ :=
  if x.val < m then (m : ℝ) / (t - 1 : ℕ) * on x H else ((n - m : ℕ) : ℝ) / (u + t - 1 : ℕ) * on x R

theorem gx_nonneg (x : Fin n) (H R : Finset (Fin n)) : 0 ≤ gx n m t u x H R := by
  unfold gx on; split <;> split <;> positivity

theorem card_holes (h : t - 1 ≤ m) (hm : m ≤ n) (ht : 1 ≤ t) : (holes n m t).card = t - 1 := by
  have : holes n m t = univ.filter fun x : Fin n => m + 1 - t ≤ x.val ∧ x.val < m := by
    ext x; simp only [holes, mem_filter, mem_univ, true_and]; omega
  rw [this, card_seg' hm]; omega

theorem card_reps {D : ℕ} (h : D ≤ n) : (reps n D).card = D := by
  have : reps n D = univ.filter fun x : Fin n => n - D ≤ x.val ∧ x.val < n := by ext x; simp [reps]
  rw [this, card_seg' le_rfl]; omega

theorem dmean_in {x : Fin n} (hx : x.val < m) (Φ : Equiv.Perm (Fin n) → ℝ) :
    dmean n m t u (gx n m t u x) Φ = m / (t - 1 : ℕ) * ∑ z ∈ holes n m t, pt m Φ x z := by
  unfold dmean; rw [← pt_on, ← avg_mul]
  exact avg_congr fun σ _ => by rw [gx, ite_eq_left hx]; ring
theorem dmean_out {x : Fin n} (hx : ¬ x.val < m) (Φ : Equiv.Perm (Fin n) → ℝ) :
    dmean n m t u (gx n m t u x) Φ = (n - m : ℕ) / (u + t - 1 : ℕ) * ∑ z ∈ reps n (u + t - 1), pt m Φ x z := by
  unfold dmean; rw [← pt_on, ← avg_mul]
  exact avg_congr fun σ _ => by rw [gx, ite_eq_right hx]; ring

/-- the mean is the value at one position -/
theorem mean_const {M c : ℝ} {Z : Finset (Fin n)} {g : Fin n → ℝ} (h0 : 0 < Z.card) (h : ∀ z ∈ Z, M * g z = c) :
    M / Z.card * ∑ z ∈ Z, g z = c := by
  have : (Z.card : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [div_mul_eq_mul_div, mul_sum, sum_congr rfl h, sum_const, nsmul_eq_mul]; field_simp

theorem mean_le {M c : ℝ} {Z : Finset (Fin n)} {g : Fin n → ℝ} (h0 : 0 < Z.card) (h : ∀ z ∈ Z, M * g z ≤ c) :
    M / Z.card * ∑ z ∈ Z, g z ≤ c := by
  have : (0 : ℝ) < Z.card := by exact_mod_cast h0
  rw [div_mul_eq_mul_div, mul_sum, div_le_iff₀ this]
  exact (sum_le_sum h).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_comm])

end Last
