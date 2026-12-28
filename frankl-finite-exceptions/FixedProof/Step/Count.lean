module

public import FixedProof.Step.Star

@[expose] public section

/-! Proportions of `d`-sets, and Chebyshev's inequality for the number of selected labels in a given set. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m d : ℕ}

/-- the proportion of the `d`-sets with the property `P` -/
noncomputable def pr (n d : ℕ) (P : Finset (Fin n) → Prop) : ℝ := by
  classical exact ((univ.filter fun X : Finset (Fin n) => X.card = d ∧ P X).card : ℝ) / n.choose d

theorem pr_nonneg (P : Finset (Fin n) → Prop) : 0 ≤ pr n d P := by unfold pr; positivity

theorem pr_mono {P Q : Finset (Fin n) → Prop} (h : ∀ X, X.card = d → P X → Q X) : pr n d P ≤ pr n d Q := by
  classical
  unfold pr
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun X => ?_)) (by positivity)
  simp only [mem_filter, mem_univ, true_and]; exact fun hP => ⟨hP.1, h X hP.1 hP.2⟩

theorem pr_congr {P Q : Finset (Fin n) → Prop} (h : ∀ X, X.card = d → (P X ↔ Q X)) : pr n d P = pr n d Q :=
  le_antisymm (pr_mono fun X h1 h2 => (h X h1).mp h2) (pr_mono fun X h1 h2 => (h X h1).mpr h2)

theorem pr_or (P Q : Finset (Fin n) → Prop) : pr n d (fun X => P X ∨ Q X) ≤ pr n d P + pr n d Q := by
  classical
  unfold pr; rw [← add_div]; gcongr
  rw [← Nat.cast_add]; norm_cast
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro X; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto

theorem pr_bUnion {ι : Type*} (s : Finset ι) (P : ι → Finset (Fin n) → Prop) :
    pr n d (fun X => ∃ i ∈ s, P i X) ≤ ∑ i ∈ s, pr n d (P i) := by
  classical
  unfold pr; rw [← sum_div]; gcongr
  rw [← Nat.cast_sum]; norm_cast
  refine (card_le_card ?_).trans card_biUnion_le
  intro X; simp only [mem_filter, mem_univ, true_and, mem_biUnion]
  rintro ⟨h1, i, hi, h2⟩; exact ⟨i, hi, h1, h2⟩

/-- disjoint events -/
theorem sum_pr {ι : Type*} (s : Finset ι) (P : ι → Finset (Fin n) → Prop) (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ X, P i X → ¬ P j X) :
    ∑ i ∈ s, pr n d (P i) = pr n d (fun X => ∃ i ∈ s, P i X) := by
  classical
  unfold pr; rw [← sum_div, ← Nat.cast_sum, ← card_biUnion]
  · congr 3; ext X; simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    exact ⟨fun ⟨i, hi, h1, h2⟩ => ⟨h1, i, hi, h2⟩, fun ⟨h1, i, hi, h2⟩ => ⟨i, hi, h1, h2⟩⟩
  · intro i hi j hj hij
    rw [Function.onFun, disjoint_left]
    intro X h1 h2
    exact h i hi j hj hij X (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2

/-- the proportion within a rank is a mean over the chains -/
theorem pr_rank (hm : m ≤ n) {a : ℕ} (h1 : a ≤ m) (h2 : a ≤ d) (h3 : d - a ≤ n - m) (P : Finset (Fin n) → Prop) [DecidablePred P] :
    pr n d (fun X => (X ∩ inside n m).card = a ∧ P X) = weight n d m a * avg n m fun σ => if P (chain m d σ a) then 1 else 0 := by
  classical
  have e0 : avg n m (fun σ => if P (chain m d σ a) then (1 : ℝ) else 0) = 𝔼 X ∈ slice n m d a, if P X then (1 : ℝ) else 0 :=
    avg_slice (start_mem_slice hm h1 h2 h3) fun X => if P X then (1 : ℝ) else 0
  rw [e0, expect_eq_sum_div_card, card_slice hm h2, sum_boole]
  unfold weight pr; rw [ite_eq_left h2]
  have h4 : ((m.choose a * (n - m).choose (d - a) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (Nat.choose_pos h1) (Nat.choose_pos (by omega))).ne'
  have key : ∀ s : Finset (Finset (Fin n)), s = (slice n m d a).filter P → (s.card : ℝ) / n.choose d =
      ((m.choose a * (n - m).choose (d - a) : ℕ) : ℝ) / n.choose d * (((slice n m d a).filter P).card / ((m.choose a * (n - m).choose (d - a) : ℕ) : ℝ)) := by
    rintro _ rfl; field_simp
  refine key _ ?_
  ext X; simp only [mem_filter, mem_univ, true_and, mem_slice]; tauto

/-- the whole rank -/
theorem pr_rank_all (hm : m ≤ n) {a : ℕ} (h1 : a ≤ m) (h2 : a ≤ d) (h3 : d - a ≤ n - m) :
    pr n d (fun X => (X ∩ inside n m).card = a) = weight n d m a := by
  classical
  have := pr_rank hm h1 h2 h3 (P := fun _ => True)
  simp only [and_true, ite_true, avg_const, mul_one] at this; exact this

/-- the members of `F` in a rank -/
theorem pr_rank_mem (hm : m ≤ n) {a : ℕ} (h1 : a ≤ m) (h2 : a ≤ d) (h3 : d - a ≤ n - m) (F : Finset (Finset (Fin n))) :
    pr n d (fun X => (X ∩ inside n m).card = a ∧ X ∈ F) = weight n d m a * acc m d F a := by
  classical
  rw [pr_rank hm h1 h2 h3, acc_avg]; rfl

theorem pr_rank_not_mem (hm : m ≤ n) {a : ℕ} (h1 : a ≤ m) (h2 : a ≤ d) (h3 : d - a ≤ n - m) (F : Finset (Finset (Fin n))) :
    pr n d (fun X => (X ∩ inside n m).card = a ∧ X ∉ F) = weight n d m a * (1 - acc m d F a) := by
  classical
  rw [pr_rank hm h1 h2 h3, acc_avg]
  nth_rw 2 [← avg_const (n := n) (m := m) 1]
  rw [← avg_sub]; congr 1
  exact avg_congr fun σ _ => by unfold ind; split_ifs <;> norm_num

/-- Markov's inequality for a square within a rank -/
theorem pr_rank_sq (hm : m ≤ n) {a : ℕ} (h1 : a ≤ m) (h2 : a ≤ d) (h3 : d - a ≤ n - m) (P : Finset (Fin n) → Prop)
    {f : Equiv.Perm (Fin n) → ℝ} {θ E : ℝ} (hθ : 0 < θ) (hP : ∀ σ ∈ sides n m, P (chain m d σ a) → θ ≤ |f σ|)
    (hE : avg n m (fun σ => f σ ^ 2) ≤ E) :
    pr n d (fun X => (X ∩ inside n m).card = a ∧ P X) ≤ weight n d m a * (E / θ ^ 2) := by
  classical
  rw [pr_rank hm h1 h2 h3]
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg _ _ _ _)
  rw [le_div_iff₀ (by positivity), mul_comm, ← avg_mul]
  refine le_trans (avg_mono fun σ hσ => ?_) hE
  split
  · next h => rw [mul_one, ← sq_abs (f σ)]; have := hP σ hσ h; gcongr
  · rw [mul_zero]; positivity

/-- **Chebyshev** for the number of selected labels in `Q`. -/
theorem count_dev (hm : 1 < m) (hn : 1 < n - m) {a : ℕ} (h1 : a ≤ m) (h2 : a ≤ d) (h3 : d - a ≤ n - m) {Q : Finset (Fin n)} {ρ : ℝ}
    (hQ : (Q ⊆ inside n m ∧ ρ = (a : ℝ) / m) ∨ (Q ⊆ (inside n m)ᶜ ∧ ρ = ((d - a : ℕ) : ℝ) / (n - m : ℕ))) {y : ℝ} (hy : 0 < y) :
    pr n d (fun X => (X ∩ inside n m).card = a ∧ y ≤ |((X ∩ Q).card : ℝ) - ρ * Q.card|) ≤ weight n d m a * (Q.card / y ^ 2) := by
  classical
  have hmn : m ≤ n := by omega
  let g : Fin n → ℝ := fun x => if x ∈ Q then 1 else 0
  have hg : ∀ X, lin g X = (X ∩ Q).card := fun X => by
    unfold lin; rw [sum_boole, filter_mem_eq_inter]
  have hst := start_mem_slice (n := n) (d := d) (a := a) hmn h1 h2 h3
  have N : normSq g = Q.card := by
    unfold normSq; simp only [g, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_boole]
    congr 2; ext x; simp
  refine pr_rank_sq hmn h1 h2 h3 _ hy (f := fun σ => lin (cen m g) (σ • start n m d a)) (fun σ hσ h => ?_)
    ((lin_sq_le hm hn _ (cen_centred (by omega) (by omega) g)).trans ((cen_normSq hmn g).trans_eq N))
  refine h.trans_eq (congrArg _ ?_)
  have hs := smul_slice hσ hst
  have g1 : ∀ I : Finset (Fin n), ∑ y ∈ I, g y = (I ∩ Q).card := fun I => hg I
  rw [chain_eq, lin_cen, (mem_slice.mp hs).2, card_sdiff_inside hs, hg, g1, g1]
  rcases hQ with ⟨hQ, rfl⟩ | ⟨hQ, rfl⟩
  · rw [inter_eq_right.mpr hQ, show (inside n m)ᶜ ∩ Q = ∅ from disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun x h4 h5 => mem_compl.mp h4 (hQ h5))]
    simp; ring
  · rw [inter_eq_right.mpr hQ, show inside n m ∩ Q = ∅ from disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun x h4 h5 => mem_compl.mp (hQ h5) h4)]
    simp; ring

end Last
