module
public import Critical.Spare
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany
namespace Critical
variable {k a b : ℕ} {f g : PointSet k → ℝ}

def level (k a : ℕ) : Family k := powersetCard a univ
@[simp] theorem mem_level {A : PointSet k} : A ∈ level k a ↔ A.card = a := by
  simp [level]
@[simp] theorem card_level (k a : ℕ) : (level k a).card = k.choose a := by
  simp [level]

def meanAt (f : PointSet k → ℝ) (a : ℕ) := (∑ A ∈ level k a, f A)/(k.choose a : ℝ)

theorem mean_nonneg (h : ∀ A, 0 ≤ f A) (a : ℕ) : 0 ≤ meanAt f a :=
  div_nonneg (sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

theorem mean_zero (f : PointSet k → ℝ) (h : k < a) : meanAt f a = 0 := by
  simp [meanAt,Nat.choose_eq_zero_of_lt h]

theorem mean_le_one (h : ∀ A, f A ≤ 1) (a : ℕ) : meanAt f a ≤ 1 := by
  rcases le_or_gt a k with e|e
  · apply (div_le_iff₀ (by exact_mod_cast Nat.choose_pos e : (0 : ℝ) < k.choose a)).mpr
    have l := sum_le_sum (s := level k a) fun A _ => h A
    simpa using l
  rw [mean_zero f e]; exact zero_le_one

theorem level_incidence (hab : a ≤ b) (h : ∀ A ∈ level k a, ∀ B ∈ level k b, A ⊆ B → f B ≤ g A) :
    (b.choose a : ℝ)*(∑ B ∈ level k b, f B) ≤
      ((k-a).choose (b-a) : ℝ)*(∑ A ∈ level k a, g A) := by
  have e (B : PointSet k) (hb : B ∈ level k b) :
      (b.choose a : ℝ)*f B = ∑ A ∈ level k a, if A ⊆ B then f B else 0 := by
    rw [← sum_filter,show (level k a).filter (· ⊆ B) = B.powersetCard a by
      ext; simp [and_comm],sum_const,nsmul_eq_mul,card_powersetCard,mem_level.mp hb]
  have d (A : PointSet k) (ha : A ∈ level k a) :
      ((k-a).choose (b-a) : ℝ)*g A = ∑ B ∈ level k b, if A ⊆ B then g A else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,level,card_filter_powersetCard_subset A univ b
      (subset_univ A) ((mem_level.mp ha).le.trans hab),card_univ,Fintype.card_fin,mem_level.mp ha]
  rw [mul_sum,mul_sum,sum_congr rfl e,sum_congr rfl d,sum_comm]
  apply sum_le_sum
  intro A ha
  apply sum_le_sum
  intro B hb
  split
  · exact h _ ha _ hb ‹_›
  exact le_rfl

theorem mean_compare (hab : a ≤ b) (hb : b ≤ k)
    (h : ∀ A ∈ level k a, ∀ B ∈ level k b, A ⊆ B → f B ≤ g A) :
    meanAt f b ≤ meanAt g a := by
  have e : (b.choose a : ℝ)*(k.choose b : ℝ) = ((k-a).choose (b-a) : ℝ)*(k.choose a : ℝ) := by
    have u := level_incidence (f := fun _ : PointSet k => (1:ℝ)) (g := fun _ => 1) hab
      (fun _ _ _ _ _ => le_rfl)
    have v := level_incidence (f := fun _ : PointSet k => (-1:ℝ)) (g := fun _ => -1) hab
      (fun _ _ _ _ _ => le_rfl)
    simp at u v
    linarith
  unfold meanAt
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos hb)
    (by exact_mod_cast Nat.choose_pos (hab.trans hb))]
  apply le_of_mul_le_mul_left _ (by exact_mod_cast Nat.choose_pos hab : (0 : ℝ) < b.choose a)
  linarith only [mul_le_mul_of_nonneg_right (level_incidence hab h) (Nat.cast_nonneg (α := ℝ) (k.choose a)),
    congrArg (fun y => y*(∑ A ∈ level k a, g A)) e]

def pm (k : ℕ) (q : ℝ) (a : ℕ) := (k.choose a : ℝ)*q^a*(1-q)^(k-a)

theorem avg_levels (p : ℝ) (f : PointSet k → ℝ) :
    avg p f = ∑ a ∈ range (k+1), pm k (1-p) a * meanAt f a := by
  have e : ∀ A ∈ (univ : Family k), A.card ∈ range (k+1) :=
    fun A _ => mem_range.mpr (Nat.lt_succ_of_le (card_finset_fin_le A))
  unfold avg
  rw [← sum_fiberwise_of_maps_to e]
  refine sum_congr rfl fun a ha => ?_
  rw [show (univ.filter fun A : PointSet k => A.card = a) = level k a by ext; simp]
  have h : 0 < (k.choose a : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp ha))
  unfold meanAt pm
  rw [← mul_div_assoc, mul_assoc, mul_assoc, mul_div_cancel_left₀ _ h.ne', ← mul_assoc,mul_sum]
  refine sum_congr rfl fun A hA => ?_
  rw [atomMass,mem_level.mp hA]
end Critical
