module
public import AsymmetricCovering.Cylinder
public import AsymmetricCovering.SuffixJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Independent random centers and optimal repair on a suffix. -/
@[expose] public section
namespace AsymmetricCovering
open Finset Cells
open scoped Classical
noncomputable section

def raises {m : ℕ} (R : ℕ) (x : Word m) :=
  ((univ \ x).powersetCard R).image (fun y => x ∪ y)

theorem raises_card {m : ℕ} (R : ℕ) (x : Word m) :
    (raises R x).card = (m - x.card).choose R := by
  unfold raises
  rw [card_image_of_injOn,card_powersetCard,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin]
  intro a ha b hb he
  have eq (c : Word m) (hc : c ∈ (univ \ x).powersetCard R) : (x ∪ c) \ x = c := by
    have hs := (mem_powersetCard.mp hc).1
    ext j
    have h : j ∈ c → j ∉ x := fun hj => (mem_sdiff.mp (hs hj)).2
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h' => h'.1.resolve_left h'.2, fun hj => ⟨Or.inr hj,h hj⟩⟩
  change x ∪ a = x ∪ b at he
  rw [← eq a ha,he,eq b hb]

theorem raises_good {m R : ℕ} {x c : Word m} (hc : c ∈ raises R x) :
    x ⊆ c ∧ (c \ x).card ≤ R := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
  refine ⟨subset_union_left,?_⟩
  rw [← (mem_powersetCard.mp hy).2]
  exact card_le_card fun j hj => (mem_union.mp (mem_sdiff.mp hj).1).resolve_left (mem_sdiff.mp hj).2

theorem random_repair (m k R : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (D (m+k) R : ℝ) ≤ (2:ℝ)^m * p * 2^k +
      (∑ x : Word m, (1-p)^((m - x.card).choose R)) * D k R := by
  let t : Word m → Bool → ℝ := fun _ b => if b then p else 1-p
  have ht (x) : ∑ b, t x b = 1 := by simp [t]
  have hn (w) : 0 ≤ mass t w := by
    apply prod_nonneg
    intro x _
    unfold t
    split <;> linarith
  let C := fun w : Word m → Bool => univ.filter (fun x => w x = true)
  let B := fun w : Word m → Bool => univ.filter (fun x => ∀ y ∈ raises R x, w y = false)
  have h (w) : (D (m+k) R : ℝ) ≤ ((C w).card : ℝ)*2^k + (B w).card * (D k R : ℝ) := by
    have ha : ∀ x ∉ B w, ∃ c ∈ C w, x ⊆ c ∧ (c \ x).card ≤ R := by
      intro x hx
      simp [B] at hx
      obtain ⟨y,hy,hw⟩ := hx
      exact ⟨y,by simp [C,hw],raises_good hy⟩
    exact_mod_cast repaired_le (k := k) (C w) (B w) ha
  have count (E : (Word m → Bool) → Word m → Prop) [∀ w, DecidablePred (E w)] :
      ∑ w, mass t w * ((univ.filter (E w)).card : ℝ) =
        ∑ x, prob t (fun w => E w x) := by
    have hh (w) : ((univ.filter (E w)).card : ℝ) = ∑ x, if E w x then (1:ℝ) else 0 := by simp
    simp_rw [hh]
    simp only [mul_sum,mul_ite,mul_one,mul_zero]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun w _ => by congr 1
  have hc : ∑ w, mass t w * ((C w).card : ℝ) = (2:ℝ)^m * p := by
    unfold C
    rw [count (fun w x => w x = true)]
    have he (x : Word m) : prob t (fun w => w x = true) = p := by
      simpa using cylinder t ht {x} (fun _ b => b = true) p (by intro b _; simp [t])
    simp [he,Word]
  have hb : ∑ w, mass t w * ((B w).card : ℝ) =
      ∑ x : Word m, (1-p)^((m - x.card).choose R) := by
    unfold B
    rw [count (fun w x => ∀ y ∈ raises R x, w y = false)]
    refine sum_congr rfl fun x _ => ?_
    rw [← raises_card]
    exact cylinder t ht (raises R x) (fun _ b => b = false) (1-p) (by intro b _; simp [t])
  have hl := sum_le_sum (s := univ) fun w _ => mul_le_mul_of_nonneg_left (h w) (hn w)
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul,total,ht,prod_const_one,
    one_mul,hc,hb] at hl
  exact hl

end
end AsymmetricCovering
