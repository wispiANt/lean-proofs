module
public import SignBounds.Shift
public import SignBounds.LinearSlope
public import SignBounds.TailConditions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace QuadraticSigns.Budget
open Finset
variable {n : ℕ}

def overlap (A : Finset (Cube n)) (i : Fin n) := A.filter (fun x => flip i x ∈ A)

theorem edge_identity (A : Finset (Cube n)) (i : Fin n) :
    (edges A i).card + (overlap A i).card = 2*A.card := by
  have h : overlap A i = A ∩ A.image (flip i) := by
    ext x
    simp only [overlap,mem_filter,mem_inter,mem_image]
    exact and_congr_right fun _ =>
      ⟨fun hm => ⟨_,hm,flip_twice _ _⟩, by rintro ⟨y,hy,rfl⟩; simpa [flip_twice]⟩
  have he : (A.image (flip i)).card = A.card :=
    card_image_iff.mpr (Function.Involutive.injective (flip_twice i)).injOn
  rw [h,edges,card_union_add_card_inter,he,two_mul]

theorem scaled_proj (f : Cube n → ℝ) (A : Finset (Cube n))
    (hz : ∀ x, x ∉ A → f x = 0) (i : Fin n)
    {p : ℝ} (hp : 1/8 ≤ p) (hu : p ≤ 2/15)
    (he : p = A.card / (Fintype.card (Cube n) : ℝ)) :
    mass (lowPart (diff i f)) ≤
    (3/4+14/5*(p-1/8)-4/3*((overlap A i).card / (Fintype.card (Cube n) : ℝ))) *
      mass (diff i f) := by
  let d := diff i f
  let g := lowPart d
  let U := edges A i
  let N := (Fintype.card (Cube n) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  let ρ := (U.card : ℝ)/N
  have eq : ρ = 2*p-(overlap A i).card/N := by
    have h : (U.card:ℝ)+(overlap A i).card = 2*(A.card:ℝ) := by
      unfold U; exact_mod_cast edge_identity A i
    rw [he]
    unfold ρ N
    field_simp
    linarith
  have hn : 0 ≤ (overlap A i).card/N := div_nonneg (by positivity) hN.le
  have hr : ρ ≤ 3/10 := by linarith
  have hl : 0 ≤ ρ := div_nonneg (by positivity) hN.le
  have hrate : linearRate ρ ≤ 3/4+14/5*(p-1/8)-4/3*((overlap A i).card/N) := by
    unfold linearRate
    split <;> linarith
  have hd : 0 ≤ mass d := sum_nonneg fun _ _ => sq_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_right hrate hd)
  obtain ⟨a,_,ha⟩ := low_linear f i
  have sqr (x) : g x ^ 2 = lin a x ^ 2 := by
    change lowPart (diff i f) x ^ 2 = _
    rw [ha,mul_pow]
    cases x i <;> norm_num [sign]
  have h1 : ∑ x ∈ U, g x ^ 2 ≤ linearRate ρ * mass g := by
    simp_rw [mass,sqr]
    exact linear_slope Certificate.power_bound U ρ (div_mul_cancel₀ _ hN.ne').ge hr a
  have h2 : ∑ x ∈ U, g x*d x = mass g := by
    rw [sum_subset (subset_univ U) (fun x _ hx => by
      simp [show d x = 0 from diff_supported f A hz i x hx])]
    exact low_self _
  have h3 : ∑ x ∈ U, d x ^ 2 = mass d :=
    sum_subset (subset_univ U) (fun x _ hx => by
      simp [show d x = 0 from diff_supported f A hz i x hx])
  have hc := sum_mul_sq_le_sq_mul_sq U g d
  rw [h2,h3] at hc
  rcases (sum_nonneg (s := univ) (fun x _ => sq_nonneg (g x))).eq_or_lt with h0|h0
  · change 0 = mass g at h0
    change mass g ≤ _
    rw [← h0]
    exact mul_nonneg (linear_parameters ρ hl hr).1.le hd
  · apply le_of_mul_le_mul_left _ (show 0 < mass g from h0)
    change mass g * mass g ≤ _
    rw [← sq]
    exact hc.trans ((mul_le_mul_of_nonneg_right h1 hd).trans_eq (by ring))
end QuadraticSigns.Budget
