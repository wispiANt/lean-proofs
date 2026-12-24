module

public import OddHulls.C.TriArea
public import OddHulls.C.Table
public import OddHulls.C.Transfer

/-! The star with moved nodes for the Euclidean norm, with one formula for the tents. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real
open Chains (ang rad)
open Check (cos_ang_pos)
open EvenHulls (det dot)

/-- A group of any mass `a` next to a vector of length `η`: one tent of width `l`, at most `η c` high. -/
theorem pays_closed {k : ℕ} (hk : 5 ≤ k) (ho : Odd k) {κ ν η y a : ℝ} (hν : 0 ≤ ν) (hη : 0 ≤ η) (hy : 0 ≤ y) (ha : 0 ≤ a)
    {l : ℕ} (hl : 1 ≤ l) (p : ℤ) :
    Pays k κ (fun z => ν * len z) (η • ray k κ p) y a (ν * η + η * co k * (y * l / k) +
      (η * co k) ^ 2 / 2 * (1 / (l * sin (ang k)) + 2 * (k * tan (ang k / 2)) * (l / k) ^ 2)) := by
  have hc := co_pos hk; have hs := si_pos hk
  have hst : 0 < sin (ang k) := by rw [sin_ang]; positivity
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have ht : 0 ≤ tan (ang k / 2) := by rw [tan_eq_sin_div_cos]; exact div_nonneg hs.le hc.le
  set x := min (η * co k) (a * l * sin (ang k)) with hx
  have x0 : 0 ≤ x := le_min (by positivity) (by positivity)
  have x1 : x ≤ η * co k := min_le_left _ _
  refine ⟨l, x, hl, x0, min_le_right _ _, fun i => ?_⟩
  have lr : ∀ j : ℤ, len (ray k κ j) = 1 := fun j => by rw [ray, len_unit]
  have h1 : corr (fun z => ν * len z) a (ray k κ i) (η • ray k κ p) ≤ a * (η * co k) + ν * η := by
    have d : |det (a • ray k κ i) (η • ray k κ p)| ≤ a * (η * co k) := by
      rw [det_smul, abs_mul, abs_det_ray, abs_of_nonneg (mul_nonneg ha hη), mul_assoc]
      have := abs_sin_le_co hk ho (i - p)
      push_cast at this
      gcongr
    have e1 : len (a • ray k κ i + η • ray k κ p) ≤ a + η := by
      refine (len_add _ _).trans (le_of_eq ?_)
      rw [len_smul, len_smul, lr, lr, abs_of_nonneg ha, abs_of_nonneg hη, mul_one, mul_one]
    have e2 : len (a • ray k κ i - η • ray k κ p) ≤ a + η := by
      rw [sub_eq_add_neg]
      refine (len_add _ _).trans (le_of_eq ?_)
      rw [len_neg, len_smul, len_smul, lr, lr, abs_of_nonneg ha, abs_of_nonneg hη, mul_one, mul_one]
    have := max_le (mul_le_mul_of_nonneg_left e1 hν) (mul_le_mul_of_nonneg_left e2 hν)
    unfold corr; dsimp only
    rw [lr]
    linarith
  set β := 1 / (l * sin (ang k)) with hβ
  have hβ0 : 0 ≤ β := by positivity
  set g := 2 * (k * tan (ang k / 2)) * ((l : ℝ) / k) ^ 2 with hg
  have hg0 : 0 ≤ g := by positivity
  have h2 : (1 / (l : ℝ) - (1 - cos (ang k))) / sin (ang k) ≤ β := by
    rw [hβ, ← div_div]
    exact div_le_div_of_nonneg_right (by linarith [cos_le_one (ang k)]) hst.le
  have h3 : cost k y x l ≤ x * (y * l / k) + x ^ 2 / 2 * (β + g) := by
    have : cost k y x l = x * (y * l / k) + x ^ 2 / 2 * ((1 / (l : ℝ) - (1 - cos (ang k))) / sin (ang k) + g) := by
      unfold cost; rw [hg]; ring
    rw [this]; gcongr
  have h4 : a * (η * co k) - x * a ≤ (η * co k - x) * x * β := by
    rcases min_choice (η * co k) (a * l * sin (ang k)) with h | h
    · have : x = η * co k := h
      rw [this]; linarith
    · have : x = a * l * sin (ang k) := h
      have e : x * β = a := by rw [this, hβ]; field_simp
      rw [mul_assoc, e]; linarith
  have h5 : x * (y * l / k) ≤ η * co k * (y * l / k) := by gcongr
  have h6 : (η * co k - x) * x * β + x ^ 2 / 2 * (β + g) ≤ (η * co k) ^ 2 / 2 * (β + g) := by
    nlinarith [mul_nonneg hβ0 (sq_nonneg (η * co k - x)), mul_nonneg hg0 (mul_nonneg (sub_nonneg.2 x1) (add_nonneg x0 (x0.trans x1)))]
  linarith

/-- `ν = 2r + s`, `η = (1-s)/(2c) + c/2`, `W = cm - s(1-s)/c`. -/
def nu (k : ℕ) : ℝ := 2 * rad k + si k
def eta (k : ℕ) : ℝ := leafMass k + co k / 2
def total' (k m : ℕ) : ℝ := co k * m - si k * (1 - si k) / co k

/-- The star bound with moved nodes and tents of width `l`. -/
def movedStar (k m l : ℕ) : ℝ :=
  let b := nu k / (k * si k); let q := total' k m - eta k
  discConst k (si k / 2) + alpha k * eta k ^ 2 + base k (nu k) b q + 2 * (nu k * eta k + eta k * co k * (lift k b q * l / k) +
    (eta k * co k) ^ 2 / 2 * (1 / (l * sin (ang k)) + 2 * (k * tan (ang k / 2)) * (l / k) ^ 2))
def movedTriangle (k m : ℕ) : ℝ :=
  discConst k (si k / 2) + (total' k m ^ 2 / (2 * √3) + √3 * nu k * total' k m)

theorem moved (hn : Target.nodes_seven) (htr : Target.tree) (hw : Target.walk) (hd : Target.disc)
    (hm : Target.missing) (hb : Target.bipartite) {k m : ℕ} {P : Fin (m + 1) → Point}
    {σ : Fin (m + 1) → ℤ} (hk : 7 ≤ k) (ho : Odd k) (h2 : 2 ≤ m) (hA : Animal k P σ) (h1 : ¬ OneSided k P σ)
    {l : ℕ} (hl : 1 ≤ l) (hq : eta k ≤ total' k m) (hW : 3 * nu k ≤ total' k m) :
    hull2 k P σ ≤ movedStar k m l ∨ hull2 k P σ ≤ movedTriangle k m := by
  have hk5 : 5 ≤ k := by omega
  have hc := co_pos hk5; have hs := si_pos hk5
  have hr : 0 < rad k := by have := cos_ang_pos hk5; unfold rad; positivity
  have hν : 0 ≤ nu k := by unfold nu; positivity
  have hη : 0 ≤ eta k := by
    have : si k ≤ 1 := sin_le_one _
    have : 0 ≤ leafMass k := div_nonneg (by linarith) (by linarith)
    unfold eta; positivity
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  haveI : NeZero k := ⟨by omega⟩
  have eN : (fun z => 2 * (rad k + si k / 2) * len z) = fun z => nu k * len z := by
    funext z; unfold nu; ring
  have h := star_seven hn htr hw hd transfer hm hb hk ho h2 hA h1
  dsimp only at h
  rw [eN] at h
  rcases h with ⟨p, S⟩ | T
  · left
    obtain ⟨W, z, i, j, a, b, S⟩ := data_of_star S
    have ht : 0 ≤ tan (ang k / 2) := by rw [tan_eq_sin_div_cos]; exact div_nonneg hs.le hc.le
    have hy : 0 ≤ lift k (nu k / (k * si k)) (total' k m - eta k) := by
      unfold lift; have := sub_nonneg.2 hq; positivity
    have := S.bound hk5 (hub_len hk5 _ hν) (pays_closed hk5 ho hν hη hy S.a0 hl p) (pays_closed hk5 ho hν hη hy S.b0 hl p)
    unfold movedStar; dsimp only
    change hull2 k P σ - discConst k (si k / 2) ≤ alpha k * eta k ^ 2 + base k (nu k) (nu k / (k * si k)) (total' k m - eta k) + _ + _ at this
    linarith
  · right
    have := triangle_bound hν hW T
    unfold movedTriangle; linarith

end OddHulls.C
