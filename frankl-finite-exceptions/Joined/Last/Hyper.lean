module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace Last.Hyp

theorem root3 {x : ℝ} (hx : 0 ≤ x) : ∃ y, 0 ≤ y ∧ y ^ 3 = x :=
  ⟨x ^ ((3:ℕ):ℝ)⁻¹, Real.rpow_nonneg hx _, Real.rpow_inv_natCast_pow hx (by norm_num)⟩

theorem root4 {x : ℝ} (hx : 0 ≤ x) : ∃ y, 0 ≤ y ∧ y ^ 4 = x :=
  ⟨x ^ ((4:ℕ):ℝ)⁻¹, Real.rpow_nonneg hx _, Real.rpow_inv_natCast_pow hx (by norm_num)⟩

theorem cert {u z : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) : 0 ≤ 2511 * u ^ 10 + 5022 * u ^ 9 * z + 7533 * u ^ 8 * z ^ 2 -
    46656 * u ^ 7 * z ^ 3 + 9747 * u ^ 6 * z ^ 4 + 66150 * u ^ 5 * z ^ 5 - 8397 * u ^ 4 * z ^ 6 - 82944 * u ^ 3 * z ^ 7 +
    39117 * u ^ 2 * z ^ 8 + 26078 * u * z ^ 9 + 13039 * z ^ 10 := by
  have h : 0 ≤ 13039 * (z ^ 5 + (1587/13039) * u * z ^ 4 + (2556/13039) * u ^ 2 * z ^ 3 + (-8020/13039) * u ^ 3 * z ^ 2 + (243/13039) * u ^ 4 * z + (343/13039) * u ^ 5) ^ 2 +
      367645602/13039 * (u * z ^ 4 + (-40810104/61274267) * u ^ 2 * z ^ 3 + (-83017637/367645602) * u ^ 3 * z ^ 2 + (27899705/183822801) * u ^ 4 * z + (-311837/122548534) * u ^ 5) ^ 2 +
      346483598349/61274267 * (u ^ 2 * z ^ 3 + (73869248141/115494532783) * u ^ 3 * z ^ 2 + (-195859365097/346483598349) * u ^ 4 * z + (-70773166300/346483598349) * u ^ 5) ^ 2 +
      9986489987537557/692967196698 * (u ^ 3 * z ^ 2 + (-7994618383783130/9986489987537557) * u ^ 4 * z + (861713368173363/9986489987537557) * u ^ 5) ^ 2 +
      117632425106840047039/29959469962612671 * (u ^ 4 * z + (-49490810400370723130/117632425106840047039) * u ^ 5) ^ 2 +
      172162475780778580704376/117632425106840047039 * (u ^ 5) ^ 2 +
      22904 * (z ^ 4 + (351/2863) * u * z ^ 3 + (-18019/22904) * u ^ 2 * z ^ 2 + (-1817/11452) * u ^ 3 * z + (2529/11452) * u ^ 4) ^ 2 * (u * z) +
      16392802/2863 * (u * z ^ 3 + (-1680279/16392802) * u ^ 2 * z ^ 2 + (2938937/16392802) * u ^ 3 * z + (-3146586/8196401) * u ^ 4) ^ 2 * (u * z) +
      1230244543709/65571208 * (u ^ 2 * z ^ 2 + (-119386496894/1230244543709) * u ^ 3 * z + (-493953540046/1230244543709) * u ^ 4) ^ 2 * (u * z) +
      15881710448836153/2460489087418 * (u ^ 3 * z + (-9569919786616320/15881710448836153) * u ^ 4) ^ 2 * (u * z) +
      26854285047899851026/15881710448836153 * (u ^ 4) ^ 2 * (u * z) := by positivity
  linarith only [h]

theorem poly12 {u z : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) :
    15625 * (81 * u ^ 6 + 126 * u ^ 3 * z ^ 3 + 193 * z ^ 6) ^ 2 ≤ 160000 * (9 * u ^ 4 + 16 * z ^ 4) ^ 3 := by
  have h := mul_nonneg (sq_nonneg (u - z)) (cert hu hz)
  linarith only [h]

theorem bit36 {u z x y : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) :
    (9 / 25 * (u ^ 3 * y) + 9 / 25 * (z ^ 3 * x) + 7 / 25 * (z ^ 3 * y)) ^ 4 ≤
      (9 / 25 * u ^ 4 + 16 / 25 * z ^ 4) ^ 3 * (9 / 25 * x ^ 2 + 16 / 25 * y ^ 2) ^ 2 := by
  have h1 : (9 / 25 * (u ^ 3 * y) + 9 / 25 * (z ^ 3 * x) + 7 / 25 * (z ^ 3 * y)) ^ 2 ≤
      (81 * u ^ 6 + 126 * u ^ 3 * z ^ 3 + 193 * z ^ 6) / 400 * (9 / 25 * x ^ 2 + 16 / 25 * y ^ 2) := by
    have h : 0 ≤ ((9 * u ^ 3 + 7 * z ^ 3) * x - 16 * z ^ 3 * y) ^ 2 := sq_nonneg _
    linarith only [h]
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h3 := poly12 hu hz
  calc _ = ((9 / 25 * (u ^ 3 * y) + 9 / 25 * (z ^ 3 * x) + 7 / 25 * (z ^ 3 * y)) ^ 2) ^ 2 := by ring
    _ ≤ _ := h2
    _ = (15625 * (81 * u ^ 6 + 126 * u ^ 3 * z ^ 3 + 193 * z ^ 6) ^ 2) *
        ((9 / 25 * x ^ 2 + 16 / 25 * y ^ 2) ^ 2 / 2500000000) := by ring
    _ ≤ (160000 * (9 * u ^ 4 + 16 * z ^ 4) ^ 3) * ((9 / 25 * x ^ 2 + 16 / 25 * y ^ 2) ^ 2 / 2500000000) := by gcongr
    _ = _ := by ring

/-! ## Uniform colourings with 25 colours -/

/-- the first class: colours `0..8` -/
def one (c : Fin 25) : Bool := decide (c.val < 9)
/-- the second class: colours `9..17` -/
def two (c : Fin 25) : Bool := decide (9 ≤ c.val ∧ c.val < 18)

theorem avg_colour (G : Bool → Bool → ℝ) :
    𝔼 c : Fin 25, G (one c) (two c) = 9 / 25 * G true false + 9 / 25 * G false true + 7 / 25 * G false false := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, one, two, Fin.val_zero, Fin.val_succ]
  norm_num
  ring

theorem avg_cons {n : ℕ} (H : (Fin (n + 1) → Fin 25) → ℝ) : 𝔼 χ, H χ = 𝔼 c, 𝔼 χ, H (Fin.cons c χ) := by
  rw [← Fintype.expect_equiv (Fin.consEquiv fun _ => Fin 25) (fun p => H (Fin.cons p.1 p.2)) H (fun _ => rfl),
    ← univ_product_univ, expect_product]

theorem comp_cons {n : ℕ} (f : Fin 25 → Bool) (c : Fin 25) (χ : Fin n → Fin 25) :
    f ∘ (Fin.cons c χ : Fin (n + 1) → Fin 25) = Fin.cons (f c) (f ∘ χ) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem norm (n : ℕ) : ∀ (φ g : (Fin n → Bool) → ℝ), (∀ a, 0 ≤ φ a) → (∀ a, 0 ≤ g a) →
    (𝔼 χ : Fin n → Fin 25, φ (one ∘ χ) ^ 3 * g (two ∘ χ)) ^ 4 ≤
      (𝔼 χ : Fin n → Fin 25, φ (one ∘ χ) ^ 4) ^ 3 * (𝔼 χ : Fin n → Fin 25, g (two ∘ χ) ^ 2) ^ 2 := by
  induction n with
  | zero =>
    intro φ g _ _
    simp only [univ_unique, expect_singleton]
    exact le_of_eq (by ring)
  | succ n ih =>
    intro φ g hφ hg
    simp only [avg_cons, comp_cons]
    rw [avg_colour fun a b => 𝔼 χ : Fin n → Fin 25, φ (Fin.cons a (one ∘ χ)) ^ 3 * g (Fin.cons b (two ∘ χ)),
      avg_colour fun a _ => 𝔼 χ : Fin n → Fin 25, φ (Fin.cons a (one ∘ χ)) ^ 4,
      avg_colour fun _ b => 𝔼 χ : Fin n → Fin 25, g (Fin.cons b (two ∘ χ)) ^ 2]
    have h1 := ih (fun a => φ (Fin.cons true a)) (fun a => g (Fin.cons false a)) (fun _ => hφ _) fun _ => hg _
    have h2 := ih (fun a => φ (Fin.cons false a)) (fun a => g (Fin.cons true a)) (fun _ => hφ _) fun _ => hg _
    have h3 := ih (fun a => φ (Fin.cons false a)) (fun a => g (Fin.cons false a)) (fun _ => hφ _) fun _ => hg _
    beta_reduce at h1 h2 h3
    have nn : ∀ b, 0 ≤ 𝔼 χ : Fin n → Fin 25, φ (Fin.cons b (one ∘ χ)) ^ 4 := fun b => expect_nonneg fun _ _ => by positivity
    have nn' : ∀ b, 0 ≤ 𝔼 χ : Fin n → Fin 25, g (Fin.cons b (two ∘ χ)) ^ 2 := fun b => expect_nonneg fun _ _ => by positivity
    have nT : ∀ a b, 0 ≤ 𝔼 χ : Fin n → Fin 25, φ (Fin.cons a (one ∘ χ)) ^ 3 * g (Fin.cons b (two ∘ χ)) := fun a b =>
      expect_nonneg fun _ _ => mul_nonneg (pow_nonneg (hφ _) 3) (hg _)
    obtain ⟨u, u0, hu⟩ := root4 (nn true)
    obtain ⟨z, z0, hz⟩ := root4 (nn false)
    obtain ⟨x, x0, hx⟩ : ∃ x, 0 ≤ x ∧ x ^ 2 = _ := ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (nn' true)⟩
    obtain ⟨y, y0, hy⟩ : ∃ y, 0 ≤ y ∧ y ^ 2 = _ := ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (nn' false)⟩
    rw [← hu, ← hy] at h1; rw [← hz, ← hx] at h2; rw [← hz, ← hy] at h3
    rw [← hu, ← hz, ← hx, ← hy]
    have root : ∀ {T u y : ℝ}, 0 ≤ u → 0 ≤ y → T ^ 4 ≤ (u ^ 4) ^ 3 * (y ^ 2) ^ 2 → T ≤ u ^ 3 * y := fun {T u y} hu hy h => by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (h.trans (le_of_eq (by ring)))
    have h1 := root u0 y0 h1
    have h2 := root z0 x0 h2
    have h3 := root z0 y0 h3
    have n1 := nT true false
    have n2 := nT false true
    have n3 := nT false false
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 4) ((bit36 (x := x) (y := y) u0 z0).trans (le_of_eq (by ring)))
    gcongr

/-- `E f(X) g(Y) ≤ (E f)^(3/4) (E g)^(1/2)` for `0 ≤ f, g ≤ 1` -/
theorem hyper (n : ℕ) (f g : (Fin n → Bool) → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) (hg : ∀ a, 0 ≤ g a ∧ g a ≤ 1) :
    (𝔼 χ : Fin n → Fin 25, f (one ∘ χ) * g (two ∘ χ)) ^ 4 ≤
      (𝔼 χ : Fin n → Fin 25, f (one ∘ χ)) ^ 3 * (𝔼 χ : Fin n → Fin 25, g (two ∘ χ)) ^ 2 := by
  choose φ hφ hφ3 using fun a => root3 (hf a).1
  have hφ1 : ∀ a, φ a ≤ 1 := fun a => by
    by_contra h; push Not at h
    have : 1 < φ a ^ 3 := one_lt_pow₀ h (by norm_num)
    rw [hφ3] at this; linarith [(hf a).2]
  have h := norm n φ g hφ fun a => (hg a).1
  simp only [hφ3] at h
  refine h.trans ?_
  have h1 : (𝔼 χ : Fin n → Fin 25, φ (one ∘ χ) ^ 4) ≤ 𝔼 χ : Fin n → Fin 25, f (one ∘ χ) := expect_le_expect fun χ _ => by
    rw [← hφ3, pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (hφ _) _) (hφ1 _)
  have h2 : (𝔼 χ : Fin n → Fin 25, g (two ∘ χ) ^ 2) ≤ 𝔼 χ : Fin n → Fin 25, g (two ∘ χ) := expect_le_expect fun χ _ => by
    rw [sq]; exact mul_le_of_le_one_right (hg _).1 (hg _).2
  have h3 : 0 ≤ 𝔼 χ : Fin n → Fin 25, φ (one ∘ χ) ^ 4 := expect_nonneg fun χ _ => pow_nonneg (hφ _) _
  have h4 : 0 ≤ 𝔼 χ : Fin n → Fin 25, g (two ∘ χ) ^ 2 := expect_nonneg fun χ _ => by positivity
  exact mul_le_mul (pow_le_pow_left₀ h3 h1 _) (pow_le_pow_left₀ h4 h2 _) (pow_nonneg h4 _) (pow_nonneg (h3.trans h1) _)

end Last.Hyp
