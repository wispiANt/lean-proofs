module

public import Joined.InteriorRelative
public import Joined.InteriorTensor

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowSlices

/-- A finite part with an exchange relation and a class of admissible scores. -/
structure InteriorBlock (X : Type*) where
  rows : Finset X
  near : X → X → Prop
  score : (X → ℝ) → Prop

namespace InteriorBlock

noncomputable def mass {X : Type*} (B : InteriorBlock X) (D : X → Prop) : ℝ :=
  by classical exact 𝔼 x ∈ B.rows, if D x then 1 else 0

def inside {X : Type*} (B : InteriorBlock X) (D : X → Prop) (x : X) : Prop :=
  ∀ y ∈ B.rows, B.near x y → D y

noncomputable def energy {X : Type*} (B : InteriorBlock X) (D : X → Prop)
    (g : X → ℝ) : ℝ :=
  by classical exact 𝔼 x ∈ B.rows, if B.inside D x then g x ^ 2 else 0

def HasEstimate {X : Type*} (B : InteriorBlock X) (C c : ℝ) : Prop :=
  ∀ (D : X → Prop) (g : X → ℝ), B.score g →
    B.energy D g ≤ C * (B.mass D)^c * 𝔼 x ∈ B.rows, g x ^ 2

def prod {X Y : Type*} (B : InteriorBlock X) (E : InteriorBlock Y) :
    InteriorBlock (X × Y) where
  rows := B.rows ×ˢ E.rows
  near z z' := B.near z.1 z'.1 ∧ E.near z.2 z'.2
  score g :=
    (∀ y ∈ E.rows, B.score (fun x => g (x,y))) ∧
    (∀ x ∈ B.rows, E.score (fun y => g (x,y)))

private theorem expect_prod' {X Y : Type*} (S : Finset X) (T : Finset Y) (f : X × Y → ℝ) :
    (𝔼 z ∈ S ×ˢ T, f z) = 𝔼 y ∈ T, 𝔼 x ∈ S, f (x,y) := by
  simp only [expect_eq_sum_div_card, card_product, Nat.cast_mul, sum_product, sum_div, div_div]
  rw [sum_comm]

/-- A tensor estimate extends across a new block with the constants and
exponents from the section-density split. -/
theorem hasEstimate_prod {X Y : Type*} {B : InteriorBlock X} {E : InteriorBlock Y}
    {C₁ C₂ c₁ c₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hB : B.HasEstimate C₁ c₁) (hE : E.HasEstimate C₂ c₂) :
    (B.prod E).HasEstimate (C₁+C₂) (min c₁ c₂ / 2) := by
  classical
  intro D g hg
  let d (y : Y) := B.mass (fun x => D (x,y))
  let G (x : X) (y : Y) := if (B.prod E).inside D (x,y) then g (x,y)^2 else 0
  have hd (y : Y) : 0 ≤ d y := expect_nonneg fun _ _ => by split_ifs <;> norm_num
  have hδ : (B.prod E).mass D = 𝔼 y ∈ E.rows, d y := expect_prod' _ _ _
  have hgh (x : X) (y : Y) : G x y ≤ g (x,y)^2 := by
    unfold G
    split_ifs
    · exact le_rfl
    · positivity
  have hhead (y : Y) (hy : y ∈ E.rows) (y' : Y) (hy' : y' ∈ E.rows)
      (hyy' : E.near y y') :
      (𝔼 x ∈ B.rows, G x y) ≤ C₁ * (d y')^c₁ * 𝔼 x ∈ B.rows, g (x,y)^2 := by
    refine (expect_le_expect (g := fun x => if B.inside (fun a => D (a,y')) x then
      g (x,y)^2 else 0) fun x hx => ?_).trans (hB (fun a => D (a,y')) _ (hg.1 y hy))
    by_cases hxy : (B.prod E).inside D (x,y)
    · have hx' : B.inside (fun a => D (a,y')) x :=
        fun a ha hxa => hxy (a,y') (mem_product.mpr ⟨ha,hy'⟩) ⟨hxa,hyy'⟩
      simp [G,hxy,hx']
    · simp only [G,ite_eq_right hxy]
      split_ifs <;> positivity
  let δ := 𝔼 y ∈ E.rows, d y
  have htail (x : X) (hx : x ∈ B.rows) :
      (𝔼 y ∈ E.rows, if E.inside (fun y' => Real.sqrt δ < d y') y then g (x,y)^2 else 0) ≤
        C₂ * (interiorDensityAbove E.rows d (Real.sqrt δ))^c₂ * 𝔼 y ∈ E.rows, g (x,y)^2 :=
    hE (fun y => Real.sqrt δ < d y) _ (hg.2 x hx)
  have h := interior_tensor_section_step B.rows E.rows d (fun y _ => hd y)
    E.near G (fun x y => g (x,y)^2) (fun _ _ _ _ => sq_nonneg _)
    (fun x _ y _ => hgh x y) hC₁ hC₂ hc₁ hc₂ hhead (by
      dsimp only
      intro x hx
      refine le_trans (le_of_eq (expect_congr rfl fun y hy => ?_)) (htail x hx)
      by_cases h : E.inside (fun a => Real.sqrt δ < d a) y
      · have h' : ∀ a ∈ E.rows, E.near y a → Real.sqrt δ < d a := h
        rw [ite_eq_left h',ite_eq_left h]
      · have h' : ¬ ∀ a ∈ E.rows, E.near y a → Real.sqrt δ < d a := h
        rw [ite_eq_right h',ite_eq_right h])
  rw [← hδ] at h
  unfold energy
  change (𝔼 z ∈ B.rows ×ˢ E.rows, _) ≤ _
  rw [expect_prod',show (𝔼 z ∈ (B.prod E).rows, g z^2) =
    𝔼 y ∈ E.rows, 𝔼 x ∈ B.rows, g (x,y)^2 from expect_prod' _ _ _]
  refine h.trans (mul_le_mul_of_nonneg_right ?_
    (expect_nonneg fun y _ => expect_nonneg fun x _ => sq_nonneg (g (x,y))))
  have hnonneg : 0 ≤ (B.prod E).mass D := by
    unfold mass
    exact expect_nonneg fun _ _ => by split_ifs <;> norm_num
  have hle : (B.prod E).mass D ≤ 1 := by
    unfold mass
    refine (expect_le_expect (g := fun _ => 1) (fun _ _ => by split_ifs <;> norm_num)).trans ?_
    by_cases hne : (B.prod E).rows.Nonempty
    · rw [expect_const hne]
    · simp [not_nonempty_iff_eq_empty.mp hne]
  rw [add_mul]
  have hz : 0 ≤ min c₁ c₂ / 2 := div_nonneg (le_min hc₁ hc₂) (by norm_num)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' hnonneg hle hz
      (by linarith [min_le_left c₁ c₂])) hC₁)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' hnonneg hle hz
      (by linarith [min_le_right c₁ c₂])) hC₂)

/-- A slice with its one-exchange relation and centered linear scores. -/
def slice {α : Type*} [DecidableEq α] (I : Finset α) (k : ℕ) : InteriorBlock (Finset α) where
  rows := I.powersetCard k
  near X Y := (X \ Y).card ≤ 1
  score g := ∃ c : α → ℝ, (∑ i ∈ I, c i) = 0 ∧ ∀ X, g X = ∑ i ∈ X, c i

/-- The relative one-slice estimate in the product induction interface. -/
theorem slice_hasEstimate {α : Type*} [DecidableEq α]
    {I : Finset α} {k : ℕ} (hk : 0 < k) (hkI : k < I.card)
    (hfrac : (k : ℝ) / I.card ≤ 3/5) :
    (slice I k).HasEstimate 50 (1/4) := by
  classical
  intro D g hg
  obtain ⟨c,hc,hg⟩ := hg
  let S := I.powersetCard k
  let A := S.filter D
  have hA : A ⊆ I.powersetCard k := filter_subset _ _
  have hD (x) (hx : x ∈ S) : x ∈ A ↔ D x := by simp [A,hx]
  have hm : (slice I k).mass D = smean I k (interiorFamilyIndicator A) := by
    apply expect_congr rfl
    intro x hx
    simp [interiorFamilyIndicator, hD x hx]
  have hi (x) (hx : x ∈ S) :
      x ∈ sliceInterior I k 1 A ↔ (slice I k).inside D x := by
    have hx' : x ∈ I.powersetCard k := hx
    simp only [sliceInterior, mem_filter, hx', true_and, inside,slice]
    exact forall_congr' fun y => forall_congr' fun hy =>
      forall_congr' fun _ => hD y hy
  have he : (slice I k).energy D g =
      smean I k (fun x => interiorFamilyIndicator (sliceInterior I k 1 A) x *
        (∑ i ∈ x, c i)^2) := by
    apply expect_congr rfl
    intro x hx
    simp only [interiorFamilyIndicator, hi x hx,hg,ite_mul,one_mul,zero_mul]
  have h := interior_restricted_linear_relative hk hkI hfrac hA c hc
  rw [he,hm]
  have hzero : 0 ≤ smean I k (interiorFamilyIndicator A) :=
    expect_nonneg fun x _ => by unfold interiorFamilyIndicator; split_ifs <;> norm_num
  have hp : Real.sqrt (Real.sqrt (smean I k (interiorFamilyIndicator A))) =
      (smean I k (interiorFamilyIndicator A))^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hzero]
    norm_num
  simp only [hg]
  simp only [hp] at h
  simpa only [smean,slice] using h

/-- Heterogeneous tuples of slice rows, with one coordinate per block. -/
abbrev Rows {α : Type*} (blocks : List (Finset α × ℕ)) : Type _ :=
  match blocks with
  | [] => PUnit
  | _ :: tail => Finset α × Rows tail

def slices {α : Type*} [DecidableEq α] :
    (blocks : List (Finset α × ℕ)) → InteriorBlock (Rows blocks)
  | [] => ⟨{PUnit.unit}, fun _ _ => True, fun _ => True⟩
  | b :: tail => (slice b.1 b.2).prod (slices tail)

private theorem base_hasEstimate {α : Type*} [DecidableEq α] :
    (slices ([] : List (Finset α × ℕ))).HasEstimate 1 (1/4) := by
  classical
  intro D g _
  change (𝔼 x ∈ ({PUnit.unit} : Finset (Rows ([] : List (Finset α × ℕ)))),
    if (slices []).inside D x then g x^2 else 0) ≤
    1 * (𝔼 x ∈ {PUnit.unit}, if D x then (1:ℝ) else 0)^(1/4:ℝ) *
      𝔼 x ∈ {PUnit.unit}, g x^2
  rw [expect_singleton,expect_singleton,expect_singleton]
  have he : (slices []).inside D PUnit.unit ↔ D PUnit.unit := by
    constructor
    · intro h
      exact h PUnit.unit (by simp [slices]) trivial
    · intro h x hx _
      have hx' : x = PUnit.unit := by
        change x ∈ ({PUnit.unit} : Finset (Rows ([] : List (Finset α × ℕ)))) at hx
        exact mem_singleton.mp hx
      rwa [hx']
  by_cases h : D PUnit.unit
  · rw [ite_eq_left (he.mpr h),ite_eq_left h,Real.one_rpow,one_mul,one_mul]
  · rw [ite_eq_right (fun hn => h (he.mp hn)),ite_eq_right h,Real.zero_rpow (by norm_num),
      mul_zero,zero_mul]

noncomputable def tensorExponent : ℕ → ℝ
  | 0 => 1/4
  | n+1 => min (1/4) (tensorExponent n) / 2

theorem tensorExponent_pos (n : ℕ) : 0 < tensorExponent n := by
  induction n with
  | zero => norm_num [tensorExponent]
  | succ n hn => exact div_pos (lt_min (by norm_num) hn) (by norm_num)

/-- All finite numbers of independent blocks, with constants and a positive
exponent depending only on their number. -/
theorem slices_hasEstimate {α : Type*} [DecidableEq α] (blocks : List (Finset α × ℕ))
    (hblocks : ∀ b ∈ blocks, 0 < b.2 ∧ b.2 < b.1.card ∧ (b.2 : ℝ) / b.1.card ≤ 3/5) :
    (slices blocks).HasEstimate (50*(blocks.length : ℝ)+1) (tensorExponent blocks.length) := by
  induction blocks with
  | nil => simpa [tensorExponent] using (base_hasEstimate (α := α))
  | cons b tail ih =>
    obtain ⟨hk,hkI,hfrac⟩ := hblocks b (by simp)
    have htail := ih fun d hd => hblocks d (List.mem_cons_of_mem b hd)
    have h := hasEstimate_prod (by norm_num) (by positivity) (by norm_num)
      (tensorExponent_pos tail.length).le (slice_hasEstimate hk hkI hfrac) htail
    have he : (50 + (50*(tail.length : ℝ)+1) : ℝ) =
        50*((tail.length+1 : ℕ) : ℝ)+1 := by push_cast; ring
    rw [he] at h
    exact h

end InteriorBlock
end WindowSlices
