module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

/-! The exponent of Katz and Tao for sums and differences: Definition 3.1 of N. Katz and T. Tao,
*New bounds for Kakeya problems*, arXiv:math/0102135, for the slopes 0, 1 and ∞. -/

namespace AbelianSquares
open Real

/-- The largest of the numbers of values of `a`, of `b` and of `a + b` on `G`. -/
def sumsBound {Z : Type*} [DecidableEq Z] [Add Z] (G : Finset (Z × Z)) : ℕ :=
  max (max (G.image Prod.fst).card (G.image Prod.snd).card) (G.image fun g => g.1 + g.2).card

/-- `SD α` is the statement `SD({0, 1, ∞}, α)` over the real line: `#G ≤ N ^ α` for every finite
`G ⊆ ℝ × ℝ` on which `(a, b) ↦ a - b` is one-to-one, where `N` is the largest of the numbers of
values of `a`, of `b` and of `a + b` on `G`. -/
noncomputable def SD (α : ℝ) : Prop :=
  ∀ G : Finset (ℝ × ℝ), Set.InjOn (fun g : ℝ × ℝ => g.1 - g.2) G →
    (G.card : ℝ) ≤ (sumsBound G : ℝ) ^ α

/-- The Katz–Tao exponent for sums and differences: the infimum of all `α` with `SD α`. -/
noncomputable def ktExponent : ℝ := sInf {α | SD α}

lemma card_le_sq {Z : Type*} [DecidableEq Z] [Add Z] (G : Finset (Z × Z)) :
    G.card ≤ sumsBound G ^ 2 := by
  have h : G ⊆ (G.image Prod.fst) ×ˢ (G.image Prod.snd) := fun g hg =>
    Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hg, Finset.mem_image_of_mem _ hg⟩
  have h1 := Finset.card_le_card h
  rw [Finset.card_product] at h1
  refine h1.trans ?_
  rw [sq]
  exact Nat.mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _))

lemma SD_two : SD 2 := fun G _ => by
  have := card_le_sq G
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  exact_mod_cast this

lemma SD.one_le {α : ℝ} (h : SD α) : 1 ≤ α := by
  have h1 := h {(0, 0), (1, 0)} (by
    intro x hx y hy e
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp at e ⊢)
  have h2 : ({(0, 0), (1, 0)} : Finset (ℝ × ℝ)).card = 2 := by
    rw [Finset.card_pair]; simp
  have h3 : sumsBound ({(0, 0), (1, 0)} : Finset (ℝ × ℝ)) = 2 := by
    simp [sumsBound, Finset.image_insert]
  rw [h2, h3] at h1
  by_contra hα
  have h4 : ((2 : ℕ) : ℝ) ^ α < ((2 : ℕ) : ℝ) ^ (1 : ℝ) :=
    rpow_lt_rpow_of_exponent_lt (by norm_num) (not_le.1 hα)
  rw [rpow_one] at h4
  linarith

lemma SD_bddBelow : BddBelow {α | SD α} := ⟨1, fun _ h => h.one_le⟩

lemma sumsBound_pos {Z : Type*} [DecidableEq Z] [Add Z] {G : Finset (Z × Z)} (h : G.Nonempty) :
    1 ≤ sumsBound G :=
  Nat.succ_le_of_lt (Finset.card_pos.2 (h.image Prod.fst)) |>.trans ((le_max_left _ _).trans (le_max_left _ _))

lemma SD.mono {α β : ℝ} (h : SD α) (hab : α ≤ β) : SD β := fun G hG => by
  rcases G.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  · exact (h G hG).trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast sumsBound_pos hne) hab)

lemma SD_of_lt {α : ℝ} (h : ktExponent < α) : SD α := by
  obtain ⟨β, hβ, hlt⟩ := exists_lt_of_csInf_lt ⟨2, SD_two⟩ h
  exact SD.mono hβ hlt.le

lemma not_SD_of_lt {α : ℝ} (h : α < ktExponent) : ¬ SD α := fun h1 =>
  absurd (csInf_le SD_bddBelow h1) (not_le.2 h)

lemma ktExponent_le_two : ktExponent ≤ 2 := csInf_le SD_bddBelow SD_two

lemma one_le_ktExponent : 1 ≤ ktExponent := le_csInf ⟨2, SD_two⟩ fun _ h => h.one_le

/-- A finite set of integer vectors can be separated from zero by one additive map to `ℤ`. -/
lemma exists_hom {k : ℕ} (F : Finset (Fin k → ℤ)) :
    ∃ φ : (Fin k → ℤ) →+ ℤ, ∀ u ∈ F, φ u = 0 → u = 0 := by
  classical
  let P : (Fin k → ℤ) → Polynomial ℤ := fun u => ∑ i, Polynomial.C (u i) * Polynomial.X ^ (i : ℕ)
  have hP : ∀ u, P u = 0 → u = 0 := by
    intro u h
    funext i
    have := congrArg (fun q : Polynomial ℤ => q.coeff (i : ℕ)) h
    simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using this
  obtain ⟨B, hB⟩ := Infinite.exists_notMem_finset (F.biUnion fun u => (P u).roots.toFinset)
  refine ⟨⟨⟨fun u => ∑ i, u i * B ^ (i : ℕ), by simp⟩, fun u v => by
    simp [add_mul, Finset.sum_add_distrib]⟩, fun u hu h => ?_⟩
  by_contra hne
  apply hB
  rw [Finset.mem_biUnion]
  refine ⟨u, hu, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (fun h0 => hne (hP u h0))]
  simpa [P, Polynomial.IsRoot, Polynomial.eval_finsetSum] using h

/-- Examples in a torsion-free abelian group can be moved to the integers. -/
lemma exists_int_model {Z : Type*} [AddCommGroup Z] [Module.IsTorsionFree ℤ Z] [DecidableEq Z]
    (G : Finset (Z × Z)) (hG : Set.InjOn (fun g : Z × Z => g.1 - g.2) G) :
    ∃ E : Finset (ℤ × ℤ), E.card = G.card ∧ Set.InjOn (fun g : ℤ × ℤ => g.1 - g.2) E ∧
      sumsBound E ≤ sumsBound G := by
  classical
  let V : Set Z := (G.image Prod.fst ∪ G.image Prod.snd : Finset Z)
  let H : Submodule ℤ Z := Submodule.span ℤ V
  have : Module.Finite ℤ H := Module.Finite.span_of_finite ℤ (Finset.finite_toSet _)
  let e := (Module.finBasis ℤ H).equivFun
  have m1 : ∀ g ∈ G, g.1 ∈ H := fun g hg => Submodule.subset_span (by
    simp only [V, Finset.coe_union]; left; exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hg))
  have m2 : ∀ g ∈ G, g.2 ∈ H := fun g hg => Submodule.subset_span (by
    simp only [V, Finset.coe_union]; right; exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hg))
  let q : Z → (Fin (Module.finrank ℤ H) → ℤ) := fun x => if h : x ∈ H then e ⟨x, h⟩ else 0
  have qadd : ∀ x ∈ H, ∀ y ∈ H, q (x + y) = q x + q y := fun x hx y hy => by
    simp only [q, dite_eq_left hx, dite_eq_left hy, dite_eq_left (H.add_mem hx hy), ← map_add]; rfl
  have qinj : ∀ x ∈ H, ∀ y ∈ H, q x = q y → x = y := fun x hx y hy h => by
    simp only [q, dite_eq_left hx, dite_eq_left hy] at h
    simpa using e.injective h
  obtain ⟨φ, hφ⟩ := exists_hom ((G ×ˢ G).image fun z =>
    (q z.1.1 - q z.1.2) - (q z.2.1 - q z.2.2))
  let T : Z × Z → ℤ × ℤ := fun g => (φ (q g.1), φ (q g.2))
  have hT : ∀ g ∈ G, ∀ g' ∈ G, (T g).1 - (T g).2 = (T g').1 - (T g').2 → g = g' := by
    intro g hg g' hg' h
    have h1 := hφ _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product hg hg')) (by
      simp only [map_sub]; exact sub_eq_zero.2 h)
    simp only at h1
    have h2 : q g.1 + q g'.2 = q g'.1 + q g.2 := by
      have := sub_eq_zero.1 h1
      rw [sub_eq_sub_iff_add_eq_add] at this; exact this
    rw [← qadd _ (m1 g hg) _ (m2 g' hg'), ← qadd _ (m1 g' hg') _ (m2 g hg)] at h2
    have h3 := qinj _ (H.add_mem (m1 g hg) (m2 g' hg')) _ (H.add_mem (m1 g' hg') (m2 g hg)) h2
    exact hG hg hg' (sub_eq_sub_iff_add_eq_add.2 h3)
  refine ⟨G.image T, ?_, ?_, ?_⟩
  · exact Finset.card_image_of_injOn fun g hg g' hg' h => hT g hg g' hg' (by rw [h])
  · intro x hx y hy h
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    rw [hT g hg g' hg' h]
  · have key : ∀ (f : Z × Z → Z) (f' : ℤ × ℤ → ℤ), (∀ g ∈ G, f' (T g) = φ (q (f g))) →
        ((G.image T).image f').card ≤ (G.image f).card := by
      intro f f' h
      have : (G.image T).image f' = (G.image f).image fun x => φ (q x) := by
        rw [Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun g hg => h g hg
      rw [this]; exact Finset.card_image_le
    refine max_le_max (max_le_max (key _ _ fun g _ => rfl) (key _ _ fun g _ => rfl))
      (key _ _ fun g hg => ?_)
    rw [qadd _ (m1 g hg) _ (m2 g hg), map_add]

/-- `SD α` gives the same bound in every torsion-free abelian group, so in every real vector space,
as in the definition of Katz and Tao. -/
theorem SD.card_le {α : ℝ} (h : SD α) {Z : Type*} [AddCommGroup Z] [Module.IsTorsionFree ℤ Z]
    [DecidableEq Z] (G : Finset (Z × Z)) (hG : Set.InjOn (fun g : Z × Z => g.1 - g.2) G) :
    (G.card : ℝ) ≤ (sumsBound G : ℝ) ^ α := by
  classical
  obtain ⟨E, hc, hE, hN⟩ := exists_int_model G hG
  let T : ℤ × ℤ → ℝ × ℝ := fun g => (g.1, g.2)
  have hT : Function.Injective T := fun x y e => by
    simp only [T, Prod.mk.injEq, Int.cast_inj] at e; exact Prod.ext e.1 e.2
  have h1 := h (E.image T) (by
    intro x hx y hy e
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    have e' : g.1 - g.2 = g'.1 - g'.2 := by simp only [T] at e; exact_mod_cast e
    rw [hE hg hg' e'])
  rw [Finset.card_image_of_injective _ hT, hc] at h1
  have key : ∀ (f : ℝ × ℝ → ℝ) (f' : ℤ × ℤ → ℤ), (∀ g, f (T g) = f' g) →
      ((E.image T).image f).card ≤ (E.image f').card := by
    intro f f' hf
    have : (E.image T).image f = (E.image f').image (Int.cast : ℤ → ℝ) := by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun g _ => hf g
    rw [this]; exact Finset.card_image_le
  have h2 : sumsBound (E.image T) ≤ sumsBound E := max_le_max
    (max_le_max (key _ _ fun g => rfl) (key _ _ fun g => rfl)) (key _ _ fun g => by simp [T])
  exact h1.trans (rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h2.trans hN)
    (by linarith [h.one_le]))

end AbelianSquares
