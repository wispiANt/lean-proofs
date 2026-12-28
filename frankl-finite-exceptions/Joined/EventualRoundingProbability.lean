module

public import Joined.RoundingFieldLimit

@[expose] public section

open Finset Filter
open scoped Topology

namespace WindowRanks

open Classical in
/-- The finite projection limit only needs probability weights on an
eventual tail. The finitely many remaining indices may use a new
point of unit mass even when their underlying outcome types are empty. -/
theorem eventual_rounding_field_projection_limit {Ω : ℕ → Type*} [∀ i, Fintype (Ω i)]
    (w F T Z : (i : ℕ) → Ω i → ℝ) (p C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (hw : ∀ᶠ i in atTop, ∀ x, 0 ≤ w i x) (hw₁ : ∀ᶠ i in atTop, ∑ x, w i x = 1)
    (hClose : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun i => ∑ x, if δ < |F i x-T i x| then w i x else 0) atTop (𝓝 0))
    (hMom : ∀ᶠ i in atTop, (∑ x, w i x*|F i x|^p)+(∑ x, w i x*|T i x|^p) ≤ C)
    (hApprox : Tendsto (fun i => ∑ x, w i x*(T i x-Z i x)^2) atTop (𝓝 0)) :
    Tendsto (fun i => ∑ x, w i x*(F i x-Z i x)^2) atTop (𝓝 0) := by
  classical
  let good i := (∀ x, 0 ≤ w i x) ∧ ∑ x, w i x = 1
  have hGood : ∀ᶠ i in atTop, good i := hw.and hw₁
  let W (i : ℕ) (x : Option (Ω i)) :=
    if good i then x.elim 0 (w i) else x.elim 1 (fun _ => 0)
  let f (i : ℕ) (x : Option (Ω i)) := x.elim 0 (F i)
  let t (i : ℕ) (x : Option (Ω i)) := x.elim 0 (T i)
  let z (i : ℕ) (x : Option (Ω i)) := x.elim 0 (Z i)
  have hW (i : ℕ) (x : Option (Ω i)) : 0 ≤ W i x := by
    by_cases hi : good i
    · cases x <;> simp [W,hi,hi.1]
    · cases x <;> simp [W,hi]
  have hW₁ (i : ℕ) : ∑ x, W i x = 1 := by
    by_cases hi : good i
    · simp [Fintype.sum_option,W,hi,hi.2]
    · simp [Fintype.sum_option,W,hi]
  have hEv (g : (i : ℕ) → Option (Ω i) → ℝ) :
      (fun i => ∑ x, W i x*g i x) =ᶠ[atTop] fun i => ∑ x, w i x*g i (some x) := by
    filter_upwards [hGood] with i hi
    simp [Fintype.sum_option,W,hi]
  have hClose' (δ : ℝ) (hδ : 0 < δ) : Tendsto (fun i =>
      ∑ x, if δ < |f i x-t i x| then W i x else 0) atTop (𝓝 0) := by
    apply (hClose δ hδ).congr'
    filter_upwards [hGood] with i hi
    simp [Fintype.sum_option,W,hi,f,t,not_lt_of_ge hδ.le]
    apply sum_congr rfl
    intro x _
    by_cases hx : δ < |F i x-T i x| <;> simp [hx]
  have hMom' : ∀ᶠ i in atTop, (∑ x, W i x*|f i x|^p)+(∑ x, W i x*|t i x|^p) ≤ C := by
    filter_upwards [hMom,hEv (fun i x => |f i x|^p),hEv (fun i x => |t i x|^p)] with i hi he₁ he₂
    rw [he₁,he₂]
    exact hi
  have hApprox' : Tendsto (fun i => ∑ x, W i x*(t i x-z i x)^2) atTop (𝓝 0) :=
    hApprox.congr' (hEv (fun i x => (t i x-z i x)^2)).symm
  exact (rounding_field_projection_limit W f t z p C hp hC hW hW₁
    hClose' hMom' hApprox').congr' (hEv (fun i x => (f i x-z i x)^2))

end WindowRanks
