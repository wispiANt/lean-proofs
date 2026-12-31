module
public import AsymmetricCovering.UnmarkedLaw
set_option synthInstance.maxSize 4096
@[expose] public section
namespace AsymmetricCovering.Geometry.First
open Finset Cells
open scoped Classical
noncomputable section
variable {I A K : Type} [DecidableEq I] [Fintype I] [Field K]
  [Fintype A] [DecidableEq A] [DecidableEq K] [Fintype K]
variable (F : Frame I A K) (W : Finset K)
  (p : Space I K → Bool → ℝ) (hp : ∀ b, ∑ u, p b u = 1)
  (l : Bool → ℝ) (hl : ∑ u, l u = 1)
  (hn : ∀ b u, 0 ≤ p b u) (hn' : ∀ u, 0 ≤ l u)
  (q : ℝ) (hq : ∀ b, p b false = q)

include hp hl hn hn' hq in
theorem world_point (x : Pt I K) (hx : first x.2 ≠ 0) (D : ℝ)
    (he : |W.card * q ^ pairs F - D| ≤ 1) :
    ∑ s, (if Sum.inl x ∈ (system F W s).live then law p l s else 0) *
      ((system F W s).deg (.inl x) - D)^2 ≤
      2 * ((W.card:ℝ) + ((Fintype.card A:ℝ) + 1)^2) := by
  let f := fun m => if absent (singles F x.2) m then
    ((∑ w ∈ W, indicator F x.2 m w) - D)^2 else (0:ℝ)
  have h := point_degree F x.2 hx p hp hn q hq 1 ⟨zero_le_one,le_rfl⟩ W D he
  have h' : (∑ m, mass p m * f m) ≤ 2 * ((W.card:ℝ) + ((Fintype.card A:ℝ) + 1)^2) := by
    exact le_trans (le_of_eq (sum_congr rfl fun m _ => by
      by_cases ha : absent (singles F x.2) m <;> simp [f,weight,ha])) h
  refine le_trans (sum_le_sum fun s _ => ?_) ((project_mark p hp l hl x.1 f).le.trans h')
  split
  · rename_i hv
    rw [point_index F W s x hv]
    simp only [f,(live_point F W s x hv).2,↓reduceIte,le_refl]
  · rw [zero_mul]
    apply mul_nonneg (nonnegative p l hn hn' s)
    unfold f
    split
    · exact sq_nonneg _
    · exact le_rfl

include hp hl hn hn' hq in
theorem world_line (x : Pt I K) (w : W) (a : A) (hx : first x.2 = 0)
    (hw : w.val ≠ height F a x.2)
    {T : ℕ} (hT : (others F a).card + T = Fintype.card A) (D : ℝ)
    (he : |Fintype.card K * (l false * q ^ (pairs F + T - 1)) - D| ≤ 1) :
    ∑ s, (if Sum.inr (w,a,x) ∈ (system F W s).live then law p l s else 0) *
      ((system F W s).deg (.inr (w,a,x)) - D)^2 ≤
      2 * ((Fintype.card K:ℝ) * loss F + ((Fintype.card A:ℝ) + 1)^2) := by
  let f := fun m : Sample I K => if absent (fixedTests F x.2 w.val a) m.1 then
    ((∑ b, lineX F x.2 w.val a m b) - D)^2 else (0:ℝ)
  have h := line_degree F x.2 w.val a p hp q hq (fun _ => l) (fun _ => hl) (l false)
    (fun _ => rfl) hn (fun _ => hn') hT hw D he
  have h' := project_line F p hp l hl x a f
  refine le_trans (sum_le_sum fun s _ => ?_) (h'.le.trans (le_trans ?_ h))
  · split
    · rename_i hv
      rw [line_index F W s x w a hx hv]
      have ha : absent (fixedTests F x.2 w.val a) (lineSample F s x a).1 :=
        live_line F W s x w a hx hv
      simp only [f,ha,↓reduceIte,le_refl]
    · rw [zero_mul]
      apply mul_nonneg (nonnegative p l hn hn' s)
      unfold f
      split
      · exact sq_nonneg _
      · exact le_rfl
  · exact le_of_eq (sum_congr rfl fun m _ => by
      by_cases ha : absent (fixedTests F x.2 w.val a) m.1 <;> simp [f,lineWeight,ha])

end
end AsymmetricCovering.Geometry.First
