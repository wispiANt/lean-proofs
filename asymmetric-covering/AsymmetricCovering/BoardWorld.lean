module
public import AsymmetricCovering.BoardLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option synthInstance.maxSize 4096

/-! Expected squared errors on the common initial distribution. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Finset Cells
open scoped Classical
noncomputable section
variable {F I K U : Type} [Field F] [Field I] [Field K] [DecidableEq I]
  [Fintype I] [Fintype Iˣ] [Fintype Fˣ] [Fintype U] [Fintype K]
variable (T : Tower F I K) (W : Finset K)
  (p : Space I K → Bool → ℝ) (hp : ∀ b, ∑ u, p b u = 1)
  (t : I × K → Set (Fˣ × U) → ℝ) (ht : ∀ b, ∑ u, t b u = 1)
  (l : Bool → ℝ) (hl : ∑ u, l u = 1)
  (hn : ∀ b u, 0 ≤ p b u) (hn' : ∀ b u, 0 ≤ t b u) (hn'' : ∀ u, 0 ≤ l u)
  (q β : ℝ) (hq : ∀ b, p b true = q)
  (hb : ∀ b i, (∑ u, if i ∈ u then t b u else 0) = β)

include hp ht hl hn hn' hn'' hq hb in
theorem world_line (d : ℕ) (x : Point I K U) (u : Choice I W) (a : Dir F I)
    (hx : first x.2 = 0) (hw : u.2.val ≠ height T.frame a x.2)
    (hd : lineRate (Fintype.card (Dir F I)) q β (l true) ∈ Set.Icc (0:ℝ) 1)
    (D : ℝ) (he : |Fintype.card K * lineRate (Fintype.card (Dir F I)) q β (l true) - D| ≤ 1) :
    ∑ s, (if Sum.inr (u,a,x) ∈ (T.system W d s).live then world p t l s else 0) *
      ((T.system W d s).deg (.inr (u,a,x)) - D)^2 ≤
      2 * ((Fintype.card K:ℝ) * lineCost (Fintype.card (Dir F I)) +
        ((Fintype.card (Dir F I):ℝ) + 1)^2) := by
  have h := T.line_degree x.2 u.2.val a x.1.2 p hp t ht (fun _ => l) (fun _ => hl)
    hn hn' (fun _ => hn'') q β (l true) hq hb (fun _ => rfl) u.1.ne_zero hw hd D he
  have heq := T.project_line p hp t l hl x u.1 a
    (fun y => ((∑ b, T.lineCheck x.2 u.2.val a x.1.2 u.1.val y b) - D)^2)
  refine le_trans ?_ (heq.le.trans h)
  refine sum_le_sum fun s _ => ?_
  split
  · rename_i h
    rw [T.line_index W d s x u a hx h]
  · rw [zero_mul]
    exact mul_nonneg (world_nonneg p t l hn hn' hn'' s) (sq_nonneg _)

include hp ht hl hn hn' hn'' hq hb in
theorem world_point (d : ℕ) (x : Point I K U) (hx : first x.2 ≠ 0)
    (hd : rate (Fintype.card (Dir F I)) q β ∈ Set.Icc (0:ℝ) 1)
    (D : ℝ) (he : |W.card * rate (Fintype.card (Dir F I)) q β - D| ≤ 1) :
    ∑ s, (if Sum.inl x ∈ (T.system W d s).live then world p t l s else 0) *
      ((T.system W d s).deg (.inl x) - Fintype.card Iˣ * D)^2 ≤
      (Fintype.card Iˣ:ℝ)^2 * (2 * (W.card * ((Fintype.card (Dir F I):ℝ)^2) +
        ((Fintype.card (Dir F I):ℝ) + 1)^2)) := by
  let X := fun (s : Draw F I K U) (κ : Iˣ) => ∑ w ∈ W, T.allowed κ.val x.2 x.1.2 (sample s x κ) w
  have h (κ : Iˣ) (_ : κ ∈ univ) :
      ∑ s, world p t l s * (X s κ - D)^2 ≤
        2 * (W.card * ((Fintype.card (Dir F I):ℝ)^2) + ((Fintype.card (Dir F I):ℝ) + 1)^2) := by
    have heq := T.project_shift p hp t l hl x κ
      (fun y => ((∑ w ∈ W, T.allowed κ.val x.2 x.1.2 y w) - D)^2)
    exact heq.le.trans (T.shift_degree p hp t ht x.1.2 hn hn' q β hq hb κ.ne_zero hx W hd D he)
  have hu := sum_shifts _ (world_nonneg p t l hn hn' hn'') univ X D _ h
  rw [card_univ] at hu
  refine le_trans (sum_le_sum fun s _ => ?_) hu
  split
  · rename_i h
    rw [T.point_index W d s x h]
  · rw [zero_mul]
    exact mul_nonneg (world_nonneg p t l hn hn' hn'' s) (sq_nonneg _)

end
end AsymmetricCovering.Geometry.Tower
