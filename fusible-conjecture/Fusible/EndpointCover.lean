module

public import Fusible.FrontierReflection

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

/-- The heights to be checked on an open operand rectangle of a fixed width.
The two upper endpoints and their common resolution are parameters. -/
def EndpointCellBound (k : ℕ) (A B : ℚ) : Prop := ∀ F G,
  Split (3073/1024) F G → A-bit k < F → F < A → B-bit k < G → G < B →
  max (hmax F) (hmax G) ≤ hmax (6145/2048)

/-- A translated rectangle can be priced at a fixed center on the known
reference grid. The input roof occupancies follow by rounding the operands. -/
theorem endpoint_cell_translate {k : ℕ} {A B X Y W : ℚ}
    (ga : EnxLimit.Grid A k) (gb : EnxLimit.Grid B k)
    (sa : BoxShift A k (A-X)) (sb : BoxShift B k (B-Y))
    (legA : X-Y+bit k ≤ 1) (legB : Y-X+bit k ≤ 1)
    (center : W=3073/1024-((A-X)+(B-Y))/2)
    (gw : EnxLimit.Grid W 11) (w₂ : 2≤W) (wr : W≤6145/2048) : EndpointCellBound k A B := by
  intro F G split flo fhi glo ghi
  have pos := bit_pos k
  have fA := Shape.rounded split.left ga (split.left.nonneg.trans fhi.le) flo
    (by change F<A+bit k; linarith)
  have fB := Shape.rounded split.right gb (split.right.nonneg.trans ghi.le) glo
    (by change G<B+bit k; linarith)
  have price := interior_box_bound split fA fB sa sb flo fhi glo ghi (by linarith) (by linarith)
  rw [← center] at price
  have f := sa _ flo fhi.le split.left
  have g := sb _ glo ghi.le split.right
  have fw : IsFusible W := (Splits.fuse_lb f g (by rw [abs_lt]; constructor <;> linarith)
    (by linarith [split.value] : W = (F-(A-X)+(G-(B-Y))+1)/2)).1
  have e : cellR 2 1 = (6145/2048:ℚ) := by
    unfold cellR gapOf; rw [Theorem6.LemmaT.hmax_two]; norm_num
  have gp : EnxLimit.Grid W (hmax 2+1+1) := by rwa [Theorem6.LemmaT.hmax_two]
  have h := (pure_grid_price (P := 3073/1024)
    (fun t ft lt => good_first_band ⟨t,ft⟩ lt) Band.two_limit'.1 1 fw w₂ (e.symm ▸ wr)
    (by rw [e]; norm_num) gp).1
  rw [e] at h
  omega

/-- Splitting a diagonal through a rectangle creates two open subrectangles
and one boundary point. The boundary is an actual split and is priced explicitly. -/
theorem endpoint_cell_halves {k : ℕ} {A B : ℚ}
    (sum : A+B=2*(3073/1024)-1+bit k)
    (lhs : EndpointCellBound (k+1) (A-bit (k+1)) B)
    (rhs : EndpointCellBound (k+1) A (B-bit (k+1)))
    (middle : IsFusible (A-bit (k+1)) → IsFusible (B-bit (k+1)) →
      max (hmax (A-bit (k+1))) (hmax (B-bit (k+1))) ≤ hmax (6145/2048)) :
    EndpointCellBound k A B := by
  intro F G split fl fu gl gu
  have twice : 2*bit (k+1)=bit k := by rw [Theorem6.bit_succ]; ring
  have bal := split.value
  rcases lt_trichotomy F (A-bit (k+1)) with left | eq | right
  · exact lhs _ _ split (by linarith) left (by linarith) gu
  · have e : G=B-bit (k+1) := by linarith
    rw [eq,e] at split ⊢; exact middle split.left split.right
  · exact rhs _ _ split right fu (by linarith) (by linarith)

theorem endpoint_key_cell {k : ℕ} {B : ℚ} (fine : 12≤k) :
    EndpointCellBound k (17/8) B := by
  intro F G split low high _ _
  have width : bit k ≤ (1/4096:ℚ) := Theorem6.bit_le fine
  exact (frontier_key_neighborhood split (by linarith) high).le

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.endpoint_cell_translate
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.endpoint_cell_halves
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.endpoint_key_cell
