module

public import Fusible.ResidualEquivalence

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.MinimalFailure
open GapA2 Cell EnxLimit Freeze

/-- A counterexample to the scalar conclusion with all the tests of
`PrecisionResidual`. Only the successor tie has a value ordering. -/
structure Failed (C : ℕ) (P v F g : ℚ) (n : ℕ) : Prop where
  row : InputN C P v F g n
  ih : IH P
  att : hmax F + 1 = hmax P
  uncertified : ¬ PriceCertificate C (ref P v n) F
  offGrid : ¬ EnxLimit.Grid F (hmax g - 1)
  outside : OutsideRightCell F (ref P v n)
  branch : (Limit F ∧ hmax g < hmax F) ∨
    (IsSucc F ∧ hmax g = hmax F ∧ F ≤ g ∧
      ¬ PriceCertificate C (ref P v n) g ∧ OutsideRightCell g (ref P v n))
  loss : hmax (ref P v n) < hmax F

/-- Compare every failed orientation at this cut, parent, base and index. -/
structure Minimal (C : ℕ) (P v F g : ℚ) (n : ℕ) : Prop where
  failed : Failed C P v F g n
  least : ∀ A b, Failed C P v A b n → hmax g ≤ hmax b

theorem precision_iff_no_failure :
    PrecisionResidual ↔ ∀ C P v F g n, ¬ Failed C P v F g n := by
  constructor
  · intro residual C P v F g n h
    exact h.loss.not_ge (residual C P v F g n h.row h.ih h.att h.uncertified
      h.offGrid h.outside h.branch)
  · intro exclude C P v F g n row ih att cert grid outside branch
    exact le_of_not_gt fun loss =>
      exclude C P v F g n ⟨row, ih, att, cert, grid, outside, branch, loss⟩

variable {C : ℕ} {P v F g : ℚ} {n : ℕ} {F' g' : ℚ}

theorem height_eq (h : Failed C P v F g n) (k : Failed C P v F' g' n) :
    hmax F = hmax F' :=
  Nat.succ.inj (h.att.trans k.att.symm)

/-- Minimize the image in ℕ and pull back a witness. The incoming pair
can be on either branch, independently of the minimizing pair. -/
theorem select_minimal (h : Failed C P v F g n) :
    ∃ A b, Minimal C P v A b n ∧ hmax A = hmax F ∧ hmax b ≤ hmax g := by
  classical
  have ex : ∃ H : ℕ, ∃ A b, Failed C P v A b n ∧ hmax b = H :=
    ⟨hmax g, F, g, h, rfl⟩
  obtain ⟨A, b, k, hb⟩ := Nat.find_spec ex
  have m : Minimal C P v A b n := by
    refine ⟨k, fun X y hy => ?_⟩
    rw [hb]
    exact Nat.find_min' ex ⟨X, y, hy, rfl⟩
  exact ⟨A, b, m, height_eq k h, m.least F g h⟩

theorem precision_iff_no_minimal :
    PrecisionResidual ↔ ∀ C P v F g n, ¬ Minimal C P v F g n := by
  rw [precision_iff_no_failure]
  constructor
  · exact fun exclude C P v F g n m => exclude C P v F g n m.failed
  · intro exclude C P v F g n h
    obtain ⟨A, b, m, _, _⟩ := select_minimal h
    exact exclude C P v A b n m

/-- The remaining universal obligation for the statement. -/
theorem partner_of_no_minimal (exclude : ∀ C P v F g n, ¬ Minimal C P v F g n) :
    PartnerMembership :=
  precision_iff_catalog.mp (precision_iff_no_minimal.mpr exclude)

/-- A competing split cannot improve the attaining height. -/
theorem attains_of_comparison (h : Failed C P v F g n) (split : Split P F' g')
    (cmp : hmax F ≤ hmax F') : hmax F' + 1 = hmax P := by
  have cap := (Splits.fuse_lb split.left split.right split.valid split.value.symm).2.1
  exact le_antisymm cap (h.att.ge.trans (Nat.succ_le_succ cmp))

/-- Recheck the limit branch using the new row's own tests. Each forbidden
certificate or grid event would pay the strict loss at the common reference. -/
theorem failed_of_limit_loss (row : InputN C P v F g n) (ih : IH P)
    (att : hmax F + 1 = hmax P) (lim : Limit F) (short : hmax g < hmax F)
    (loss : hmax (ref P v n) < hmax F) : Failed C P v F g n := by
  refine ⟨row, ih, att, ?_, ?_, ?_, .inl ⟨lim, short⟩, loss⟩
  · exact fun cert => loss.not_ge (scalar_of_attaining_certificate row ih att cert)
  · exact fun grid => loss.not_ge (price_of_coarser_operand row ih att grid).le
  · intro k grid
    apply le_of_not_gt
    intro inside
    exact loss.not_ge (right_grid_gain ih (by linarith [row.high.1, row.band, gapOf_pos v])
      grid (membership row.lim.1 row.iv ih) (reference_bracket row ih).1 inside
      (descent_value row.iv).2.2.2.2).le

/-- The reverse comparison comes from the original minimum
after requalifying the competitor. The selected pair does not change. -/
theorem replacement_height (m : Minimal C P v F g n) (row : InputN C P v F' g' n)
    (cmp : hmax F ≤ hmax F') (lim : Limit F') (mate : hmax g' ≤ hmax g)
    (short : hmax g < hmax F) : hmax g = hmax g' := by
  have att := attains_of_comparison m.failed row.split cmp
  have loss := m.failed.loss.trans_le cmp
  have k := failed_of_limit_loss row m.failed.ih att lim
    ((mate.trans_lt short).trans_le cmp) loss
  exact le_antisymm (m.least F' g' k) mate

/-- Build the replacement row from high occupied arms and their sum.
The two sums lie in the same window, each below Z v + 1. This gives
both absolute-value guards directly, even without an order on the arms. -/
theorem replacement_input (h : Failed C P v F g n) (left : IsFusible F')
    (succ : IsSucc g') (high : Z v ≤ F' ∧ Z v ≤ g') (sum : F' + g' = 2 * P - 1)
    (cmp : hmax F ≤ hmax F') (mate : hmax g' ≤ hmax g) : InputN C P v F' g' n := by
  have right : IsFusible g' := by
    obtain ⟨x, fx, hx⟩ := succ
    rw [hx]
    exact (succ_eq fx).1
  have raised := raised_iv h.row.lim.1 (by linarith [h.row.band]) h.row.iv
  have top : S P < Z v + 1 := by
    have hi : S P < edge v (S v) (n + 1) := raised.2.2.2.2.2
    rw [edges] at hi
    unfold Z
    unfold S at hi ⊢
    linarith [gapOf_pos v, div_pos (gapOf_pos v) (show (0 : ℚ) < 2^(n+1) by positivity)]
  have bound : P < Z v + 1 := lt_trans (lt_add_of_pos_right P (gapOf_pos P)) top
  have split : Split P F' g' :=
    ⟨left, right, by rw [abs_lt]; constructor <;> linarith [high.1, high.2], by linarith⟩
  have att := attains_of_comparison h split cmp
  have up : (g' + S F' + 1) / 2 = S P := by
    unfold S
    linarith [SE1.gap_two att]
  have legal : |S F' - g'| < 1 := by
    have hi : Z v ≤ S F' := high.1.trans (le_add_of_nonneg_right (gapOf_pos F').le)
    rw [abs_lt]
    constructor <;> linarith [high.2]
  have coarse : hmax g' < hmax (S F') := by
    have old := h.row.coarse
    rw [show hmax (S F) = hmax F + 1 from hmax_succ h.row.split.left] at old
    rw [show hmax (S F') = hmax F' + 1 from hmax_succ left]
    exact (mate.trans_lt old).trans_le (Nat.succ_le_succ cmp)
  exact ⟨h.row.lim, h.row.band, h.row.cut, h.row.iv, up.symm ▸ raised,
    split, legal, succ, coarse, high⟩

/-- The competing arms suffice. A strictly shorter mate rules
out a successor on the attaining side by the checked tie criterion. -/
theorem replacement_height_of_sum (m : Minimal C P v F g n) (left : IsFusible F')
    (succ : IsSucc g') (high : Z v ≤ F' ∧ Z v ≤ g') (sum : F' + g' = 2 * P - 1)
    (cmp : hmax F ≤ hmax F') (mate : hmax g' ≤ hmax g) (short : hmax g < hmax F) :
    hmax g = hmax g' := by
  have row := replacement_input m.failed left succ high sum cmp mate
  have att := attains_of_comparison m.failed row.split cmp
  have lt := (mate.trans_lt short).trans_le cmp
  have lim : Limit F' :=
    ⟨left, by linarith [high.1, row.band, gapOf_pos v],
      fun sf => lt.ne ((attaining_succ_iff row att).mp sf)⟩
  exact replacement_height m row cmp lim mate short

end FusibleNumber.TheoremC.HeightBridge.EB.MinimalFailure

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.MinimalFailure.precision_iff_no_failure
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.MinimalFailure.height_eq
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.MinimalFailure.select_minimal
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.MinimalFailure.precision_iff_no_minimal
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.MinimalFailure.partner_of_no_minimal
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.MinimalFailure.attains_of_comparison
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.MinimalFailure.failed_of_limit_loss
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.MinimalFailure.replacement_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.MinimalFailure.replacement_input
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.MinimalFailure.replacement_height_of_sum
