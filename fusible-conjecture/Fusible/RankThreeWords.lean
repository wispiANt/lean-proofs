module

public import Fusible.CellTransportRows
public import Fusible.RankThreeCenters
public import Fusible.GlobalReflectStrip
public import Fusible.EndpointIndex

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 EnxLimit
open FusibleNumber.Theorem6 (bit)
noncomputable section

/-- One or both upper endpoints of the box may be used. The lower endpoints
remain open so that the translated fusion has strict legality. -/
def HalfOpenBoxVacant (A B w δ : ℚ) : Prop :=
  ∀ x y, A-w<x → x≤A → B-w<y → y≤B → x+y=A+B-w+2*δ →
    IsFusible x → IsFusible y → False

theorem HalfOpenBoxVacant.open_box {A B w δ : ℚ} (h : HalfOpenBoxVacant A B w δ) :
    OpenBoxVacant A B w δ := by
  intro x y xl xh yl yh sum fx fy
  exact h x y xl xh.le yl yh.le sum fx fy

/-- On the shifted diagonal, occupied pairs in the open rectangle have
both operand heights bounded by the specified height. -/
def OpenBoxHeightBound (A B w δ : ℚ) (height : ℕ) : Prop :=
  ∀ x y, A-w<x → x<A → B-w<y → y<B → x+y=A+B-w+2*δ →
    IsFusible x → IsFusible y → max (hmax x) (hmax y) ≤ height

namespace CellTransport

private theorem checked_arm_shift (d : ℕ) (A B : ℚ) (hA : A≤3073/1024)
    (trace : Option (CellData × CellData)) (h : ArmCheck d A B trace) :
    BoxShift A d (A-B) := by
  cases trace with
  | none =>
    change A = B at h
    subst B
    intro x _ _ fx
    simpa using fx
  | some data =>
    obtain ⟨src,dst⟩ := data
    exact transport_check_sound (P := 3073/1024)
      (fun x fx hx => good_first_band ⟨x,fx⟩ hx) (by norm_num) hA h

/-- The checked translations apply at the displaced diagonal with the
same legal images. Only the exclusion theorem for the center changes. -/
theorem word_row_shifted_vacant (row : WordRow) (h : WordRowCheck row)
    (δ : ℚ) (empty : ¬ IsFusible (row.center+δ)) :
    HalfOpenBoxVacant row.roofA (2*(3073/1024)-1+bit row.m-row.roofA) (bit row.m) δ := by
  obtain ⟨sum,la,lb,left,right,lega,legb,center,_,_⟩ := h
  have hb : row.roofB = 2*(3073/1024)-1+bit row.m-row.roofA := by linarith
  rw [← hb]
  intro x y xl xh yl yh hxy fx fy
  have sa := checked_arm_shift _ _ _ la _ left x xl xh fx
  have sb := checked_arm_shift _ _ _ lb _ right y yl yh fy
  have leg : |(x-(row.roofA-row.x))-(y-(row.roofB-row.y))| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have eq : ((x-(row.roofA-row.x))+(y-(row.roofB-row.y))+1)/2 = row.center+δ := by
    linarith
  exact empty (eq ▸ IsFusible.fuse _ _ sa sb leg)

/-- Translate a shifted split in an original open rectangle. The roof
translations preserve the heights of both interior occupants. -/
theorem word_row_shifted_height_bound (row : WordRow) (h : WordRowCheck row)
    {δ : ℚ} {height : ℕ} (price : IsFusible (row.center+δ) → hmax (row.center+δ)≤height+1) :
    OpenBoxHeightBound row.roofA (2*(3073/1024)-1+bit row.m-row.roofA) (bit row.m) δ height := by
  obtain ⟨sum,la,lb,left,right,lega,legb,center,_,_⟩ := h
  have hb : row.roofB = 2*(3073/1024)-1+bit row.m-row.roofA := by linarith
  rw [← hb]
  intro x y xl xh yl yh hxy fx fy
  have gA : EnxLimit.Grid row.roofA row.m := ⟨row.j,by simp [WordRow.roofA]⟩
  have gB : EnxLimit.Grid row.roofB row.m := ⟨row.k,by simp [WordRow.roofB]⟩
  have fA := (grid_open_left_limit gA fx xl xh).1
  have fB := (grid_open_left_limit gB fy yl yh).1
  have sa := checked_arm_shift _ _ _ la _ left
  have sb := checked_arm_shift _ _ _ lb _ right
  have ea := interior_translation_height fA sa fx xl xh
  have eb := interior_translation_height fB sb fy yl yh
  have legal : |(x-(row.roofA-row.x))-(y-(row.roofB-row.y))| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have eq : row.center+δ = ((x-(row.roofA-row.x))+(y-(row.roofB-row.y))+1)/2 := by linarith
  have fuse := Splits.fuse_lb (sa x xl xh.le fx) (sb y yl yh.le fy) legal eq
  have paid := price fuse.1
  omega

private theorem rank_three_word_row_vacant (row : WordRow) (h : WordRowCheck row) :
    HalfOpenBoxVacant row.roofA (2*(3073/1024)-1+bit row.m-row.roofA)
      (bit row.m) rankThreeTestShift := by
  apply word_row_shifted_vacant row h
  exact rank_three_word_center_vacant h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2
    ⟨row.centerNumerator,by norm_num [WordRow.center]⟩

/-- Search the already checked chunks by upper operand index. -/
def vacancyBuckets : List (ℕ × List WordRow) := [(4128, wordRows0), (4154, wordRows1), (4179, wordRows2), (4204, wordRows3), (4229, wordRows4), (4254, wordRows5), (4279, wordRows6), (4304, wordRows7), (4329, wordRows8), (4355, wordRows9), (4380, wordRows10), (4405, wordRows11), (4431, wordRows12), (4457, wordRows13), (4484, wordRows14), (4515, wordRows15), (4561, wordRows16), (4607, wordRows17), (4632, wordRows18), (4657, wordRows19), (4682, wordRows20), (4707, wordRows21), (4732, wordRows22), (4757, wordRows23), (4782, wordRows24), (4807, wordRows25), (4841, wordRows26), (4866, wordRows27), (4891, wordRows28), (4916, wordRows29), (4941, wordRows30), (4967, wordRows31), (4992, wordRows32), (5017, wordRows33), (5042, wordRows34), (5068, wordRows35), (5093, wordRows36), (5118, wordRows37), (18205, wordRows38), (73537, wordRows39)]

private theorem bucket_word_row_check (bucket : ℕ × List WordRow)
    (member : bucket ∈ vacancyBuckets) (row : WordRow) (includes : row ∈ bucket.2) :
    WordRowCheck row := by
  simp only [vacancyBuckets,List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wordRows0Sound row includes
  · exact wordRows1Sound row includes
  · exact wordRows2Sound row includes
  · exact wordRows3Sound row includes
  · exact wordRows4Sound row includes
  · exact wordRows5Sound row includes
  · exact wordRows6Sound row includes
  · exact wordRows7Sound row includes
  · exact wordRows8Sound row includes
  · exact wordRows9Sound row includes
  · exact wordRows10Sound row includes
  · exact wordRows11Sound row includes
  · exact wordRows12Sound row includes
  · exact wordRows13Sound row includes
  · exact wordRows14Sound row includes
  · exact wordRows15Sound row includes
  · exact wordRows16Sound row includes
  · exact wordRows17Sound row includes
  · exact wordRows18Sound row includes
  · exact wordRows19Sound row includes
  · exact wordRows20Sound row includes
  · exact wordRows21Sound row includes
  · exact wordRows22Sound row includes
  · exact wordRows23Sound row includes
  · exact wordRows24Sound row includes
  · exact wordRows25Sound row includes
  · exact wordRows26Sound row includes
  · exact wordRows27Sound row includes
  · exact wordRows28Sound row includes
  · exact wordRows29Sound row includes
  · exact wordRows30Sound row includes
  · exact wordRows31Sound row includes
  · exact wordRows32Sound row includes
  · exact wordRows33Sound row includes
  · exact wordRows34Sound row includes
  · exact wordRows35Sound row includes
  · exact wordRows36Sound row includes
  · exact wordRows37Sound row includes
  · exact wordRows38Sound row includes
  · exact wordRows39Sound row includes
def vacancyRowAt (m j : ℕ) : Option WordRow := do
  let bucket ← vacancyBuckets.find? (fun pair => decide (j≤pair.1))
  bucket.2.find? (fun row => row.m == m && row.j == j)

private theorem vacancyRowAt_sound {m j : ℕ} {row : WordRow}
    (h : vacancyRowAt m j = some row) : WordRowCheck row ∧ row.m=m ∧ row.j=j := by
  unfold vacancyRowAt at h
  cases hb : vacancyBuckets.find? (fun pair => decide (j≤pair.1)) with
  | none => simp [hb] at h
  | some bucket =>
    simp only [hb] at h
    have check := bucket_word_row_check bucket (List.mem_of_find?_eq_some hb) row (List.mem_of_find?_eq_some h)
    have address := List.find?_some h
    simp only [Bool.and_eq_true,beq_iff_eq] at address
    exact ⟨check,address⟩

def WordCellVacantListed (m j : ℕ) : Prop := (vacancyRowAt m j).isSome = true

instance (m j : ℕ) : Decidable (WordCellVacantListed m j) := by
  unfold WordCellVacantListed
  infer_instance

/-- The same word-table lookup excludes occupied pairs at the rank-three
test point. This proof reuses the original certificate of each row. -/
theorem word_cell_vacant (m j : ℕ) (listed : WordCellVacantListed m j) :
    HalfOpenBoxVacant ((j:ℚ)/2^m) (2*(3073/1024)-1+bit m-(j:ℚ)/2^m)
      (bit m) rankThreeTestShift := by
  cases h : vacancyRowAt m j with
  | none => simp [WordCellVacantListed,h] at listed
  | some row =>
    obtain ⟨check,hM,hJ⟩ := vacancyRowAt_sound h
    have cover := rank_three_word_row_vacant row check
    simpa [WordRow.roofA,hM,hJ] using cover

theorem word_cell_vacant_open (m j : ℕ) (listed : WordCellVacantListed m j) :
    OpenBoxVacant ((j:ℚ)/2^m) (2*(3073/1024)-1+bit m-(j:ℚ)/2^m)
      (bit m) rankThreeTestShift := (word_cell_vacant m j listed).open_box

/-- Price every occupied shifted split in a checked word row from its
translated center's height, without rebuilding the certificate table. -/
theorem word_cell_shifted_height_bound (m j : ℕ) (listed : WordCellVacantListed m j)
    {δ : ℚ} {height : ℕ}
    (price : ∀ W : ℚ, 2≤W → W≤6145/2048 → EnxLimit.Grid W 11 →
      IsFusible (W+δ) → hmax (W+δ)≤height+1) :
    OpenBoxHeightBound ((j:ℚ)/2^m) (2*(3073/1024)-1+bit m-(j:ℚ)/2^m)
      (bit m) δ height := by
  cases h : vacancyRowAt m j with
  | none => simp [WordCellVacantListed,h] at listed
  | some row =>
    obtain ⟨check,hM,hJ⟩ := vacancyRowAt_sound h
    have grid : EnxLimit.Grid row.center 11 := ⟨row.centerNumerator,by norm_num [WordRow.center]⟩
    have cover := word_row_shifted_height_bound row check
      (price _ check.2.2.2.2.2.2.2.2.1 check.2.2.2.2.2.2.2.2.2 grid)
    simpa [WordRow.roofA,hM,hJ] using cover

end CellTransport

/-- A skipped successor roof excludes its entire open left cell. At its
right endpoint the complementary floor receives the whole test displacement. -/
theorem rank_three_successor_roof_vacant {A B : ℚ} (succ : IsSucc A)
    (ga : EnxLimit.Grid A 11) (gb : EnxLimit.Grid B 11)
    (al : 2≤A) (au : A≤3) (bl : 2≤B-bit 11) (bu : B≤3)
    (balance : A+B=2*(3073/1024)-1+bit 11) :
    HalfOpenBoxVacant A B (bit 11) rankThreeTestShift := by
  intro x y xl xu yl yu sum fx fy
  have eq : x=A := by
    rcases xu.eq_or_lt with eq | strict
    · exact eq
    · exact ((grid_open_left_limit ga fx xl strict).2.2 succ).elim
  have fe : IsFusible A := eq ▸ fx
  have ye : y = B-bit 11+2*rankThreeTestShift := by linarith
  exact rank_three_top_coarse_pair_vacant al bl au (by linarith [FusibleNumber.Theorem6.bit_pos 11])
    ga (gSub gb (gPow _ _ le_rfl)) (by change A+(B-bit 11)=2*(3073/1024)-1; linarith) (a := 0) (b := 2*rankThreeTestShift)
    (by norm_num) (by linarith [rank_three_test_shift_positive]) (by ring) (by simpa using fe)
    (ye ▸ fy)

end

end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CellTransport.word_cell_vacant
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.rank_three_successor_roof_vacant
