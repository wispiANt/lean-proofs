module

public import Fusible.FusibleResidual

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- On an attaining split the limit parent has a spare denominator column.
Consequently the operands lie on the same coarser grid, or both miss it. -/
theorem attaining_grid_iff {C : ℕ} {P v F g : ℚ} {n : ℕ} (row : InputN C P v F g n)
    (att : hmax F + 1 = hmax P) :
    EnxLimit.Grid F (hmax F-1) ↔ EnxLimit.Grid g (hmax F-1) := by
  have pos : 0 < hmax F := SE1.hmax_pos row.split.left (by linarith [row.band,row.high.1,gapOf_pos v])
  have ⟨p,hp⟩ := enxLimitDyadic P row.lim.1 row.lim.2.1 row.lim.2.2
  rw [show hmax P-1 = (hmax F-1)+1 by omega, pow_succ] at hp
  have dbl : EnxLimit.Grid (2*P) (hmax F-1) := ⟨p,by rw [hp]; ring⟩
  have sum := gSub dbl (gOne _)
  have eq := row.split.value
  constructor <;> intro h
  · exact (show 2*P-1-F=g by linarith) ▸ gSub sum h
  · have hF := gSub sum h
    rwa [show 2*P-1-g=F by linarith] at hF

/-- Among attaining normalized rows the other operand ties exactly when the
height-attaining operand is a successor. -/
theorem attaining_succ_iff {C : ℕ} {P v F g : ℚ} {n : ℕ} (row : InputN C P v F g n)
    (att : hmax F + 1 = hmax P) : IsSucc F ↔ hmax g = hmax F := by
  have pos : 0 < F := by linarith [row.band,row.high.1,gapOf_pos v]
  have hpos := SE1.hmax_pos row.split.left pos
  have grid := attaining_grid_iff row att
  constructor
  · intro sf
    have bound := row.coarse
    have height : hmax (S F) = hmax F+1 := hmax_succ row.split.left
    rw [height] at bound
    by_contra ne
    have gf := grid.mpr (Splits.gridF row.split.right (by omega))
    exact RunLow32.not_succ_of_grid (by omega) gf sf
  · intro eq
    by_contra ns
    have gf := enxLimitDyadic F row.split.left pos ns
    exact RunLow32.not_succ_of_grid (by omega) (grid.mp gf) row.sg

/-- In the tied case both normalizations have the same raised parent. -/
theorem attaining_swap {C : ℕ} {P v F g : ℚ} {n : ℕ} (row : InputN C P v F g n)
    (att : hmax F + 1 = hmax P) (succ : IsSucc F) : InputN C P v g F n := by
  have eq := (attaining_succ_iff row att).mp succ
  have gap : gapOf g = gapOf F := by unfold gapOf; rw [eq]
  have raise : (F + S g + 1)/2 = (g + S F + 1)/2 := by dsimp only [S]; rw [gap]; ring
  have gl := Splits.gridF row.split.left (m := hmax F) le_rfl
  have gr := Splits.gridF row.split.right (m := hmax F) eq.le
  have valid := row.split.valid
  rw [abs_lt] at valid
  have sep := gStep gr (gAdd gl (gOne _)) (show g < F+1 by linarith)
  have twice := Splits.two_gap F
  refine ⟨row.lim,row.band,row.cut,row.iv,raise ▸ row.upper,row.split.swap,?_,succ,?_,row.high.2,row.high.1⟩
  · rw [abs_lt]
    dsimp only [S]
    constructor <;> linarith [gapOf_pos F]
  · have height : hmax (S g) = hmax g+1 := hmax_succ row.split.right
    rw [height,eq]
    omega

/-- The previously established tests as a predicate of one ordered pair. -/
def PriceCertificate (C : ℕ) (r F : ℚ) : Prop :=
  GridCheckpoint r F ∨ RecordAbove r F ∨ OrderedCells C r F ∨ WordCheckpoint r F ∨
    IsFusible (2*r-1-F) ∨ IsFusible (2*S r-1-F)

theorem scalar_of_attaining_certificate {C : ℕ} {P v F g : ℚ} {n : ℕ} (row : InputN C P v F g n)
    (ih : IH P) (att : hmax F+1 = hmax P) (cert : PriceCertificate C (ref P v n) F) :
    hmax F ≤ hmax (ref P v n) := by
  have fr := membership row.lim.1 row.iv ih
  have rp := (descent_value row.iv).2.2.2.2
  have fp := (row.split.operand (Or.inl rfl)).2
  rcases cert with grid | rec | cells | word | reflect
  · exact weak_pays row ih (weakRace_of_checkpoint row ih grid)
  · have := record_pays row ih rec; omega
  · have c1 : (1:ℚ) ≤ C := by linarith [row.band,row.cut.2]
    exact scalar_of_ordered_cells (by exact_mod_cast c1) ih fr rp row.split.left fp cells
  · exact scalar_of_word_checkpoint ih fr rp row.split.left fp word
  · exact scalar_of_reflection row ih reflect

/-- In the tied case it suffices to price the smaller operand, and a certificate
on either operand removes the case. In the untied case the operand is a limit. -/
def TallestResidual : Prop := ∀ (C : ℕ) P v F g n, InputN C P v F g n → IH P →
  hmax F+1 = hmax P → ¬ PriceCertificate C (ref P v n) F →
  (Limit F ∧ hmax g < hmax F ∨
    IsSucc F ∧ hmax g = hmax F ∧ F ≤ g ∧ ¬ PriceCertificate C (ref P v n) g) →
  hmax F ≤ hmax (ref P v n)

private theorem attaining_price (rest : TallestResidual) {C : ℕ} {P v F g : ℚ} {n : ℕ}
    (row : InputN C P v F g n) (ih : IH P) (att : hmax F+1 = hmax P) :
    hmax F ≤ hmax (ref P v n) := by
  by_cases cF : PriceCertificate C (ref P v n) F
  · exact scalar_of_attaining_certificate row ih att cF
  by_cases sf : IsSucc F
  · have eq := (attaining_succ_iff row att).mp sf
    have swap := attaining_swap row att sf
    have attg : hmax g+1 = hmax P := by omega
    by_cases cg : PriceCertificate C (ref P v n) g
    · rw [← eq]; exact scalar_of_attaining_certificate swap ih attg cg
    rcases le_total F g with fg | gf
    · exact rest _ _ _ _ _ _ row ih att cF (.inr ⟨sf,eq,fg,cg⟩)
    · rw [← eq]; exact rest _ _ _ _ _ _ swap ih attg cg (.inr ⟨row.sg,eq.symm,gf,cF⟩)
  · have bound := row.coarse
    have height : hmax (S F) = hmax F+1 := hmax_succ row.split.left
    rw [height] at bound
    have ne : hmax g ≠ hmax F := fun h => sf ((attaining_succ_iff row att).mpr h)
    have lt : hmax g < hmax F := lt_of_le_of_ne (Nat.le_of_lt_succ bound) ne
    have pos : 0 < F := by linarith [row.band,row.high.1,gapOf_pos v]
    exact rest _ _ _ _ _ _ row ih att cF (.inl ⟨⟨row.split.left,pos,sf⟩,lt⟩)

/-- EveryBand limit step, keeping the attainment witness returned by normalization. -/
private theorem good_limit_of_tallest (rest : TallestResidual)
    {P : ℚ} (hP : Limit P) (P3 : 3 ≤ P) (ih : IH P) : Good P := by
  have P1 : (1:ℚ) ≤ P := by linarith
  apply good_of_upper hP.1 P1 ih
  have iv0 := strip_spec P1
  obtain ⟨v, hvb⟩ : ∃ v, base P = v := ⟨_, rfl⟩
  obtain ⟨n, hnb⟩ : ∃ n, idx P = n := ⟨_, rfl⟩
  have iv : InIv v (S v) P n := by rw [← hvb, ← hnb]; exact iv0
  have hT : T P = ref P v n := T_eq iv
  have v2 : 2 ≤ v := Band.base_ge_two iv P3
  have vpos : 0 < v := by linarith
  by_cases hint : ∃ M : ℕ, v = M
  · obtain ⟨M, hM⟩ := hint
    subst hM
    have M2 : 2 ≤ M := by exact_mod_cast v2
    obtain ⟨a, b, s, nh⟩ := IB.intBase_holds M P n M2 hP iv ih
    exact upper_of_nonHigh hP P3 ih s (by rw [hvb]; exact nh)
  have ivu : InIv v (S v) (S P) n := raised_iv hP.1 vpos iv
  have SPf : IsFusible (S P) := (succ_eq hP.1).1
  obtain ⟨a, b, s, ab, _⟩ := tallest' SPf (show (0:ℚ) < P + gapOf P by linarith [gapOf_pos P])
  by_cases nh : a < Z v
  · exact upper_of_nonHigh hP P3 ih s (by rw [hvb]; exact nh)
  have row : PairedHigh P v a b n := ⟨hP, ivu, s, ab, le_of_not_gt nh⟩
  have v2' : 2 < v := lt_of_le_of_ne v2 (fun e => hint ⟨2, by rw [← e]; norm_num⟩)
  -- the cut C = ⌊v⌋ + 1
  have cut : (((⌊v⌋₊ + 1 : ℕ) : ℚ)) - 1 < v ∧ v < ((⌊v⌋₊ + 1 : ℕ) : ℚ) := by
    push_cast
    refine ⟨?_, Nat.lt_floor_add_one v⟩
    have fl := Nat.floor_le vpos.le
    have ne : (⌊v⌋₊ : ℚ) ≠ v := fun e => hint ⟨⌊v⌋₊, e.symm⟩
    have := lt_of_le_of_ne fl ne
    linarith
  obtain ⟨F, g, input, tallF⟩ := normalizeN (C := ⌊v⌋₊ + 1) row v2' cut
  have pay := attaining_price rest input ih tallF
  rw [hT]
  omega

/-- Good at every fusible follows from the uncovered attaining rows. -/
theorem good_of_tallest_residual (rest : TallestResidual) :
    ∀ s : {t : ℚ // IsFusible t}, Good s.val := by
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    have ih : IH s.val := fun t ht lt => rec ⟨t, ht⟩ lt
    by_cases s3 : s.val < 3
    · exact (Band.below3_inv s s3).1
    have h3 : 3 ≤ s.val := le_of_not_gt s3
    by_cases sc : IsSucc s.val
    · obtain ⟨p, hp, e⟩ := sc
      have e' : s.val = S p := e
      rw [e'] at ih h3 ⊢
      have q1 : (1:ℚ) ≤ S p := by linarith
      have vpos : 0 < base (S p) := by
        have := (base_spec q1).2.2 1 R2.one_fus (by linarith)
        linarith
      exact good_succ hp q1 vpos ih
    · exact good_limit_of_tallest rest ⟨s.property, by linarith, sc⟩ h3 ih

/-- ENX Conjecture 7.1 in catalog form with the remaining obligation restricted
to attaining splits. -/
theorem conj_7_1_of_tallest_residual (rest : TallestResidual) (x y q : ℚ) (n : ℕ)
    (fus_x : IsFusible x) (fus_y : IsFusible y) (lt : x < y)
    (nmem_Ioo : ∀ z, IsFusible z → z ∉ Set.Ioo x y) :
    let m := y-x
    let ℓ (n : ℕ) := y+1-m/2^n
    IsFusible q → q ∈ Set.Ico (ℓ n) (ℓ (n+1)) → IsFusible (2*q-1-x-(2-1/2^n)*m) := by
  intro m ℓ hq hmem
  have iv : InIv x y q n := ⟨fus_x,fus_y,lt,nmem_Ioo,hmem⟩
  exact (good_of_tallest_residual rest ⟨q,hq⟩ x y n iv).1

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.attaining_grid_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.attaining_succ_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.attaining_swap
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.conj_7_1_of_tallest_residual
