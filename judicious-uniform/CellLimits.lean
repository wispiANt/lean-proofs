module

public import CellBudget

@[expose] public section

open Set MeasureTheory TwoColours Finset
noncomputable section
namespace AllColours.Bounded

variable {r d u : ℕ} {C : Clock r} {m : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {H : Prices}
    {G : Mesh} {T : Table} {K : ℝ}

theorem Table.joint (h : T.Bounds G K C m d u f H) (ok : T.Accept G K)
    (hm : Mass C m) (hf : Valid f) : JointBound C d u f H K := by
  intro l p p' hl hle hp hl' hp'
  have hp0 : p ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hle,hp⟩
  have hp0' : p' ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hl',hp'⟩
  obtain ⟨i,hi,li⟩ := G.locate (show l ∈ Ioo (0:ℝ) 1 from ⟨hl,hle.trans_lt hp⟩)
  obtain ⟨j,hj,pj⟩ := G.locate hp0
  obtain ⟨t,ht,pt⟩ := G.locate hp0'
  obtain ⟨hK,check⟩ := ok i hi j hj (G.order li pj hle) t ht (G.order li pt hl')
  rw [mul_add]
  refine (add_le_add le_rfl (h.late_le t ht p' hp0' pt)).trans (le_sub_iff_add_le.mp ?_)
  rcases hle.eq_or_lt with rfl|hlt
  · simpa using sub_nonneg.mpr hK
  have pos := sub_pos.mpr (C.corrected_decreasing ⟨hl,hlt.trans hp⟩ hp0 hlt)
  have hc : ContinuousOn (fun v => 2^r * C.h v^(r-1-d)) (Icc l p) :=
    continuousOn_const.mul ((C.hc.mono (Icc_subset_Icc hl.le hp.le)).pow _)
  have hi' : IntegrableOn (charge C d f p) (Icc l p) :=
    IntegrableOn.continuousOn_mul hc ((hf.int _ hp0).mono_set
      (Icc_subset_Icc hl.le le_rfl)) isCompact_Icc
  obtain ⟨hm',eq⟩ := hm.interval hl hlt.le hp
  rw [← mul_div_assoc,div_le_iff₀ pos,← eq,← G.sum_cells li pj hlt.le hi',
    ← G.sum_cells li pj hlt.le hm',mul_sum,mul_sum,← sub_nonpos,← sum_sub_distrib]
  refine le_trans (sum_le_sum ?_) check
  intro k hk
  have kj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_Ico.mp hk).2
  have sub := G.sub hlt.le k
  have hem : mult r d u * (∫ v in Icc (G.cut l p k) (G.cut l p (k+1)), charge C d f p v) ≤
      T.early k j * (∫ v in Icc (G.cut l p k) (G.cut l p (k+1)), m v) := by
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_mono_ae ((hi'.mono_set sub).const_mul _) ((hm'.mono_set sub).const_mul _)
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact h.early_le j hj k kj p hp0 pj v
      ⟨(hl.trans_le (G.inside hlt.le k).1).trans hv.1,hv.2.trans_le (G.inside hlt.le _).2⟩
      (G.cell li pj hk hv)
  apply le_trans (sub_le_sub hem le_rfl)
  rw [← sub_mul]
  exact Table.cell_mass h hm li pj hj ht hl hlt.le hp hk

/-- A row may use the averaged check, or just a pointwise envelope
for those indices where a single cap suffices. -/
inductive Checked (C : Clock r) (m : ℝ → ℝ) (d u : ℕ) (f : ℝ → ℝ → ℝ)
    (H : Prices) (K : ℝ) : Prop where
  | cells (G : Mesh) (T : Table) (h : T.Bounds G K C m d u f H) (ok : T.Accept G K)
  | direct (A S : ℝ) (ha : 0 ≤ A) (tot : A+S ≤ K)
      (early : ∀ p ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo 0 p, mult r d u * charge C d f p v ≤ A*m v)
      (late : ∀ p ∈ Ioo (0:ℝ) 1, mult r d u * C.lateRate (division H d (d+u)) d p ≤ S)

theorem limits {b cap : ℝ} {D : Rates} (hm : Mass C m)
    (reg : ∀ j < r-1, Valid (Large.rate C D b j))
    (nn : ∀ k, 1 ≤ k → k ≤ r-1 → ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ D.late C b k p)
    (budget : ℕ → ℕ → ℝ)
    (checks : ∀ d, 1 ≤ d → d ≤ r-1 → ∀ i ≤ r-1-d,
      Checked C m d i (Large.rate C D b (d+i-1)) (D.late C b) (budget d i))
    (tot : ∀ d, 1 ≤ d → d ≤ r-1 → (∑ i ∈ range (r-1-d+1), budget d i) ≤ cap) :
    ∃ q, Limits C (D.cost C b) (D.late C b) q cap := by
  apply limits_of_joint budget reg nn _ tot
  intro d hd ht i hi
  have hf := reg (d+i-1) (by omega)
  cases checks d hd ht i hi with
  | cells G T h ok => exact Table.joint h ok hm hf
  | direct A S ha lt he hl =>
    intro l p p' h1 h2 h3 h4 h5
    exact (joint_of_pointwise hm hf ha he hl l p p' h1 h2 h3 h4 h5).trans lt

end AllColours.Bounded
