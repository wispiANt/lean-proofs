module

public import Fusible.OneStep
public import Fusible.Merged

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.Freeze
open GapA2 Cell EnxLimit
noncomputable section

/-- Test inputs, independent of attainment or of the height of the parent. -/
structure Input (P v F g : ℚ) (n : ℕ) : Prop where
  lim : Limit P
  band : 2 < v ∧ v < 9/4 ∧ v ≠ 33/16 ∧ v ≠ 17/8
  iv : InIv v (S v) P n
  upper : InIv v (S v) ((g + S F + 1)/2) n
  split : Split P F g
  legal : |S F - g| < 1
  sg : IsSucc g
  coarse : hmax g < hmax (S F)
  high : Z v ≤ F ∧ Z v ≤ g
  mixed : (S F < 3 ∧ 3 ≤ g) ∨ (g < 3 ∧ 3 ≤ F)

abbrev ref (P v : ℚ) (n : ℕ) := partner v (S v) P n
abbrev fusion (x F : ℚ) := (x + F + 1)/2

/-- Finite mate and predecessor frame, using the normalized count implementation of the digit test. -/
def EarlierMate (v r F g : ℚ) : Prop := ∃ x V i, IsFusible x ∧ F-1 < x ∧ x < g ∧
  IsFusible V ∧ Splits.sj V i = v ∧ fusion x F < V+1 ∧
  (¬ IsSucc V ∨ V+1-2*gapOf V ≤ fusion x F) ∧
  ∀ k : ℤ, 0 < cnt (Edef v r) k - i → cnt (Edef v r) k - i + 1 ≤ cnt (Edef V (fusion x F)) (k-1)

/-- Stop above the barrier, including at index zero. No step below the barrier is available. -/
inductive Above (F : ℚ) : ℚ → ℕ → ℚ → Prop
  | stop {t} : F ≤ t → Above F t 0 t
  | step {t j z} : F ≤ t → Above F (T t) j z → Above F t (j+1) z

def RecordAbove (r F : ℚ) : Prop := ∃ j z d, Above F r j z ∧
  (∀ m, EnxLimit.Grid z m → d ≤ m) ∧ hmax F < j+d

def LargeTransfer : Prop := ∀ P v F g n, Input P v F g n → IH P → 3 ≤ F → EarlierMate v (ref P v n) F g

def SmallTransfer : Prop := ∀ P v F g n, Input P v F g n → IH P → F < 3 → RecordAbove (ref P v n) F

theorem price {F t z P : ℚ} {j : ℕ} (path : Above F t j z) (hf : 1 ≤ F) (ih : IH P)
    (ht : IsFusible t) (lt : t < P) : IsFusible z ∧ hmax t = j+hmax z := by
  induction path with
  | stop => exact ⟨ht, by simp⟩
  | step lo _ rec =>
    have t1 := hf.trans lo
    have hh := ih _ ht lt _ _ _ (strip_spec t1)
    change IsFusible (T _) ∧ hmax _ = hmax (T _) + 1 at hh
    obtain ⟨fz, e⟩ := rec hh.1 ((T_lt t1).trans lt)
    exact ⟨fz, by omega⟩

theorem pays {P v F g : ℚ} {n} (h : Input P v F g n) (ih : IH P)
    (cert : EarlierMate v (ref P v n) F g ∨ RecordAbove (ref P v n) F) : hmax F+1 < hmax P := by
  let r := ref P v n
  have hr : IsFusible r := membership h.lim.1 h.iv ih
  have ⟨_, _, _, wr, rp⟩ := descent_value h.iv
  have ⟨leg, eq⟩ := Theorem6.window_fusion (v := v) (q := P) (n := n)
    (by simpa [Theorem6.edge, S, sub_self, add_sub_cancel_left] using h.iv.2.2.2.2.1)
    (by simpa [Theorem6.edge, S, sub_self, add_sub_cancel_left] using h.iv.2.2.2.2.2)
  have cap := (Splits.fuse_lb (Splits.sj_fus h.iv.1 (n+1)).1 hr leg eq.symm).2.2
  change hmax r+1 ≤ hmax P at cap
  suffices hmax F < hmax r by omega
  rcases cert with ⟨x,V,i,xf,xlo,xhi,Vf,vi,top,adm,cntTest⟩ | ⟨j,z,d,path,grid,record⟩
  · have vg : |F-g| < 1 := h.split.valid
    have xl : |x-F| < 1 := by rw [abs_lt] at *; constructor <;> linarith
    have wf := Splits.fuse_lb xf h.split.left xl (v := fusion x F) rfl
    have wp : fusion x F < P := by dsimp [fusion]; linarith [h.split.value]
    obtain ⟨t, ft, wt, tp, eqh, ct⟩ := RunWords.succ_chain ih Vf i r hr rp (vi.symm ▸ wr)
    rw [vi] at ct
    have word : Pw (Edef V (fusion x F)) (Edef V t) := by
      intro k hk; rw [ct] at hk ⊢; exact cntTest k hk
    have mon := MonP.main ih V Vf _ _ wf.1 ft wt top adm wp tp word
    omega
  · have f1 : 1 ≤ F := by linarith [h.high.1, h.band.1, gapOf_pos v]
    obtain ⟨fz, e⟩ := price path f1 ih hr rp
    have hd := grid _ (Splits.gridF fz le_rfl)
    change hmax r = j+hmax z at e
    omega

/-- Roll the odd child back; the lower split itself certifies that its mate is strictly coarser. -/
theorem normalize {P v a b : ℚ} {n} (row : PairedHigh P v a b n)
    (band : 2 < v ∧ v < 9/4 ∧ v ≠ 33/16 ∧ v ≠ 17/8) (a3 : a < 3) (b3 : 3 ≤ b) :
    ∃ F g, Input P v F g n ∧ hmax F+1 = hmax P := by
  have hv := row.window.1
  have lo : Theorem6.edge v n ≤ S P := by
    simpa [Theorem6.edge, S, add_sub_cancel_left] using row.window.2.2.2.2.1
  have hi : S P < Theorem6.edge v (n+1) := by
    simpa [Theorem6.edge, S, add_sub_cancel_left] using row.window.2.2.2.2.2
  have piv := Theorem6.iv_of_edges hv (Theorem6.limit_le_pred (Theorem6.edge_limit hv (by linarith [band.1]) n) row.pred.1 lo)
    ((show P < S P by linarith [gapOf_pos P]).trans hi)
  have za := row.high
  have zb := za.trans row.ordered
  have sp := row.split
  have sP : IsSucc (S P) := ⟨P,row.pred.1,rfl⟩
  have succOf {f g : ℚ} (s : Split (S P) f g) (zf : Z v ≤ f) : IsSucc f := by
    by_contra no
    exact (s.value ▸ R2.limit_fuse_ns s.left (by linarith [band.1, gapOf_pos v]) no s.right s.valid) sP
  have sa := succOf sp za
  have sb := succOf sp.swap zb
  have hp : hmax (S P) = hmax P+1 := hmax_succ row.pred.1
  have bounds := (Splits.fuse_lb sp.left sp.right sp.valid sp.value.symm).2
  have tall : hmax a = hmax P ∨ hmax b = hmax P := by
    by_contra! small
    have apos := SE1.hmax_pos sp.left (by linarith [band.1, gapOf_pos v] : 0 < a)
    have gg := gFuse (Splits.gridF sp.left (m := hmax P-1) (by omega))
      (Splits.gridF sp.right (m := hmax P-1) (by omega))
    rw [sp.value, show hmax P-1+1=hmax P by omega] at gg
    exact RunLow32.not_succ_of_grid hp gg sP
  obtain ⟨f,g,s,sf,sg,zf,zg,hh,mix⟩ : ∃ f g, Split (S P) f g ∧ IsSucc f ∧ IsSucc g ∧ Z v ≤ f ∧ Z v ≤ g ∧
      hmax f = hmax P ∧ ((f < 3 ∧ 3 ≤ g) ∨ (g < 3 ∧ 3 ≤ f)) := by
    rcases tall with h|h
    · exact ⟨a,b,sp,sa,sb,za,zb,h,Or.inl ⟨a3,b3⟩⟩
    · exact ⟨b,a,sp.swap,sb,sa,zb,za,h,Or.inr ⟨a3,b3⟩⟩
  obtain ⟨F,hF,eq⟩ := sf
  have ef : f = S F := eq
  subst f
  have FH : hmax F+1 = hmax P := (hmax_succ hF).symm.trans hh
  have delta := SE1.gap_two (y := P) (z := F) FH
  have lower := Theorem6.limit_le_pred (SE1.runlim_ns hv) hF zf
  have val : (F+g+1)/2 = P := by have := s.value; dsimp only [S] at this; linarith
  have top : P < Z v+1 := by
    have e := hi
    unfold Theorem6.edge at e
    linarith [gapOf_pos P, gapOf_pos v, div_pos (gapOf_pos v) (show (0:ℚ)<2^(n+1) by positivity)]
  have legal : |F-g| < 1 := by rw [abs_lt]; constructor <;> linarith
  have gh := (Splits.fuse_lb hF s.right legal val.symm).2.2
  have up : (g + S F + 1)/2 = S P := by linarith [s.value]
  have sfh : hmax (S F) = hmax P := (hmax_succ hF).trans FH
  refine ⟨F,g,⟨row.pred,band,piv,up.symm ▸ row.window,⟨hF,s.right,legal,val⟩,s.valid,sg,by rw [sfh]; omega,⟨lower,zg⟩,?_⟩,FH⟩
  rcases mix with m|m
  · exact Or.inl m
  · exact Or.inr ⟨m.1,Theorem6.limit_le_pred Band.three_limit hF m.2⟩

theorem strictStar_of_freeze (large : LargeTransfer) (small : SmallTransfer) : Band.StrictStarBand := by
  intro P v a b n row v2 v9 v33 v17 a3 b3 ih
  obtain ⟨F,g,input,tall⟩ := normalize row ⟨v2,v9,v33,v17⟩ a3 b3
  have good : IH P := fun t ft lt => (ih t ft lt).1
  have h := pays input good (lt_or_ge F 3 |>.elim (fun lt => Or.inr (small _ _ _ _ _ input good lt))
    (fun ge => Or.inl (large _ _ _ _ _ input good ge)))
  omega

#print axioms strictStar_of_freeze
end
end FusibleNumber.TheoremC.HeightBridge.Freeze
