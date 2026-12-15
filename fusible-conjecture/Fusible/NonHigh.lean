module

public import Fusible.TheoremC

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell
noncomputable section

-- Height slice of TheoremC.
theorem frameHeight {q f : ℚ} (hq : IsFusible q) (ih : IH q) (h : 2 ≤ q)
    (hf : IsFusible f) (fl : f < q) {closed : Bool} (pass : FrameTest closed q f) : hmax f ≤ hmax (T q) := by
  have hr : IsFusible (T q) := membership hq (strip_spec (by linarith : 1 ≤ q)) ih
  have lt := T_lt (by linarith : 1 ≤ q)
  obtain ⟨i,hi,cert⟩ := pass
  obtain ⟨hρ,ρlt,_,ρh⟩ := orbit_bounds ih i hr lt hi
  have hF : IsFusible (frame q i) := by
    cases i with
    | zero => exact (base_spec (by linarith : 1 ≤ q)).1
    | succ j =>
      obtain ⟨_,_,ds,_⟩ := orbit_bounds ih j hr lt (by omega)
      have h2 : 2 ≤ orbit j (T q) := by
        by_contra! term
        rw [depth_low term] at ds; omega
      exact (base_spec (by linarith : 1 ≤ orbit j (T q))).1
  rcases cert with eq | ⟨hw,ft,adm,pw⟩
  · rw [eq]; exact Nat.le.intro ρh
  · have ad : ¬ IsSucc (frame q i) ∨ frame q i+1-2*gapOf (frame q i) ≤ f := by
      rcases adm with ns|lo
      · exact Or.inl ns
      · apply Or.inr
        cases closed with
        | true => exact lo
        | false => exact le_of_lt lo
    have hh := MonP.main ih _ hF f _ hf hρ hw ft ad fl ρlt pw
    exact hh.trans (Nat.le.intro ρh)

/-- Step 5: the word certificate at the limit anchor `x-H`. -/
theorem limitRunFrameHeight {q a b : ℚ} (hq : IsFusible q) (ih : IH q) (h : 9/4 ≤ q)
    (s : Split q a b) (j : ℕ) (ha : a = Splits.sj (base q) j)
    (ns : ¬ IsSucc (base q))
    (low : b < base q+1-1/2^(hmax (base q)+(idx q+1))) : Pass q b := by
  let x := base q
  let n := idx q+1
  let k := hmax x+n
  let r := T q
  let Y := x-1/2^k
  have bs := base_spec (by linarith : 1 ≤ q)
  have iv := strip_spec (by linarith : 1 ≤ q)
  have hr : IsFusible (T q) := membership hq iv ih
  have ru := T_lt (by linarith : 1 ≤ q)
  have wr : InW x r := (descent_value iv).2.2.2.1
  have setg : Splits.Setting x n r := (Splits.setting_of_iniv iv hr).1
  have sum : a+b = Splits.sj x n+r := Splits.split_of_eq iv hr s.value
  have eqb := Splits.b_eq ha sum
  rw [← Splits.pw_add,← Splits.pw_add] at eqb
  have hn : 1 ≤ n := Nat.succ_pos _
  have half : IsFusible (1/2:ℚ) := by convert (one_sub (n := 1)) using 1; norm_num
  have one25 : IsFusible (5/4:ℚ) := by convert IsFusible.fuse 1 (1/2) R2.one_fus half (by norm_num) using 1; norm_num
  have xlo : 5/4 ≤ x := bs.2.2 _ one25 (by linarith)
  have gx := Splits.gridF bs.1 (show hmax x ≤ k by dsimp [k]; omega)
  have tick := EnxLimit.gStep (EnxLimit.gOne k) gx (show 1<x by linarith)
  have Y1 : 1 ≤ Y := by dsimp only [Y]; linarith
  have yf : IsFusible Y := EnxLimit.limit_sub_grid bs.1 (by linarith) ns gx
  obtain ⟨i,t,A,c,hi,hA,cs⟩ := Anchor.reach bs.1 ns (Splits.gridF bs.1 (show hmax x ≤ k by dsimp [k];omega))
    yf (show 0<Y by linarith) setg.hrlo wr
  obtain ⟨_,id,rt,fy⟩ := Anchor.prefixInfo c ih bs.1 hr ru Y1
  have win := (c.exact ih bs.1 hr wr ru).2.2.1
  change InW Y t at win
  have bt : b < Y+1 := by dsimp only [Y,k,n,x]; linarith
  have pos : 0 < Y+1-b := by linarith
  have eq : Y+1-b+(2:ℚ)^(-((hmax x+j:ℕ):ℤ)) = x+1-r := by
    rw [zpow_neg,zpow_natCast,← one_div]; dsimp only [Y,k]; rw [eqb]; ring
  have pw := Anchor.word cs hi hA pos eq
  refine ⟨i,id,Or.inr ?_⟩
  change Anchor.lastFrame x r i = Y at fy
  change orbit i r = t at rt
  rw [show frame q i = Y from fy,show orbit i (T q) = t from rt]
  refine ⟨win,bt,?_,pw⟩
  by_cases nc : RunWords.CondC x n
  · obtain ⟨hg,hh⟩ := nc
    let G := x-2/2^k
    change hmax G+1=k at hh
    have eG : gapOf G=1/2^k := by rw [gapOf,hh]
    have eY : Y=G+gapOf G := by rw [eG]; dsimp [Y,G]; ring
    have hY : hmax Y=k := by rw [eY]; exact (hmax_succ hg).trans hh
    have gY := Splits.two_gap Y; rw [hY] at gY
    right; change Y+1-2*gapOf Y<b
    have lo := setg.hrlo
    have pp : (0:ℚ)<1/2^(hmax x+j) := by positivity
    dsimp only [Y,k] at *; linarith
  · exact Or.inl (Anchor.anchorLimit bs.1 (by linarith) ns hn nc).2

open Splits (Setting sj) in
theorem nonHighBounds {q a b : ℚ} (hq : IsFusible q) (ih : IH q) (h : 21/8 ≤ q)
    (s : Split q a b) (nh : a < z q) : hmax a ≤ hmax (T q) ∧ hmax b ≤ hmax (T q) := by
  have iv := strip_spec (by linarith : 1 ≤ q)
  have hr : IsFusible (T q) := membership hq iv ih
  obtain ⟨hs,he⟩ := Splits.setting_of_iniv iv hr
  change uOf (base q) (idx q+1) (T q) = q at he
  change Setting (base q) (idx q+1) (T q) at hs
  have ih' : IH (uOf (base q) (idx q+1) (T q)) := by rw [he]; exact ih
  have sum : a+b = sj (base q) (idx q+1) + T q := Splits.split_of_eq iv hr s.value
  by_cases reg : IsSucc (base q) ∨ RunWords.CondC (base q) (idx q+1)
  · exact RunWords.nonHigh_closed hs ih' reg s.left s.right s.valid sum nh
  push Not at reg
  rcases Splits.split_cases hs s.left s.valid sum with high|⟨j,jp,ha⟩
  · exact False.elim ((not_le_of_gt nh) high)
  have sum' := sum; rw [ha] at sum'
  rcases lt_trichotomy j (idx q+1) with early|can|late
  · rw [ha]; exact Splits.classA hs ih' jp early s.right sum'
  · rw [can] at ha sum'; have br : b = T q := by change _ + b = _ + T q at sum'; linarith
    rw [ha,br]; exact ⟨Splits.can_height hs,le_rfl⟩
  · by_cases inside : base q+1-1/2^(hmax (base q)+(idx q+1)) ≤ b
    · rw [ha]; exact RunWords.runJ_closed hs ih' late s.right (ha ▸ s.valid) sum' inside
    by_cases bot : T q = base q+1-1/2^(hmax (base q)+(idx q+1))
    · have pos := (base_spec (by linarith : 1 ≤ q)).2.2 _ R2.one_fus (show (1:ℚ) ≤ q-1 by linarith)
      obtain ⟨hb,hl⟩ := Splits.theoremE hs bot (by linarith) reg.1 late s.right sum'
      rw [ha]; omega
    by_cases rs : IsSucc (T q)
    · exact Splits.succ_r_bound hs ih' rs bot s.left s.right s.valid sum
    have pass := limitRunFrameHeight hq ih (by linarith) s j ha reg.1 (lt_of_not_ge inside)
    have hb := frameHeight hq ih (by linarith) s.right (s.operand (Or.inr rfl)).2 pass
    have lesser := Splits.run_a_side hs (Or.inl rs) late s.right sum'
    rw [ha]; rcases lesser with hl|hl <;> exact ⟨by omega,hb⟩

#print axioms nonHighBounds
end
end FusibleNumber.TheoremC.HeightBridge
