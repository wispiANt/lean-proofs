module

public import CutSlope

@[expose] public section

open Real Set TwoColours
noncomputable section
namespace AllColours.Bounded.Data
variable {r : ℕ} {a b d w : ℝ} (P : Data r a b d w)
include P

theorem cut_four (hr : 34 ≤ r) (hd : a-b/r ≤ d) :
    a/b ≤ (a/b-1)*y P.clock a (a-4*b/r) := by
  let x := a-4*b/r
  let W := (b/(1-d))^r
  have ha := P.ha
  have hb := P.hb
  have hq := sub_pos.mpr P.di.2
  have hr0 := P.rank_pos
  have hr1 : (34:ℝ) ≤ r := by exact_mod_cast hr
  have h0 : 4*b/r < a := (div_lt_iff₀ hr0).mpr (by nlinarith [P.sum,P.toSplit.floor])
  have hx : 0 < x := sub_pos.mpr h0
  have hd' := (le_div_iff₀ hr0).mp (show a-d ≤ b/r by linarith)
  have he : x < d := by
    unfold x
    rw [sub_lt_comm,lt_div_iff₀ hr0]
    linarith
  have hp : x ∈ Ioo (0:ℝ) 1 := ⟨hx,he.trans P.di.2⟩
  have hw : W ∈ Ioc (0:ℝ) 1 := ⟨pow_pos (div_pos hb hq) _,
    pow_le_one₀ (div_pos hb hq).le ((div_le_one hq).mpr (by linarith [P.sum,P.da]))⟩
  have h1 : 8/3 ≤ r*(d-x)/(1-d) := by
    have h2 : r*(d-x) = r*(d-a)+4*b := by unfold x; field_simp; ring
    rw [h2,le_div_iff₀ hq]
    nlinarith [P.sum,P.da]
  have ht := div_pos ha hb
  have hn : 0 < W+a/b-1 := by linarith [hw.1,P.lo]
  have hh : rate0 r a b d*(d-x) = r*(d-x)/(1-d)*(W/(W+a/b-1)) := by
    change r*(W/((W+a/b-1)/(a/b)))/(a/b)/(1-d)*(d-x) = _
    field_simp
  have h3 := grow P.lo hw h1
  rw [← hh] at h3
  change a/b ≤ (a/b-1)*y P.clock a x
  rw [P.y_eq hp,← mul_div_assoc,le_div_iff₀ (P.wpos hp)]
  apply (mul_le_mul_of_nonneg_left (P.tangent_weight hx he) ht.le).trans
  change a/b*(a^r*((W+a/b-1)/(a/b))/_) ≤ _
  rw [← mul_div_assoc,mul_left_comm,mul_div_cancel₀ _ ht.ne',div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h3 (pow_nonneg ha.le r)]

theorem middle_tail (hr : 34 ≤ r) (hr' : r ≤ 1023) (hd : a-b/r ≤ d)
    (hw : r*w ≤ 2*b) : P.SmallTail (Large.price P.clock) :=
  P.active_entropy hr hr' hd hw (P.cut_four hr hd)

end AllColours.Bounded.Data
