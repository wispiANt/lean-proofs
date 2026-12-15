module

public import BollobasScott.RankFourFull.Assembly
public import BollobasScott.RankFourFull.RowPolys

@[expose] public section

namespace BollobasScott.RankFour.Full.Cert
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {x : ℝ} {b : Bool}
def interval (b : Bool) (x : ℝ) :=
  if b then 63 ≤ 128*x ∧ 128*x < 128 else 0 ≤ 128*x ∧ 128*x < 64

lemma run_sound {f : Bool → P} (i : interval b x) (h : run f = true) : 0 ≤ E x (f b) := by
  rw [run,Bool.and_eq_true] at h
  cases b
  · exact nonneg (by norm_num only [Int.cast_zero,Int.cast_ofNat]; exact i.1) (by norm_num only [Int.cast_zero,Int.cast_ofNat]; exact i.2) h.1
  · exact nonneg (by norm_num only [Int.cast_zero,Int.cast_ofNat]; exact i.1) (by norm_num only [Int.cast_zero,Int.cast_ofNat]; exact i.2) h.2

lemma pass_sound {f : Bool → P} (i : interval b x) (h : pass f = true) : 0 ≤ E x (f b) := by
  rw [pass,Bool.or_eq_true] at h
  rcases h with p|p
  · exact run_sound i p
  simp only [splitRun,Bool.and_eq_true] at p
  cases b
  · by_cases t : 128*x < 32
    · exact nonneg (by norm_num only [Int.cast_zero,Int.cast_ofNat]; exact i.1) (by norm_num; exact t) p.1.1.1
    exact nonneg (by norm_num; exact not_lt.mp t) (by norm_num only [Int.cast_zero,Int.cast_ofNat]; exact i.2) p.1.1.2
  · by_cases t : 128*x < 95
    · exact nonneg (by norm_num only [Int.cast_zero,Int.cast_ofNat]; exact i.1) (by norm_num; exact t) p.1.2
    exact nonneg (by norm_num; exact not_lt.mp t) (by norm_num only [Int.cast_zero,Int.cast_ofNat]; exact i.2) p.2

@[simp] lemma EU (x : ℝ) : E x U = tilt x := by
  norm_num [U,tilt]
  ring
@[simp] lemma ER (x : ℝ) : E x R = slow x := by norm_num [R,slow]
@[simp] lemma EF₀ (x : ℝ) : E x F₀ = fastPoly x := by norm_num [F₀,fastPoly]
lemma tilt_pos (hx : |x| < 1) : 0 < 1+tilt x := by
  linarith [(abs_le.mp (tilt_bound hx.le)).1]

lemma slow_pos (hx : |x| < 1) : 0 < 1-slow x := by
  have id := price_slow hx
  have := price_pos hx
  exact pos_of_mul_pos_right (id.symm ▸ tilt_pos hx : 0 < price x * (1-slow x)) this.le

lemma Dpos (hx : |x| < 1) : 0 < E x D := by
  have a := slow_pos (x := -x) (by rwa [abs_neg])
  rw [slow_neg] at a
  rw [D,ES,EK,Int.cast_one,EP,ER]
  linarith only [mul_pos (slow_pos hx) a]

theorem branch (p : 0 ≤ x) (hx : |x| < 1) :
    ∃ b, interval b x ∧ 0 < E x (den b) ∧ E x (num b) = E x (den b)*fast x := by
  have a : (1+tilt x)*fastRatio x = tilt x + slow x := by
    rw [fastRatio,mul_sub,mul_div_cancel₀ _ (tilt_pos hx).ne']
    ring
  have eq : E x left = (1+tilt x)*(fastPoly x-fastRatio x) := by
    norm_num [left]
    linarith only [a]
  have lo : fastRatio x ≤ fastPoly x → 128*x < 64 →
      interval false x ∧ 0 < E x (den false) ∧ E x (num false) = E x (den false) * fast x := by
    intro h l
    refine ⟨⟨by linarith,l⟩,by norm_num [den],?_⟩
    simp [num,den,fast,p,max_eq_left h]
  have hi : fastPoly x ≤ fastRatio x → 63 ≤ 128*x →
      interval true x ∧ 0 < E x (den true) ∧ E x (num true) = E x (den true)*fast x := by
    intro h l
    refine ⟨⟨l,by linarith [(abs_lt.mp hx).2]⟩,?_,?_⟩
    · simpa [den] using tilt_pos hx
    · simpa [num,den,fast,p,max_eq_right h] using a.symm
  by_cases t : 128*x < 63
  · have e := nonneg (x := x) (by norm_num; linarith) (by norm_num; exact t) left_ok
    rw [eq] at e
    exact ⟨false,lo (sub_nonneg.mp (nonneg_of_mul_nonneg_right e (tilt_pos hx))) (by linarith)⟩
  by_cases l : 128*x < 64
  · rcases le_total (fastPoly x) (fastRatio x) with h|h
    · exact ⟨true,hi h (not_lt.mp t)⟩
    exact ⟨false,lo h l⟩
  have e := nonneg (x := x) (by norm_num; linarith)
    (by norm_num; linarith [(abs_lt.mp hx).2]) right_ok
  rw [EN,eq,neg_nonneg] at e
  exact ⟨true,hi (sub_nonpos.mp (nonpos_of_mul_nonpos_right e (tilt_pos hx))) (not_lt.mp t)⟩

end
end BollobasScott.RankFour.Full.Cert
