module

public import LST.ShortGraph
public import LST.Roots

@[expose] public section

namespace LST
variable {t s i j K n : ℕ} {p z x u : ℝ}

theorem Law.capped (h : Law t p z) (hn : n = t+i+j+1) (hi : eta t i ≤ z)
    {A B : Family n} (hc : Partners t A B) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (he : level p n (i+1) u ≤ μ p A) : μ p B ≤ graph t p z n i j u := by
  subst n
  exact (h.interval rfl hi A B hc u hu hu' he).1

namespace Bias
variable (h : Bias p z (t+s) s)
include h

theorem law : Law t p z := ⟨by have := h.gap;omega,h.pos,h.unit,h.odds⟩

theorem small_eta (hi : i < s) : eta t i ≤ z := by
  have hs : eta t (s-1) ≤ z := by
    have ht : 0 < (t:ℝ) := zero_lt_one.trans h.law.tp
    rw [eta,div_le_iff₀ (by positivity),Nat.cast_sub (by omega : 1 ≤ s)]
    have e := h.lower
    push_cast at *
    linarith
  rcases lt_or_eq_of_le (by omega : i ≤ s-1) with e|e
  · exact (h.law.em e).le.trans hs
  · rwa [e]

theorem big_eta (hi : s ≤ i) : z < eta t i := by
  have hs : z < eta t s := by
    have ht : 0 < (t:ℝ) := zero_lt_one.trans h.law.tp
    rw [eta,lt_div_iff₀ (by positivity)]
    simpa using h.upper
  rcases hi.eq_or_lt with e|e
  · rwa [← e]
  · exact hs.trans (h.law.em e)

theorem at_peak : factor t z s = 1 ∧ ∀ m, total t p z m s = H p m s := by
  cases s with
  | zero => simp [factor,total,raised,atom,H]
  | succ s =>
    have e := h.small_eta (Nat.lt_succ_self s)
    exact ⟨h.law.flat e,fun _ => h.law.flat_total e le_rfl⟩

theorem step_far (hi : i < t+s) :
    raised t p z (t+s+s) (s+i+1) =
    raised t p z (t+s+s) (s+i) * (((↑(t+s):ℝ)-i)/((↑(t+s):ℝ)+i)) / z^2 := by
  have hz := h.zpos
  have ht : 0 < (t:ℝ) := zero_lt_one.trans h.law.tp
  have e := h.right_ratio hi
  rw [raised,raised,factor,gamma,min_eq_left (h.big_eta (by omega : s ≤ s+i)).le,eta]
  push_cast at *
  rw [← add_assoc (t:ℝ) (s:ℝ) (i:ℝ)]
  field_simp
  apply mul_left_cancel₀ hz.ne'
  linear_combination factor t z (s+i)*e

theorem raised_far (hi : i < t+s) :
    raised t p z (t+s+s) (s+i+1) = baseAtom p (t+s) s * Qseq (t+s) i / (z^2)^(i+1) := by
  have hz := h.zpos
  have ht : 0 < (↑(t+s):ℝ) := by exact_mod_cast h.kp
  induction i with
  | zero =>
    rw [h.step_far hi]
    push_cast at ht
    simp [raised,h.at_peak.1,div_self ht.ne',baseAtom,Qseq]
  | succ i ih =>
    rw [h.step_far hi,← Nat.add_assoc s i 1,ih (by omega),Qseq,bRatio,Nat.cast_sub hi.le,
      Nat.cast_succ,← add_assoc (↑(t+s):ℝ) (i:ℝ) 1,pow_succ _ (i+1)]
    ring

theorem total_far (hi : i ≤ t+s) :
    total t p z (t+s+s) (s+i) = V p z (t+s) s i := by
  induction i with
  | zero => rw [Nat.add_zero,h.at_peak.2,V,low_zero]
  | succ i ih => rw [← Nat.add_assoc,total_step,ih (by omega),h.raised_far hi,V]

theorem envelope {A B : Family (t+s+s)} (hc : Partners t A B)
    (hx : p^(t+s+s) ≤ x) (hx' : x ≤ μ p A) : Envelope p z (t+s) s x (μ p B) := by
  intro i hi u hu hu' ex
  have ht := h.law.size
  have hz := h.zpos
  cases i with
  | zero =>
    rw [level_zero] at ex
    have eu : u = 1 := le_antisymm hu' ((mul_le_mul_iff_left₀
      (pow_pos h.pos (t+s+s))).mp (by rw [one_mul,← ex]; exact hx))
    simp only [eu,scale,blend,sub_self,zero_mul,one_mul,zero_add,mul_one,Nat.sub_zero]
    rw [← h.total_far (by omega : s ≤ t+s)]
    exact (hc.symm.size h.pos h.unit (by omega : t+s+s = t+(s+s))).trans (h.law.dominates (by omega))
  | succ i =>
    let d := s-(i+1)
    have hd : d < s := by unfold d;omega
    have hi' := h.small_eta hi
    have he := h.law.capped (by unfold d;omega : t+s+s = t+i+(s+d)+1) hi' hc hu.le hu'
      (ex ▸ hx' : level p (t+s+s) (i+1) u ≤ μ p A)
    have hcp := h.law.cp i (s+d)
    have hcw : param t z i (s+d) ≤ z^2 := by
      rw [param,sq]
      exact mul_le_mul hi' (min_le_left _ _) (h.law.gp _).le hz.le
    have h1 := (arc_compare hcp hcw h.wlt.le hu.le hu').1
    have h2 := h.law.rp (by omega : s+d+1 ≤ t+s+s)
    unfold graph at he
    have hs : scale z u = arcDen (z^2) u := by unfold scale blend arcDen;ring
    have hp := arcDen_pos (pow_pos hz 2) h.wlt.le hu.le
    rw [hs,← le_div_iff₀ hp]
    change μ p B ≤ blend u (z^2*V p z (t+s) s (d+1)) (V p z (t+s) s d) / _
    rw [← h.total_far (by omega : d+1 ≤ t+s),← h.total_far (by omega : d ≤ t+s),
      ← Nat.add_assoc,total_step]
    refine (he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left h1 1) h2.le))).trans_eq ?_
    unfold arc blend; field_simp;unfold arcDen;ring
end Bias

theorem short_blocks : ShortBlocks := by
  intro t s p z h A B an bn ai bi sa sb hc x hx hx' _
  exact h.envelope ⟨an,bn,ai,bi,sa,sb,hc⟩ hx hx'

theorem tail_estimate : TailEstimate := radicals_exist.elim fun r => tail_of_short r short_blocks
end LST
