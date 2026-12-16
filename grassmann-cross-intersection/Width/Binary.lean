module

public import Width.Compare
public import Width.Cost

@[expose] public section

/-! The binary triple. In the upper branch the short chord itself
gives the product floor, using the lower bound on the pivot. -/
noncomputable section
open Real Finset FT
namespace Width

private lemma log_test {a b : ℝ} (i j : ℕ) (ha : 0 < a) (_hb : 0 < b)
    (h : a^i < b^j) : i*log a < j*log b := by
  rw [← log_pow,← log_pow]
  exact log_lt_log (by positivity) h

set_option maxRecDepth 4000 in
lemma binary {ι : Type} {I : Finset ι} {x : ℝ} {w : ι → ℝ}
    (H : Data I 2 2 6 x w) (hm : I.card = 2) :
    Witness I (mass 2 2 6 x) (1/5) (fun i => mass 2 2 6 (w i)) (1/20) := by
  let D := mass 2 2 6
  let a : ℝ := 5/21
  let b : ℝ := 35/651
  let c : ℝ := 1/93
  have e (k : ℕ) : D k = ((2:ℝ)^k-1)/63 * ((2:ℝ)^k-2)/62 := by
    unfold D
    have h := mass_nat (by norm_num : (1:ℝ) < 2) (by norm_num : 2 ≤ 6) k
    norm_num [prod_range_succ] at h
    rw [h]; ring
  have ha : D (6-1) = a := by norm_num [a,show D 5 = a by simpa [a] using (by
    have h := e 5; norm_num at h; exact h : D 5 = 5/21)]
  have hb : D 4 = b := by have h := e 4; norm_num [b] at h ⊢; exact h
  have hc : D 3 = c := by have h := e 3; norm_num [c] at h ⊢; exact h
  have pa : 0 < a := by norm_num [a]
  have pb : 0 < b := by norm_num [b]
  have pc : 0 < c := by norm_num [c]
  unfold D at ha hb hc
  have hn : ((2:ℕ):ℝ) ≤ 6 := by norm_num
  have hx : 3 ≤ x := by have h := H.low; norm_num [hm] at h; exact h
  have hs : 0 < D x := mass_pos H.hq hn H.hx
  have hsa : D x < a := (mass_mono H.hq H.hd hn H.hx H.small).trans_eq ha
  have hd i (hi : i ∈ I) : D x ≤ D (w i) ∧ D (w i) ≤ 1 := by
    constructor
    · rcases (H.least i hi).eq_or_lt with e'|e'
      · rw [e']
      · exact (mass_mono H.hq H.hd hn H.hx e').le
    · rcases (H.high i hi).eq_or_lt with e'|e'
      · rw [e']; exact H.top.le
      · exact (mass_mono H.hq H.hd hn (H.hx.trans (H.least i hi)) e').le.trans_eq H.top
  have he : 1/5 = a*(1-loss a (1/20) 1) := by norm_num [a,loss]
  have hm' : (I.card:ℝ) = 2 := by exact_mod_cast hm
  have h1 : 0 < (I.card:ℝ) := by linarith
  have ha' : a < 1 := by norm_num [a]
  rcases le_total x 4 with h|h
  · have hh : D x ≤ b := by
      rcases h.eq_or_lt with rfl|hh
      · exact hb.le
      · exact (mass_mono H.hq H.hd hn H.hx hh).le.trans_eq hb
    let v : ℝ := 231/100
    have hv : 0 < v := by norm_num [v]
    have cap : Cap I.card a (1/20) (D x) (1/6) v := by
      rw [hm']
      refine ⟨by norm_num [v],by norm_num [a,v],by norm_num [a,v],
        by norm_num [gain,loss,a,v],Or.inr ⟨?_,?_⟩⟩
      · rw [le_div_iff₀ hs]
        unfold a b v at *
        linarith
      · have g := log_test 12 5 (by norm_num [gain,loss,a,v] : (0:ℝ) < (gain a (1/20) v)⁻¹)
          (div_pos pa pb) (by norm_num [gain,loss,a,b,v])
        rw [log_inv] at g
        push_cast at g
        linarith only [g,log_le_log (div_pos pa pb) (div_le_div_of_nonneg_left pa.le hs hh)]
    apply witness pa ha' (by norm_num) (by norm_num) he h1 hs hsa hd (by norm_num) cap
    · have l := H.long
      rw [hm',show (6:ℝ)-(2+1)=3 by norm_num,hc] at l
      have t := log_le_log (by positivity : 0 < (a/v)^2)
        (by norm_num [a,v,c] : (a/v)^2 ≤ c)
      rw [log_pow,log_div pa.ne' hv.ne'] at t
      push_cast at t
      exact t.trans l
    · have hsh := H.short (c := 3) (by norm_num) (by norm_num) hx
        (by norm_num : (0:ℝ) < 1/6) (by norm_num) (by
          rw [hm',ha,hc]
          have g := log_test 11 24 (div_pos pa pc) (inv_pos.mpr pa) (by norm_num [a,c])
          rw [log_div pa.ne' pc.ne',log_inv] at g
          push_cast at g
          linarith)
      rw [ha] at hsh
      exact hsh
  · let v : ℝ := 437/200
    have hv : 0 < v := by norm_num [v]
    have cap : Cap I.card a (1/20) (D x) (1/12) v := by
      rw [hm']
      refine ⟨by norm_num [v],by norm_num [a,v],by norm_num [a,v],
        by norm_num [gain,loss,a,v],Or.inl ?_⟩
      have g := log_test 24 11 (show 0 < (gain a (1/20) v)⁻¹ by norm_num [gain,loss,a,v])
        hv (by norm_num [gain,loss,a,v])
      rw [log_inv] at g
      push_cast at g
      linarith
    have hsh := H.short (c := 4) (by norm_num) (by norm_num) h
      (by norm_num : (0:ℝ) < 1/12) (by norm_num) (by
        rw [hm',ha,hb]
        have g := log_test 23 24 (div_pos pa pb) (inv_pos.mpr pa) (by norm_num [a,b])
        rw [log_div pa.ne' pb.ne',log_inv] at g
        push_cast at g
        apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 12)
        convert g.le using 1 <;> ring)
    rw [ha] at hsh
    refine witness pa ha' (by norm_num) (by norm_num) he h1 hs hsa hd (by norm_num) cap ?_ hsh
    have hh : b ≤ D x := by
      rcases h.eq_or_lt with rfl|hh
      · exact hb.ge
      · exact hb.ge.trans (mass_mono H.hq H.hd hn (by norm_num) hh).le
    have g := log_lt_log (show 0 < (a/v)^24 by positivity)
      (show (a/v)^24 < a^35*b by norm_num [a,b,v])
    rw [log_mul (by positivity) pb.ne',log_pow,log_pow,log_div pa.ne' hv.ne'] at g
    push_cast at g
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hm'] at hsh
    linarith only [hsh,g,log_le_log pb hh]

end Width
