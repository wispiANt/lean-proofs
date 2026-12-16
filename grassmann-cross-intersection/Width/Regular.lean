module

public import Width.Compare
public import Width.Cost
public import FT.NumericMain

@[expose] public section

noncomputable section
open Real Finset FT FT.Numeric
namespace Width
variable {m n d : ℕ} {q X a l s : ℝ}

private lemma log_growth (hm : 2 ≤ m) (hx : 8 ≤ X)
    (hg : (4:ℝ)^(m-1) ≤ X) :
    (↑m+2 : ℝ)^2 ≤ 2*X ∧ 12*m*log (3/2) < 5*log (5*X/4) := by
  rcases hm.eq_or_lt with h|h
  · subst m
    have e := log_lt_log (by norm_num : (0:ℝ) < (3/2)^24)
      (by norm_num : (3/2:ℝ)^24 < 10^5)
    rw [log_pow,log_pow] at e
    norm_num at e ⊢
    constructor
    · linarith
    · linarith [log_le_log (by norm_num : (0:ℝ) < 10)
        (by linarith : 10 ≤ 5*X/4)]
  have aux (k : ℕ) (hk : 3 ≤ k) :
      (↑k+2 : ℝ)^2 ≤ 2*4^(k-1) ∧
      12*k*log (3/2) < 5*log (5*4^(k-1)/4) := by
    induction k, hk using Nat.le_induction with
    | base =>
      have e := log_lt_log (by norm_num : (0:ℝ) < (3/2)^36)
        (by norm_num : (3/2:ℝ)^36 < 20^5)
      rw [log_pow,log_pow] at e
      norm_num at e ⊢
      linarith
    | succ k hk ih =>
      rw [show k+1-1 = k-1+1 by omega,pow_succ (4:ℝ) (k-1),Nat.cast_succ,
        show (5:ℝ)*(4^(k-1)*4)/4 = (5*4^(k-1)/4)*4 by ring,
        log_mul (by positivity) (by norm_num)]
      have e := log_lt_log (by norm_num : (0:ℝ) < (3/2)^12)
        (by norm_num : (3/2:ℝ)^12 < 4^5)
      rw [log_pow,log_pow] at e
      push_cast at e
      constructor
      · nlinarith [ih.1,show (0:ℝ) ≤ k by positivity]
      · linarith [ih.2]
  obtain ⟨h1,h2⟩ := aux m h
  have he := log_le_log (by positivity : (0:ℝ) < 5*4^(m-1)/4) (by linarith : 5*4^(m-1)/4 ≤ 5*X/4)
  exact ⟨by linarith,by linarith⟩

lemma regular_cap (hm : 2 ≤ m) (hx : 8 ≤ X) (hg : (4:ℝ)^(m-1) ≤ X)
    (ha : 0 < a) (hl : 0 < l) (hb : 0 < loss a l 1)
    (hr : loss a l 1 * (X-1) < (1-loss a l 1)*(1-a)) (ha' : a < 1) :
    Cap m a l s (1/6) (√(5*X/4)) := by
  let v := √(5*X/4)
  have hv : 1 < v := by simpa [v] using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by linarith : 1 < 5*X/4)
  have hv' : v^2 = 5*X/4 := sq_sqrt (by linarith)
  have hvp : 0 < v := by linarith
  have hxp : 0 < X-1 := by linarith
  have hb' : 0 < 1-loss a l 1 := pos_of_mul_pos_left ((mul_pos hb hxp).trans hr) (by linarith)
  have hl' : l/a * (X-1) < 1-loss a l 1 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1-a by linarith)
    convert hr using 1
    unfold loss; field_simp
  have hh : l*(v/a)*(X-1) < v := by
    simp only [div_eq_mul_inv] at hl' ⊢
    linarith only [mul_lt_mul_of_pos_right hl' hvp,mul_pos hb hvp]
  obtain ⟨hg1,hg2⟩ := log_growth hm hx hg
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hr' : (↑m+2)*v ≤ 2*(X-1) := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [mul_pow,hv']
    nlinarith [mul_le_mul_of_nonneg_right hg1 (show 0 ≤ X by linarith),
      mul_nonneg (show 0 ≤ X-8 by linarith) (show 0 ≤ X by linarith)]
  have hG : 2/3 < gain a l v := by
    rw [gain,lt_div_iff₀ hb']
    have h3 : 3*(v-1) < X-1 := by
      nlinarith [sq_nonneg (X-8)]
    have h4 := mul_lt_mul_of_pos_left h3 (div_pos hl ha)
    unfold loss at *
    simp only [div_eq_mul_inv] at h4 hl' ⊢
    linarith only [h4,hl']
  refine ⟨hv,?_,?_,by linarith,Or.inl ?_⟩
  · apply lt_of_mul_lt_mul_right _ hxp.le
    nlinarith
  · apply le_of_mul_le_mul_right _ hxp
    linarith only [mul_lt_mul_of_pos_left hh (show 0 < (m:ℝ)+2 by linarith),hr']
  · rw [← hv',log_pow] at hg2
    push_cast at hg2
    have he := log_lt_log (by norm_num : (0:ℝ)<2/3) hG
    rw [show (2:ℝ)/3 = (3/2:ℝ)⁻¹ by norm_num,log_inv] at he
    change -(1-1/6)*log v < (m:ℝ)*log (gain a l v)
    linarith only [hg2,mul_lt_mul_of_pos_left he (show (0:ℝ) < m by linarith)]

variable {ι : Type} {I : Finset ι} {x : ℝ} {w : ι → ℝ}
lemma regular (H : Data I q d n x w) (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hn : n = (I.card+1)*d) (good : 3 ≤ d ∨ 4 ≤ I.card+1 ∨ 3 ≤ q)
    (ha : a = mass q d n (↑n-1)) (ha' : a < 1/q^d)
    (hl : 0 < l) (hb : 0 < loss a l 1)
    (hr : loss a l 1 * (q^(n-2*d)-1) < (1-loss a l 1)*(1-a)) :
    Witness I (mass q d n x) (a*(1-loss a l 1)) (fun i => mass q d n (w i)) l := by
  let X := q^(n-2*d)
  let v := √(5*X/4)
  let D := mass q d n
  let c : ℝ := ↑n-(↑I.card+1)
  have hm := H.hm
  have hq' := H.hq
  have ht : 2*d < n := by nlinarith
  have hqd : 4 ≤ q^d :=
    (show (4:ℝ) = 2^2 by norm_num).le.trans
      ((pow_le_pow_left₀ (by norm_num) hq _).trans (pow_le_pow_right₀ hq'.le hd))
  have hx : 8 ≤ X := by
    rcases good with g|g|g
    · exact (show (8:ℝ) ≤ q^3 by
        linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hq 3]).trans
        (pow_le_pow_right₀ hq'.le (by apply Nat.le_sub_of_add_le; nlinarith))
    · exact (show (8:ℝ) ≤ q^3 by
        linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hq 3]).trans
        (pow_le_pow_right₀ hq'.le (by apply Nat.le_sub_of_add_le; nlinarith))
    · exact (show (8:ℝ) ≤ q^2 by nlinarith).trans (pow_le_pow_right₀ hq'.le (by apply Nat.le_sub_of_add_le; nlinarith))
  have hg : (4:ℝ)^(I.card-1) ≤ X := by
    refine (pow_le_pow_left₀ (by norm_num) hqd _).trans_eq ?_
    rw [← pow_mul,Nat.mul_sub,Nat.mul_one]
    unfold X
    congr 1
    rw [Nat.mul_comm d]; rw [add_mul,one_mul] at hn; omega
  have hm' : (2:ℝ) ≤ I.card := by exact_mod_cast hm
  have hc : c < ↑n-1 := by unfold c; linarith
  have hdn : (d:ℝ) ≤ n := by linarith [H.lo]
  have ha0 : 0 < a := ha.symm ▸ mass_pos hq' hdn (by linarith [H.lo])
  have ha1 : a < 1 := ha'.trans ((div_lt_one (by linarith : 0 < q^d)).mpr (by linarith))
  have cap : Cap I.card a l (D x) (1/6) v := regular_cap hm hx hg ha0 hl hb hr ha1
  have hv := cap.above
  have hvp : 0 < v := by linarith
  have hq0 : 0 < q := by linarith
  have hP : 4/5/q^n ≤ D c := by
    have h := cost hq hd (by omega) hn good
    rw [Nat.cast_sub (by nlinarith : I.card+1 ≤ n),Nat.cast_succ] at h
    exact h
  have hP' := log_le_log (by positivity) hP
  rw [log_div (by norm_num) (by positivity),log_pow,
    show (4:ℝ)/5 = (5/4:ℝ)⁻¹ by norm_num,log_inv] at hP'
  have he : (n:ℝ) = (↑I.card+1)*d := by exact_mod_cast hn
  have hA := log_lt_log ha0 ha'
  rw [log_div one_ne_zero (by positivity),log_one,log_pow] at hA
  have hm0 : 0 < (I.card:ℝ) := by linarith
  have hh : 0 < 1-loss a l 1 := pos_of_mul_pos_left
    ((mul_pos hb (show 0 < X-1 by linarith)).trans hr) (by linarith)
  have leM (i) (hi : i ∈ I) : D x ≤ D (w i) ∧ D (w i) ≤ 1 := by
    constructor
    · rcases (H.least i hi).eq_or_lt with e|e
      · rw [e]
      · exact (mass_mono hq' H.hd hdn H.hx e).le
    · rw [← H.top]
      rcases (H.high i hi).eq_or_lt with e|e
      · rw [e]
      · exact (mass_mono hq' H.hd hdn (H.hx.trans (H.least i hi)) e).le
  apply witness ha0 ha1 hl (mul_pos ha0 hh) rfl hm0 (mass_pos hq' hdn H.hx)
    (by rw [ha]; exact mass_mono hq' H.hd hdn H.hx H.small) leM (by norm_num) cap
  · refine le_trans ?_ H.long
    have ev : v^2 = (5/4)*q^(n-2*d) := by
      rw [show (5:ℝ)/4*q^(n-2*d) = 5*X/4 by unfold X; ring]
      exact sq_sqrt (by linarith)
    have hv' := congrArg log ev
    rw [log_pow,log_mul (by norm_num) (by positivity),log_pow,Nat.cast_sub ht.le] at hv'
    push_cast at hv'
    change _ ≤ log (D c)
    linarith only [hP',hA,hv']
  · rw [ha]
    apply H.short H.lo hc H.low (by norm_num) (by norm_num)
    rw [← ha]
    have h5 := log_lt_log (by norm_num : (0:ℝ)<(5/4)^6)
      ((by norm_num : (5/4:ℝ)^6 < 4).trans_le hqd)
    rw [log_pow,log_pow] at h5
    push_cast at h5
    have e : (↑n:ℝ)-1-(↑n-(I.card+1:ℝ)) = I.card := by ring
    rw [e]
    change _ * (_ - log (D c)) ≤ _
    rw [he] at hP'
    linarith only [mul_le_mul_of_nonneg_left hP' (show 0 ≤ (I.card:ℝ)-1/6 by linarith),
      mul_le_mul_of_nonneg_left hA.le (show 0 ≤ (I.card:ℝ)-1/6 + I.card*I.card by nlinarith),
      mul_le_mul_of_nonneg_left h5.le hm0.le,log_pos (show (1:ℝ)<5/4 by norm_num)]

end Width
