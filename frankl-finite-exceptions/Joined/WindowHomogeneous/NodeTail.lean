module

public import Joined.WindowHomogeneous.PoolWindow
public import Joined.WindowHomogeneous.ScoreBounds
public import Joined.WindowHomogeneous.Top
public import Joined.WindowMerge.TiltedLinearTail

@[expose] public section

/-! 12.3 at a node of `m` rows, the tail in 18.8 and the bottom failure of 18.3 (ii). -/

namespace WindowHomogeneous

open Filter Finset Window Window.Location WindowMerge
open scoped BigOperators Topology

universe u₁ u₂

/-- `m` rows in the pool, in the labels of the pool law. `K` is the number of pairs, `I`, `O`
index the other labels inside and outside the pool. -/
structure PoolNode (N d m K : ℕ) (I : Type u₁) (O : Type u₂) [Fintype I] (γ : ℝ) : Prop where
  ordered : Nonempty (PoolPositions K I O ≃ Fin N)
  size : K+Fintype.card I = m*d
  cap : ⌊γ*m*d+γ*m*d⌋₊ ≤ K

section
variable {N d m K : ℕ} {I : Type u₁} {O : Type u₂} [Fintype I] [Fintype O] [DecidableEq I]
  [DecidableEq O] {v : Fin N → ℝ} {γ H τ : ℝ}

/-- The law of the pool of a node at displacement `s`. -/
noncomputable def nodeProb (K : ℕ) (I : Type u₁) (O : Type u₂) [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (v : Fin N → ℝ) (γ : ℝ) (m d : ℕ) (s : ℝ)
    (E : Row N → Prop) : ℝ :=
  open Classical in
  tiltedPoolExpect (K := K) (I := I) (O := O) v (γ*m*d) (-s*d) fun U => if E U then 1 else 0

theorem pool_nonneg {l t : ℝ} (hl : 0 < l) (hv : ∀ i j, |t/l*(v i-v j)| ≤ 1)
    {f : Row N → ℝ} (hf : ∀ U, 0 ≤ f U) :
    0 ≤ tiltedPoolExpect (K := K) (I := I) (O := O) v l t f := by
  have h := tilted_pool_nonneg (K := K) (I := I) (O := O) (fun i => t/l*v i) l l hl.le
    (abs_of_pos hl).le f hf (fun i j => by rw [← mul_sub]; exact hv i j)
  convert h using 1
  unfold tiltedPoolExpect
  have hs (j : ℕ) : (1:(PoolPositions K I O ≃ Fin N) → ℝ)+(t/l) • poolSlot v j =
      1+(l/l) • poolSlot (fun i => t/l*v i) j := by
    funext p
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_self hl.ne',one_mul,poolSlot]
    split_ifs
    · rw [mul_sub]
    · rw [mul_zero]
  simp only [hs]

theorem pool_sub (l t : ℝ) (f g : Row N → ℝ) :
    tiltedPoolExpect (K := K) (I := I) (O := O) v l t (fun U => f U-g U) =
      tiltedPoolExpect (K := K) (I := I) (O := O) v l t f-
        tiltedPoolExpect (K := K) (I := I) (O := O) v l t g := by
  have hE (h : (PoolPositions K I O ≃ Fin N) → ℝ) :
      poolExpect (K := K) (I := I) (O := O) (fun U => f U-g U) h =
        poolExpect (K := K) (I := I) (O := O) f h-poolExpect (K := K) (I := I) (O := O) g h := by
    simp only [poolExpect,sub_mul,sum_sub_distrib,sub_div]
    rfl
  unfold tiltedPoolExpect
  simp only [hE]
  rw [add_sub_add_comm,← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun n _ => by ring

theorem node_clip (hγ : 0 < γ) (hm : 0 < m) (hd : 0 < d) (hv : ∀ x, |v x| ≤ τ)
    (hH : H*τ ≤ γ/64) {s : ℝ} (hs : |s| ≤ 4*m*H) (i j : Fin N) :
    |-s*d/(γ*m*d)*(v i-v j)| ≤ 1 := by
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  have hd₀ : (0:ℝ) < d := by exact_mod_cast hd
  have h₁ : |v i-v j| ≤ 2*τ := by linarith [abs_sub (v i) (v j),hv i,hv j]
  have h₂ : |-s*d/(γ*m*d)| = |s|/(γ*m) := by
    rw [abs_div,abs_mul,abs_neg,abs_of_pos hd₀,abs_of_pos (by positivity : 0 < γ*m*d)]
    field_simp
  rw [abs_mul,h₂,div_mul_eq_mul_div,div_le_one (by positivity)]
  calc
    |s| * |v i-v j| ≤ (4*m*H)*(2*τ) :=
      mul_le_mul hs h₁ (abs_nonneg _) ((abs_nonneg _).trans hs)
    _ = 8*m*(H*τ) := by ring
    _ ≤ 8*m*(γ/64) := mul_le_mul_of_nonneg_left hH (by positivity)
    _ ≤ γ*m := by nlinarith [mul_pos hγ hm₀]

theorem nodeProb_mono (hγ : 0 < γ) (hm : 0 < m) (hd : 0 < d) (hv : ∀ x, |v x| ≤ τ)
    (hH : H*τ ≤ γ/64) {s : ℝ} (hs : |s| ≤ 4*m*H) {E F : Row N → Prop}
    (h : ∀ U, E U → F U) : nodeProb K I O v γ m d s E ≤ nodeProb K I O v γ m d s F := by
  classical
  have hl : 0 < γ*m*d := by
    have : (0:ℝ) < m := by exact_mod_cast hm
    have : (0:ℝ) < d := by exact_mod_cast hd
    positivity
  unfold nodeProb
  rw [← sub_nonneg,← pool_sub]
  refine pool_nonneg hl (node_clip hγ hm hd hv hH hs) fun U => ?_
  by_cases h₁ : E U
  · simp [h₁,h U h₁]
  · simp only [h₁,if_false,sub_zero]; split_ifs <;> norm_num

end

section
variable {s : HomogeneousSequence} {i m K : ℕ} {I : Type u₁} {O : Type u₂} [Fintype I]
  [Fintype O] [DecidableEq I] [DecidableEq O] {γ H : ℝ}

/-- 12.3 at a node. -/
theorem node_tail (hs : Good s i) (hN : 12 ≤ s.N i) (hn : PoolNode (s.N i) (s.d i) m K I O γ)
    (hm : 0 < m) (hmr : 5*m ≤ 3*s.r i) (hγ : 0 < γ) (hγ₁ : γ ≤ 1/5) (hH₀ : 0 ≤ H)
    (hH : H*s.tau i ≤ γ/64) {z y : ℝ} (hz : |z| ≤ 4*m*H) (hy : 0 ≤ y) (hy₁ : y ≤ 4*m*H) :
    nodeProb K I O (s.coeff i) γ m (s.d i) z (fun U => y ≤ |score (s.coeff i) U+z|) ≤
      4*Real.exp (-y^2/(144*m)) := by
  have := hn.ordered
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  have hd : (0:ℝ) < s.d i := by exact_mod_cast hs.d_pos
  have hτ := tau_pos hs
  have hN₀ : (12:ℝ) ≤ s.N i := by exact_mod_cast hN
  have hr : (s.N i:ℝ) = s.r i*s.d i := by simp only [HomogeneousSequence.N,Nat.cast_mul]
  have hmr' : 5*(m:ℝ) ≤ 3*s.r i := by exact_mod_cast hmr
  have hnorm := square_sum hs
  have hvar : 1 ≤ 2*(s.d i*(s.tau i)^2) := by
    have h₁ : ∑ x, (s.coeff i x)^2 ≤ s.N i*(s.tau i)^2 := by
      calc
        _ ≤ ∑ _x : Fin (s.N i), (s.tau i)^2 := sum_le_sum fun x _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_coeff_le x) 2
        _ = _ := by simp
    have h₂ := mul_le_mul_of_nonneg_left h₁ hd.le
    rw [hnorm] at h₂
    by_contra! hc
    nlinarith
  have hcap : 4*⌊γ*m*s.d i+γ*m*s.d i⌋₊ ≤ s.N i := by
    have h₁ : ((⌊γ*m*s.d i+γ*m*s.d i⌋₊:ℕ):ℝ) ≤ γ*m*s.d i+γ*m*s.d i :=
      Nat.floor_le (by positivity)
    have h₂ : γ*m*s.d i ≤ 1/5*(3/5*s.r i)*s.d i := by gcongr; linarith
    have : ((4*⌊γ*m*s.d i+γ*m*s.d i⌋₊:ℕ):ℝ) ≤ s.N i := by push_cast at hr h₁ ⊢; nlinarith
    exact_mod_cast this
  have hvar' : 16*H^2 ≤ γ*s.d i := by
    have h₁ : (H*s.tau i)^2 ≤ (γ/64)^2 := pow_le_pow_left₀ (by positivity) hH 2
    have h₂ : (0:ℝ) < (s.tau i)^2 := by positivity
    have h₃ : 16*H^2*(s.tau i)^2 ≤ γ*s.d i*(s.tau i)^2 := by nlinarith
    exact le_of_mul_le_mul_right h₃ h₂
  have h := tilted_linear_score_tail_scaled (K := K) (I := I) (O := O) hN (s.coeff i) m
    (s.d i) (s.tau i) z (γ*m*s.d i) H γ y hm₀ hd hτ.le hH₀ hγ rfl
    (by exact_mod_cast hn.size) abs_coeff_le hs.scores.2.1 hnorm hn.cap hcap hz hy hy₁ hH
    (by linarith) hvar'
  unfold nodeProb score
  convert h

/-- 18.8: the second top group passes at `aH` only with small probability, by (G1). -/
theorem top_pass_small (hs : Good s i) (hN : 12 ≤ s.N i)
    (hn : PoolNode (s.N i) (s.d i) m K I O γ) (hmr : 5*m ≤ 3*s.r i) (hγ : 0 < γ)
    (hγ₁ : γ ≤ 1/5) (hH : H*s.tau i ≤ γ/64) {a k : ℕ} (ha : 0 < a) (ham : a ≤ m)
    (hma : m ≤ 3*a) (hH₁ : 6 ≤ H) {A : Family (s.N i)} {C₀ : ℝ} :
    nodeProb K I O (s.coeff i) γ m (s.d i) (a*H)
      (GroupPass A (s.coeff i) C₀ (s.d i) m k) ≤ 4*Real.exp (-(a*H^2/1728)) := by
  have ha₀ : (0:ℝ) < a := by exact_mod_cast ha
  have ham' : (a:ℝ) ≤ m := by exact_mod_cast ham
  have hma' : (m:ℝ) ≤ 3*a := by exact_mod_cast hma
  have hm₀ : (0:ℝ) < m := ha₀.trans_le ham'
  have hz : |a*H| ≤ 4*m*H := by rw [abs_of_nonneg (by positivity)]; nlinarith
  refine (nodeProb_mono hγ (ha.trans_le ham) hs.d_pos abs_coeff_le hH hz
    (F := fun U => a*H/2 ≤ |score (s.coeff i) U+a*H|) fun U hU => ?_).trans
    ((node_tail hs hN hn (ha.trans_le ham) hmr hγ hγ₁ (by linarith) hH hz (by positivity)
      (by nlinarith)).trans ?_)
  · refine le_trans ?_ (le_abs_self _)
    nlinarith [hU.1]
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    rw [neg_div,neg_le_neg_iff,div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_nonneg ha₀.le (sq_nonneg H),mul_nonneg (mul_nonneg ha₀.le (sq_nonneg H))
      (sub_nonneg.mpr hma')]

/-- 18.3 (ii): a group fails at its bottom `-mH` only with small probability. -/
theorem bottom_fail_small (hs : Good s i) (hN : 12 ≤ s.N i)
    (hn : PoolNode (s.N i) (s.d i) m K I O γ) (hm : 0 < m) (hmr : 5*m ≤ 3*s.r i) (hγ : 0 < γ)
    (hγ₁ : γ ≤ 1/5) (hH : H*s.tau i ≤ γ/64) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hH₁ : 2*C₀ ≤ H) {k : ℕ}
    {A : Family (s.N i)} :
    nodeProb K I O (s.coeff i) γ m (s.d i) (-(m*H))
      (fun U => ¬ GroupPass A (s.coeff i) C₀ (s.d i) m k U) ≤ 4*Real.exp (-(m*H^2/576)) := by
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  have hH₀ : 0 ≤ H := by linarith
  have hz : |-(m*H)| ≤ 4*m*H := by
    rw [abs_neg,abs_of_nonneg (by positivity)]; nlinarith [mul_nonneg hm₀.le hH₀]
  refine (nodeProb_mono hγ hm hs.d_pos abs_coeff_le hH hz
    (F := fun U => m*H/2 ≤ |score (s.coeff i) U+-(m*H)|) fun U hU => ?_).trans
    ((node_tail hs hN hn hm hmr hγ hγ₁ hH₀ hH hz (by positivity)
      (by nlinarith [mul_nonneg hm₀.le hH₀])).trans (le_of_eq ?_))
  · have h₁ : score (s.coeff i) U < C₀*m := by
      by_contra! h₁
      exact hU ⟨by nlinarith,Or.inl h₁⟩
    refine le_trans ?_ (neg_le_abs _)
    nlinarith
  · congr 2; field_simp; ring

end

end WindowHomogeneous
