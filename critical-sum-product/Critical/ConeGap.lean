module
public import Critical.QuantileCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology
namespace Critical.TwoRow
variable {r : ℕ} {p x : Fin r → ℝ} {i j : Fin r} {α ε δ : ℝ}

structure Small (α ε : ℝ) : Prop where
  ha : 0 < α
  pos : 0 < ε
  low : 12 ≤ scale ε
  root : √ε ≤ 1/2
  bias : 16*√ε ≤ α
  clip : β ε*√(1+scale ε) ≤ 1

theorem small_eventually (ha : 0 < α) : ∀ᶠ ε in 𝓝[>] (0:ℝ), Small α ε := by
  have y : Tendsto (fun ε : ℝ => √ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).sqrt
  have l : Tendsto (fun ε => ε*scale ε^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp scale_top).congr'
    filter_upwards [self_mem_nhdsWithin] with ε h
    simp only [Function.comp_apply,scale,neg_neg,exp_log (show 0 < ε from h),mul_comm]
  filter_upwards [self_mem_nhdsWithin,scale_top.eventually (eventually_ge_atTop 12),
    y.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    (y.const_mul 16).eventually (gt_mem_nhds (by simpa using ha)),
    (small_scale.add l).eventually (gt_mem_nhds (by norm_num : (0:ℝ)+0<1))] with ε e f g a b
  refine ⟨ha,e,f,g.le,a.le,?_⟩
  have h : 0 < scale ε := by linarith
  have z : 0 < ε := e
  apply le_of_sq_le_sq _ zero_le_one
  rw [β,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linarith

theorem Small.bp (h : Small α ε) : 0 < β ε :=
  sqrt_pos.mpr (mul_pos h.pos (by linarith [h.low]))

theorem Small.half (h : Small α ε) : ε ≤ 1/2 := by
  nlinarith [sq_sqrt h.pos.le,h.root,sqrt_nonneg ε]

theorem H_nonneg {L a : ℝ} (h : 0 ≤ a) : 0 ≤ H L a := by
  unfold H J; positivity

theorem quantile_shift (hp : Parameters p) (ne : i ≠ j) (e : p j = 1-p i+ε)
    (hx : 1-p i ∈ Set.Icc α (1/2:ℝ)) (s : Small α ε)
    (hd : 0 < δ) (u : δ ≤ √ε) (a : ∀ m, x m ∈ Set.Ioo (0:ℝ) 1)
    (w : ∀ m ∈ One.rest i j, 1-δ ≤ x m) (c : Cone p x) (v : δ^2 ≤ minor (x i)) :
    Function.invFun Φ (x j) ≤ -Function.invFun Φ (x i)-β ε/16 := by
  have b := scale_order hd u s.pos
  have d : 6 ≤ scale δ := by linarith [s.low]
  have g := extra_quantiles hp ne e s.half hd d (u.trans s.root) a w
  let t := Function.invFun Φ (x i)
  have f : |t| ≤ 2*√(scale δ) := by
    have l := tail_upper (neg_nonpos.mpr (abs_nonneg t))
    rw [← minor_cdf,show Φ t = x i from Phi_inv (a i),neg_sq,sq_abs] at l
    have y := log_le_log (pow_pos hd 2) v
    rw [log_pow] at y
    push_cast at y
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,sq_sqrt (by linarith : 0 ≤ scale δ)]
    unfold scale
    linarith
  have m : |σ (p i)-σ (p j)| ≤ √ε/16 := by
    apply (sigma_diff s.ha e (hp.valid i) (hp.valid j) hx.1 hx.2 s.pos).trans
    rw [div_le_iff₀ s.ha]
    linarith only [mul_le_mul_of_nonneg_left s.bias (sqrt_nonneg ε),sq_sqrt s.pos.le]
  have r : -(√ε*√(scale δ)/8) ≤ (σ (p i)-σ (p j))*t := by
    have q := mul_le_mul m f (abs_nonneg _) (by positivity)
    rw [← abs_mul] at q
    linarith only [(abs_le.mp q).1]
  have q : β ε ≤ √ε*(2*√(scale δ)) := by
    rw [β,sqrt_mul s.pos.le]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by linarith : 0 ≤ scale δ)]
    exact ⟨by positivity,by linarith⟩
  have j' : σ (p j) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sigma_sq (hp.valid j)]
    nlinarith [sq_nonneg (p j-1/2)]
  have k := (One.rest_sum ne (quant p x)).le.trans (c.total hp a)
  change σ (p i)*t+(σ (p j)*Function.invFun Φ (x j)+_) ≤ 0 at k
  apply le_of_mul_le_mul_left _ (sigma_pos (hp.valid j))
  change _ ≤ σ (p j)*(-t-β ε/16)
  linarith only [g,r,q,k,mul_le_mul_of_nonneg_right j' s.bp.le]

theorem cone_gap (hp : Parameters p) (hr : 3 ≤ r) (ne : i ≠ j) (e : p j = 1-p i+ε)
    (hx : 1-p i ∈ Set.Icc α (1/2:ℝ)) (s : Small α ε)
    (hd : 0 ≤ δ) (u : δ ≤ √ε) (a : ∀ m, x m ∈ Set.Icc (0:ℝ) 1)
    (w : ∀ m ∈ One.rest i j, 1-δ ≤ x m) (c : Cone p x) :
    β ε*H (scale ε) (minor (x i))/2880 ≤ 1-x i-x j+2*δ^2 := by
  have v := minor_mem (a i)
  have h : β ε*H (scale ε) (minor (x i)) ≤ minor (x i) := by
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) s.bp.le)
    rw [← mul_assoc]
    exact mul_le_of_le_one_left v.1 s.clip
  have l := (min_le_left (x i) (1-x i))
  have m := (min_le_right (x i) (1-x i))
  by_cases y : x i ≤ δ^2
  · unfold minor at h ⊢
    linarith only [h,y,l,(a j).2,sq_nonneg δ]
  by_cases z : x j = 0
  · unfold minor at h ⊢
    linarith only [h,z,m,(a i).2,sq_nonneg δ]
  have b : 0 < x j := (a j).1.lt_of_ne (Ne.symm z)
  have p' (k) : 0 < x k := by
    by_cases f : k = i
    · rw [f]; linarith [sq_nonneg δ]
    by_cases g : k = j
    · rwa [g]
    linarith [w k (by simp [One.rest,f,g]),s.root]
  have t := c.interior hp p' (fun k => (a k).2)
  obtain ⟨k,hk⟩ := One.rest_ne hr i j
  have d : 0 < δ := by linarith [w k hk,(t k).2]
  by_cases g : δ^2 ≤ 1-x i
  · have q := quantile_shift hp ne e hx s d u t w c (le_min (le_of_not_ge y) g)
    let f := Function.invFun Φ (x i)
    have f' : Φ f = x i := Phi_inv (t i)
    have j' : x j ≤ Φ (-f-β ε/16) := (Phi_inv (t j)).symm.le.trans (Phi_strict.monotone q)
    have n := normal_gap (x := -f) (div_pos s.bp (by norm_num : (0:ℝ)<16))
      (L := scale ε) (by linarith [s.clip])
    rw [minor_cdf,abs_neg,← minor_cdf,f'] at n
    linarith only [n,j',Phi_symm f,f',sq_nonneg δ]
  let Y := Function.update x i (1-δ^2)
  have e' : Y i = 1-δ^2 := Function.update_self _ _ _
  have r' (m) (hm : m ≠ i) : Y m = x m := Function.update_of_ne hm _ _
  have f : δ^2 ≤ 1-δ^2 := by nlinarith [s.root]
  have t' (m) : Y m ∈ Set.Ioo (0:ℝ) 1 := by
    by_cases a : m = i
    · rw [a,e']; exact ⟨(sq_pos_of_pos d).trans_le f,sub_lt_self _ (sq_pos_of_pos d)⟩
    rw [r' _ a]; exact t _
  have c' : Cone p Y := by
    intro a ha
    apply c a
    intro m
    by_cases l : m = i
    · subst m; linarith [ha i]
    exact (ha m).trans_eq (r' _ l)
  have q := quantile_shift hp ne e hx s d u t'
    (fun m hm => by rw [r' _ (mem_erase.mp (mem_erase.mp hm).2).1]; exact w m hm)
    c' (by rw [e',minor]; exact le_min f (by linarith))
  have q' := Phi_strict.monotone (q.trans (sub_le_self _ (div_pos s.bp (by norm_num)).le))
  have q'' := Phi_symm (Function.invFun Φ (Y i))
  rw [Phi_inv (t' i),e'] at q''
  rw [Phi_inv (t' j),r' j ne.symm,e'] at q'
  unfold minor at h ⊢
  linarith only [q',q'',h,m,(a i).2,sq_nonneg δ,g]
end Critical.TwoRow
