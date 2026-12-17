module

public import Inducibility.Regular
public import Inducibility.Profile
public import Inducibility.Scalar

@[expose] public section
noncomputable section
namespace Inducibility
open Finset Filter Topology
open scoped Classical
variable {b q t : ℕ} {x : ℝ}

def part (q b : ℕ) (v : Fin (q*b)) := (finProdFinEquiv.symm v : Fin q × Fin b).1

def balanced (q b : ℕ) : SimpleGraph (Fin (q*b)) where
  Adj v u := part q b v ≠ part q b u
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ => not_not.mpr rfl⟩

theorem balanced_rate (hq : 0 < q) (hb : 0 < b) (t : ℕ) :
    rate t (balanced q b) = F t (1/(q:ℝ)) := by
  have hn := Nat.mul_pos hq hb
  let M := host (balanced q b) hn
  have ha (i j) : M.A i j = if part q b i = part q b j then 1 else 0 := by
    simp [M, Model.A, host, balanced]
  have hr (v) (_ : 0 < M.w v) : M.d v = 1/(q:ℝ) := by
    unfold Model.d
    rw [← Equiv.sum_comp (finProdFinEquiv : Fin q × Fin b ≃ Fin (q*b))
      (fun j => M.w j * M.A v j), Fintype.sum_prod_type]
    simp only [ha, part, Equiv.symm_apply_apply]
    simp [M,host,mul_ite,Finset.sum_ite_eq]
    field_simp
  have hd : M.D = 0 := by
    unfold Model.D
    apply sum_eq_zero
    intro v _
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    simp only [ha]
    split_ifs <;> first | ring1 | grind
  rw [rate,dite_eq_left hn,Model.S,M.H_regular hr hd]
  rfl

theorem balanced_feasible (hq : 0 < q) (t : ℕ) :
    feasible t (1-1/(q:ℝ)) (F t (1/(q:ℝ))) := by
  let N (i : ℕ) := q * (i+1)
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun i => show i ≤ N i from
      le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ hq)) tendsto_id
  let gs := fun i => balanced q (i+1)
  have h (s : ℕ) : Tendsto (fun i => density s (gs i)) atTop (𝓝 (F s (1/(q:ℝ)))) := by
    apply (rate_iff gs hN).mp
    exact tendsto_const_nhds.congr fun i => (balanced_rate hq (Nat.succ_pos i) s).symm
  refine ⟨N,gs,hN,?_,h t⟩
  have he := h 2
  rw [show F 2 (1/(q:ℝ)) = 1/q by norm_num [F]] at he
  simp_rw [two_density] at he
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub he

theorem peak_of_slope (ht : 3 ≤ t) (ho : Scalar.Opt t x)
    (hq : 1/x ≤ (q:ℝ)) (hs : Slope t ((q:ℝ)+1)) :
    peak (profile t) (1-1/((q:ℝ)+1)) := by
  let r := (q:ℝ)+1
  have h0 := (one_div_pos.mpr ho.mem.1).trans_le hq
  have hr : 1 < r := by unfold r; linarith
  have hp : 0 < 1/r := by positivity
  have hu : 1/r < 1 := (div_lt_one (by linarith : 0 < r)).mpr hr
  have hf : 0 < F t (1/r) := by
    apply Scalar.Fpos ht
    refine ⟨hp,lt_trans ?_ ho.mem.2⟩
    have := one_div_lt_one_div_of_lt (one_div_pos.mpr ho.mem.1) (show 1/x < r by unfold r; linarith)
    rwa [one_div_one_div] at this
  have hb : F t (1/r) ≤ profile t (1-1/r) := by
    simpa [r] using profile_ge (balanced_feasible (Nat.succ_pos q) t)
  have hc : 1-(1-1/r) = 1/r := by ring
  have he : profile t (1-1/r) = F t (1/r) := by
    apply le_antisymm _ hb
    have h := upper (x := 1-1/r) (q := r) hs (by rwa [hc])
      (by rw [hc,one_div_one_div]; norm_num) (by simpa [hc] using hf.le)
    simpa [hc] using h
  change peak _ (1-1/r)
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · have hlim : Tendsto (fun y : ℝ => 1-y) (𝓝 (1-1/r)) (𝓝 (1/r)) :=
      by
        have h : Tendsto (fun y : ℝ => 1-y) (𝓝 (1-1/r)) (𝓝 (1-(1-1/r))) := tendsto_const_nhds.sub tendsto_id
        rwa [hc] at h
    have hnear := (((tendsto_const_nhds (x := (1:ℝ))).div hlim hp.ne').sub_const r).abs
    rw [one_div_one_div,sub_self,abs_zero] at hnear
    have hdiff := (hlim.sub_const (1/r)).abs
    rw [sub_self,abs_zero] at hdiff
    have hev := (hlim.eventually (lt_mem_nhds hp)).and
      ((hnear.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))).and
       (hdiff.eventually (gt_mem_nhds hf)))
    obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ,hδ,fun y _ hy hdist => ?_⟩
    obtain ⟨a,b,c⟩ := hh (show dist y (1-1/r) < δ by rwa [Real.dist_eq])
    rw [he]
    exact (upper hs a b (sub_nonneg.mpr c.le)).trans_lt
      (sub_lt_self _ (abs_pos.mpr (by intro h; apply hy; linarith)))
  · have hq' : 0 < q := by exact_mod_cast h0
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq'
    refine ⟨1-1/(q:ℝ),⟨sub_nonneg.mpr ((div_le_one h0).mpr hq1), by linarith [one_div_pos.mpr h0]⟩,?_⟩
    rw [he]
    exact (Scalar.comparison ht ho hq).trans_le (profile_ge (balanced_feasible hq' t))

end Inducibility
