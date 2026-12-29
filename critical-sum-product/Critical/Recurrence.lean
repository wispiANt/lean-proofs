module
public import Critical.Edge
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Real Filter Topology
namespace Critical.Lattice
variable {ι : Type} [Fintype ι]

theorem differences (c : ι → ℝ) {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    ∃ u v : ℕ → ℕ, ∃ a : ℕ → ι → ℤ, Tendsto u atTop atTop ∧
      (∀ n, n ≤ f (u n)-f (v n) ∧ ((n+1)*f (v n))^2 ≤ f (u n)) ∧
      ∀ i, Tendsto (fun n => ((f (u n)-f (v n) : ℕ):ℝ)*c i-a n i) atTop (𝓝 0) := by
  let x := fun n i => Int.fract (f n*c i)
  obtain ⟨y,_,g,hg,h⟩ := (isCompact_Icc (a := (0:ι → ℝ)) (b := 1)).tendsto_subseq
    (x := x) (fun n => ⟨fun i => Int.fract_nonneg _,fun i => (Int.fract_lt_one _).le⟩)
  have e (n : ℕ) : ∃ k, n ≤ k ∧ f (g n)+n+((n+1)*f (g n))^2 ≤ f (g k) :=
    ((eventually_ge_atTop n).and ((hf.comp hg.tendsto_atTop).eventually
      (eventually_ge_atTop _))).exists
  choose k l d using e
  have t : Tendsto k atTop atTop := tendsto_atTop_mono l tendsto_id
  refine ⟨g ∘ k,g,fun n i => ⌊f (g (k n))*c i⌋-⌊f (g n)*c i⌋,hg.tendsto_atTop.comp t,
    fun n => ?_,fun i => ?_⟩
  · simp only [Function.comp_apply]
    have := d n
    omega
  have b := tendsto_pi_nhds.mp h i
  have m := (b.comp t).sub b
  rw [sub_self] at m
  apply m.congr'
  filter_upwards with n
  simp only [Function.comp_apply,x,Int.fract,Int.cast_sub]
  rw [Nat.cast_sub (by have := d n; omega)]
  ring

theorem recurrence (q c : ι → ℝ) :
    ∃ l : ℕ → ℕ, ∃ a : ℕ → ι → ℤ, Tendsto l atTop atTop ∧
      ∀ i, Tendsto (fun n => (l n:ℝ)*q i+√(l n)*c i-a n i) atTop (𝓝 0) := by
  obtain ⟨u,v,b,_,d,h⟩ := differences c (f := id) tendsto_id
  let m := fun n => u n-v n
  have t : Tendsto m atTop atTop := tendsto_atTop_mono (fun n => (d n).1) tendsto_id
  obtain ⟨i,j,a,ti,e,g⟩ := differences q (f := fun n => m n^2) (tendsto_atTop_mono (fun n => Nat.le_self_pow (by decide : 2 ≠ 0) (m n)) t)
  let l := fun n => m (i n)^2-m (j n)^2
  have tl : Tendsto l atTop atTop := tendsto_atTop_mono (fun n => (e n).1) tendsto_id
  refine ⟨l,fun n k => a n k+b (i n) k,tl,fun k => ?_⟩
  have r : Tendsto (fun n => (m (i n):ℝ)-√(l n)) atTop (𝓝 0) := by
    have s : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds s
    · filter_upwards with n
      apply sub_nonneg.mpr
      rw [sqrt_le_iff]
      exact ⟨by positivity,by exact_mod_cast (Nat.sub_le (m (i n)^2) (m (j n)^2))⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have a' : m (j n)^2 ≤ m (i n)^2 := by have := (e n).1; omega
    have b' : (n+1:ℝ)*(m (j n):ℝ)^2 ≤ m (i n) := by
      exact_mod_cast (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (e n).2
    have z : (√(l n))^2 = (m (i n):ℝ)^2-(m (j n):ℝ)^2 := by
      rw [sq_sqrt (by positivity)]
      unfold l
      rw [Nat.cast_sub a']; push_cast; rfl
    have p : 0 < (m (i n):ℝ)+√(l n) := by
      have y : 0 < l n := hn.trans_le (e n).1
      positivity
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ p
    linarith only [b',sqrt_nonneg (l n),congrArg (fun x : ℝ => (n+1)*x) z]
  have s := ((g k).add ((h k).comp ti)).sub (r.mul_const (c k))
  rw [zero_add,zero_mul,sub_zero] at s
  apply s.congr'
  filter_upwards with n
  simp only [Int.cast_add,Function.comp_apply,id_eq,l,m]
  ring
end Critical.Lattice
