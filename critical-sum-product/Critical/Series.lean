module
public import Critical.GridLimit
public import Critical.NormalEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Filter Topology EF Finset Critical.Tree
namespace Critical.Cert
variable {r k t N : ℕ} {p : Fin r → ℝ}

theorem grid_double (a : ℝ) (N : ℕ) : grid a N ⊆ grid a (N*2) := by
  intro x hx
  rcases mem_insert.mp hx with e|f
  · exact mem_insert.mpr (.inl e)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp f
  obtain ⟨l,u⟩ := mem_Icc.mp hj
  apply mem_insert.mpr
  right
  refine mem_image.mpr ⟨2*j,mem_Icc.mpr ?_,?_⟩
  · push_cast
    constructor <;> linarith [sq_nonneg (N:ℤ)]
  congr 1
  push_cast
  rw [mul_comm (N:ℝ),mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem grid_extend (hp : Parameters p) {m : ℕ} (h : k ≤ m) :
    gridL p t k N ≤ gridL p t m (N*2) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rcases (best_spec p N (tests (k := k) p t)).1 with a|⟨X,⟨g,v⟩,e⟩
  · unfold gridL
    rw [a]
    exact (best_spec _ _ _).2 (Set.mem_insert _ _)
  have z := tests_table hp g.cube v
  have u : Grid p (N*2) (probs p (ignoreTail j (toTable p X))) := by
    intro i A
    change probs p (toTable p X) i (front j A) ∈ _
    rw [probs_table hp g.cube]
    exact grid_double _ _ (g i _)
  have d := best_bound p u (probs_tests hp (ignore_feasible z j))
  rw [objective_probs,ignore_value,← objective_probs,probs_table hp g.cube,e] at d
  exact d

def V (p : Fin r → ℝ) (t j : ℕ) := gridL p t (4^j) (2^j)

theorem V_mono (hp : Parameters p) (t : ℕ) : Monotone (V p t) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [V,V,pow_succ 2]
  exact grid_extend hp (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

theorem mesh_rate {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hn : 0 < N) :
    mesh a N ≤ (1/(σ a*√(2*π))+σ a*φ 0)/N := by
  have y := sigma_pos ha
  have n : (0:ℝ) < N := by exact_mod_cast hn
  let x := -(N:ℝ)/σ a
  have w : Φ x ≤ σ a*φ 0/N := by
    rw [le_div_iff₀ n]
    have d := mul_pos y (mills x)
    rw [mul_add,← mul_assoc,show σ a*x = -(N:ℝ) by unfold x; field_simp] at d
    linarith [mul_le_mul_of_nonneg_left (phi_max x) y.le]
  rw [mesh,add_div,show 1/((N:ℝ)*σ a*√(2*π)) = 1/(σ a*√(2*π))/N by ring]
  exact add_le_add le_rfl w

theorem series_rate (hp : Parameters p) (t : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, M p t-V p t j ∈ Set.Icc 0 (E p (2^j)+error p (4^j)) ∧
      E p (2^j)+error p (4^j) ≤ C/(2:ℝ)^j := by
  obtain ⟨B,b,d⟩ := error_rate hp
  let f := fun i => 1/(σ (p i)*√(2*π))+σ (p i)*φ 0
  have h (i) : 0 ≤ f i := by
    have := sigma_pos (hp.valid i)
    have := phi_pos 0
    unfold f; positivity
  refine ⟨(∑ i, f i)+B,add_pos_of_nonneg_of_pos (sum_nonneg (fun i _ => h i)) b,fun j => ?_⟩
  have a := grid_error hp t (4^j) (N := 2^j) (by positivity)
  refine ⟨⟨by unfold V; linarith [a.1,L_le_M hp t (4^j)],by
    unfold V; linarith [a.2,M_le_L_error hp t (4^j)]⟩,?_⟩
  rw [add_div,sum_div]
  apply add_le_add
  · apply sum_le_sum
    intro i _
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using mesh_rate (hp.valid i) (N := 2^j) (by positivity)
  have w := d (4^j) (by positivity)
  rw [Nat.cast_pow,Nat.cast_ofNat,show (4:ℝ)^j = ((2:ℝ)^j)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num,
    sqrt_sq (by positivity)] at w
  exact w

theorem grid_series (hp : Parameters p) (t : ℕ) :
    (∀ j, 0 ≤ V p t (j+1)-V p t j) ∧
    M p t = V p t 0 + ∑' j, (V p t (j+1)-V p t j) := by
  have h (j) := sub_nonneg.mpr (V_mono hp t (Nat.le_succ j))
  obtain ⟨C,_,d⟩ := series_rate hp t
  have m : Tendsto (V p t) atTop (𝓝 (M p t)) := by
    have l : Tendsto (fun j : ℕ => C/(2:ℝ)^j) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have u := (tendsto_const_nhds (x := M p t)).sub l
    rw [sub_zero] at u
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le u tendsto_const_nhds
      (fun j => by linarith [(d j).1.2,(d j).2]) (fun j => by linarith [(d j).1.1])
  have s : HasSum (fun j => V p t (j+1)-V p t j) (M p t-V p t 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg h]
    simpa only [sum_range_sub] using m.sub_const (V p t 0)
  exact ⟨h,by rw [s.tsum_eq]; ring⟩
end Critical.Cert
