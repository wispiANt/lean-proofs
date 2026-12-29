module
public import Critical.ExtraProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Cert
namespace Critical.TwoRow
variable {r n : ℕ} {p : Fin r → ℝ} {i j : Fin r} {D : Fin r → Family n}
    {α ε η τ : ℝ}

theorem coarse_sum (hp : Parameters p) (_ne : i ≠ j) (ha : 0 < α) (u : α ≤ p i) (v : α ≤ p j)
    (b : share p (One.rest i j) ≤ 1/2) (t : 0 < τ) (h : τ ≤ 1/3)
    (w : 2*share p (One.rest i j) ≤ τ*α^2) (d : Avoid D) :
    (mass p D i+mass p D j-1)*success p (One.rest i j) D ≤
      2*√(60*τ)*√(failures p (One.rest i j) D) := by
  have f : i ∉ One.rest i j := by simp [One.rest]
  have g : j ∉ One.rest i j := by simp [One.rest]
  have c := success_cover hp d (S := One.rest i j) (i := i) (j := j)
    (fun m => by by_cases a : m = i <;> by_cases y : m = j <;> simp [One.rest,a,y])
  have q := (abs_le.mp (coarse_cov hp f ha u b t h w D)).1
  have r' := (abs_le.mp (coarse_cov hp g ha v b t h w D)).1
  have m : 1-success p (One.rest i j) D ≤ failures p (One.rest i j) D :=
    success_union hp D _
  unfold covariance at q r'
  unfold mass
  linarith only [q,r',c,mul_le_mul_of_nonneg_left (sqrt_le_sqrt m) (sqrt_nonneg (60*τ))]

theorem eps_zero : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds

theorem coarse_eventually (r : ℕ) (ha : 0 < α) (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {n : ℕ} {p : Fin r → ℝ} {i j : Fin r} {D : Fin r → Family n},
      Parameters p → i ≠ j → p j = 1-p i+ε → 1-p i ∈ Set.Icc α (1/2:ℝ) →
      Avoid D → 1/8 ≤ Face.weight p D →
      mass p D i+mass p D j-1 ≤ η*(ε*scale ε+failures p (One.rest i j) D) := by
  let C := 8+2/α^2
  have c : 0 < C := by unfold C; positivity
  have e : Tendsto (fun ε => C*ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using eps_zero.const_mul C
  have l : Tendsto (fun ε => (r:ℝ)*√(60*(C*ε))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((e.const_mul 60).sqrt.const_mul (r:ℝ))
  filter_upwards [small_eventually ha,e.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3)),
    l.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/16)),scale_top.eventually
    (eventually_ge_atTop (256*60*C/η^2))] with ε s t u y
  intro n p i j D hp ne eq hx d h
  let S := One.rest i j
  have m : share p S = ε := rest_share hp ne eq
  have z := s.pos
  have a : 8*share p S ≤ C*ε := by
    rw [m]; unfold C; linarith [show 0 < 2/α^2*ε by positivity]
  have b : 2*share p S ≤ C*ε*α^2 := by
    rw [m]; unfold C; field_simp; nlinarith
  have A := success_product hp S (m.le.trans s.half) (mul_pos c z) t.le a D
  have B := coarse_sum hp ne ha (by linarith [hx.1,hx.2]) (by linarith [hx.1])
    (m.le.trans s.half) (mul_pos c z) t.le b d
  have H : 1/16 ≤ success p S D := by
    rw [weight_split ne] at h
    have w : 0 ≤ extra p S D := prod_nonneg fun m _ => (m_mem hp D m).1
    have g : mass p D i*mass p D j ≤ 1 := (mul_le_of_le_one_right (m_mem hp D i).1
      (m_mem hp D j).2).trans (m_mem hp D i).2
    have k : (S.card:ℝ) ≤ r := by exact_mod_cast (card_finset_fin_le S)
    change 1/8 ≤ _*extra p S D at h
    linarith only [h,mul_le_of_le_one_left w g,u,A,mul_le_mul_of_nonneg_right k (sqrt_nonneg (60*(C*ε)))]
  let δ := failures p S D
  have p' : 0 ≤ δ := fail_nonneg hp _ _
  have q : 16*√(60*(C*ε)) ≤ η*√(ε*scale ε) := by
    have j' : 0 ≤ scale ε := by linarith [s.low]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos v)).mp y) z.le]
  have w : 0 ≤ ε*scale ε := mul_nonneg z.le (by linarith [s.low])
  apply le_of_mul_le_mul_right _ (show 0 < success p S D by linarith)
  apply B.trans
  change 2*_ * √δ ≤ η*(ε*scale ε+δ)*success p S D
  apply le_trans _ (mul_le_mul_of_nonneg_left H (by positivity))
  have F := sq_nonneg (√(ε*scale ε)-√δ)
  rw [sub_sq,sq_sqrt w,sq_sqrt p'] at F
  linarith only [mul_le_mul_of_nonneg_right q (sqrt_nonneg δ),mul_nonneg v.le F]
end Critical.TwoRow
