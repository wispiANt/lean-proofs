module

public import BollobasScott.RankFourFull.Assembly

@[expose] public section

namespace BollobasScott.RankFour.Full.Chain
noncomputable section
open Finset FiniteSchedule
set_option maxHeartbeats 3200000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {r : V → State V → ℝ} {μ ν : State V → ℝ}

def flux (r : V → State V → ℝ) (μ : State V → ℝ) (s : State V) :=
  ∑ i, (μ (flip i s)*r i (flip i s) - μ s*r i s)

def balanced (r : V → State V → ℝ) (μ : State V → ℝ) := ∀ s, flux r μ s = 0

def simplex (V : Type) [Fintype V] [DecidableEq V] : Set (State V → ℝ) :=
  {μ | (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1}

lemma compact : IsCompact (simplex V) := by
  have eq : simplex V = Set.Icc (fun _ => (0:ℝ)) (fun _ => 1) ∩ {μ | ∑ s, μ s = 1} := by
    ext μ
    constructor
    · rintro ⟨nn,m⟩
      exact ⟨⟨nn,fun s => (single_le_sum (f := μ) (fun t _ => nn t) (mem_univ s)).trans m.le⟩,m⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum _ fun _ _ => continuous_apply _) continuous_const)

lemma flip_sum (i : V) (f : State V → ℝ) : ∑ s, f (flip i s) = ∑ s, f s :=
  Equiv.sum_comp (⟨flip i,flip i,flip_twice i,flip_twice i⟩ : Equiv (State V) (State V)) f

lemma flux_sum (r : V → State V → ℝ) (μ : State V → ℝ) : ∑ s, flux r μ s = 0 := by
  unfold flux
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_sub_distrib,sub_eq_zero]
  exact flip_sum i (fun s => μ s * r i s)

lemma flux_linear (r : V → State V → ℝ) (μ ν : State V → ℝ) (a b : ℝ) (s : State V) :
    flux r (fun t => a*μ t+b*ν t) s = a*flux r μ s + b*flux r ν s := by
  simp only [flux,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma duality (l B : V → ℝ) (u μ f : State V → ℝ) :
    mean μ (gen l B u f) = ∑ s, flux (jump l B u) μ s * f s := by
  simp only [mean,gen,flux,mul_sum,sum_mul]
  rw [sum_comm,sum_comm (s := univ) (t := (univ : Finset V))]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sub,sub_mul,sum_sub_distrib]
  congr 1
  have e := flip_sum i (fun s => μ s * jump l B u i s * f (flip i s))
  simp only [flip_twice] at e
  rw [e]
  exact sum_congr rfl fun _ _ => by ring
  exact sum_congr rfl fun _ _ => by ring

lemma invariance {l B : V → ℝ} {u : State V → ℝ} (p : μ ∈ simplex V)
    (h : balanced (jump l B u) μ) : Stationary l B u μ := by
  refine ⟨p.1,p.2,fun f => ?_⟩
  rw [duality]
  exact sum_eq_zero fun s _ => by rw [h s,zero_mul]

def error (r : V → State V → ℝ) (μ : State V → ℝ) := ∑ s, |flux r μ s|

lemma update_mem (lo : ∀ i s, 0 < r i s) {K : ℝ} (k : 0 < K)
    (cap : ∀ s, ∑ i, r i s ≤ K) (m : μ ∈ simplex V) :
    (fun s => μ s + flux r μ s / K) ∈ simplex V := by
  constructor
  · intro s
    have p := m.1 s
    have a : 0 ≤ ∑ i, μ (flip i s) * r i (flip i s) :=
      sum_nonneg fun i _ => mul_nonneg (m.1 _) (lo _ _).le
    rw [← neg_le_iff_add_nonneg',le_div_iff₀ k,flux,sum_sub_distrib,← mul_sum]
    linarith only [a,mul_le_mul_of_nonneg_left (cap s) p]
  · simp only [div_eq_mul_inv,sum_add_distrib,← sum_mul,flux_sum,m.2,zero_mul,add_zero]

/-- The unnormalized sum of n successive distributions has flux equal
to the difference of the two endpoints times the step denominator. -/
theorem history (lo : ∀ i s, 0 < r i s) {K : ℝ} (k : 0 < K)
    (cap : ∀ s, ∑ i, r i s ≤ K) (m : μ ∈ simplex V) (n : ℕ) :
    ∃ ν ∈ simplex V, ∃ g : State V → ℝ, (∀ s, 0 ≤ g s) ∧ (∑ s, g s) = n ∧
      ∀ s, flux r g s = K*(ν s - μ s) := by
  induction n with
  | zero => exact ⟨μ,m,fun _ => 0,fun _ => le_rfl,by simp,fun s => by simp [flux]⟩
  | succ n ih =>
    obtain ⟨ν,mv,g,ng,mg,eq⟩ := ih
    refine ⟨_,update_mem lo k cap mv,fun s => g s + ν s,
      fun s => add_nonneg (ng s) (mv.1 s),?_,?_⟩
    · rw [sum_add_distrib,mg,mv.2,Nat.cast_succ]
    intro s
    have p := flux_linear r g ν 1 1 s
    simp only [one_mul] at p
    rw [p,eq]
    linarith only [mul_div_cancel₀ (flux r ν s) k.ne',mul_div_assoc K (flux r ν s) K]

theorem exists_balanced (lo : ∀ i s, 0 < r i s) {K : ℝ} (k : 0 < K)
    (cap : ∀ s, ∑ i, r i s ≤ K) : ∃ μ ∈ simplex V, balanced r μ := by
  classical
  let δ := fun s : State V => if s = (fun _ => 0) then (1:ℝ) else 0
  have md : δ ∈ simplex V := by
    exact ⟨fun s => by unfold δ; split <;> simp,by simp [δ]⟩
  have cont : Continuous (error r) := by
    unfold error flux
    fun_prop
  obtain ⟨μ,m,opt⟩ := compact.exists_isMinOn ⟨δ,md⟩ cont.continuousOn
  refine ⟨μ,m,?_⟩
  suffices error r μ ≤ 0 by
    have zero := le_antisymm this (sum_nonneg (fun _ _ => abs_nonneg _))
    intro s
    exact abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun _ _ => abs_nonneg _)).mp zero s (mem_univ s))
  by_contra! pos
  obtain ⟨n,hn⟩ := exists_nat_gt (2*K / error r μ)
  have a : (0:ℝ) < n := (by positivity : 0 < 2*K / error r μ).trans hn
  obtain ⟨ν,mv,g,ng,mg,eq⟩ := history lo k cap md n
  let y := fun s => (n:ℝ)⁻¹ * g s
  have my : y ∈ simplex V :=
    ⟨fun s => mul_nonneg (by positivity) (ng s),by rw [show ∑ s, y s = _ from
      (mul_sum univ g (n:ℝ)⁻¹).symm,mg,inv_mul_cancel₀ a.ne']⟩
  have small : error r y ≤ (n:ℝ)⁻¹*K * ∑ s, (ν s + δ s) := by
    rw [error,mul_sum]
    refine sum_le_sum fun s _ => ?_
    have id := flux_linear r g g (n:ℝ)⁻¹ 0 s
    simp only [zero_mul,add_zero] at id
    unfold y
    rw [id,eq,← mul_assoc,abs_mul,abs_of_pos (show 0 < (n:ℝ)⁻¹*K by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact abs_le.mpr ⟨by linarith only [mv.1 s],by linarith only [md.1 s]⟩
  rw [sum_add_distrib,mv.2,md.2,mul_assoc] at small
  have q := (le_inv_mul_iff₀ a).mp ((show error r μ ≤ error r y from opt my).trans small)
  linarith only [q,(div_lt_iff₀ pos).mp hn]

end
end BollobasScott.RankFour.Full.Chain
