module

public import Recht.Analytic
public import Recht.Four

@[expose] public section

open Matrix Zhang Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Recht
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {n : ℕ} {m K : Type*} [Fintype m] [DecidableEq m] [RCLike K]
variable {A : Fin n → Mat m K}

theorem normalized (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : S A ≤ 1) : Bounds A := by
  rcases hn.eq_or_lt with h | h
  · subst n; exact Four.bounds ha hs
  · exact analytic h ha hs

lemma rate_pos (hn : 4 ≤ n) : 0 < rate n := by
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0:ℝ) < n-1 := by linarith
  have h2 : (0:ℝ) < n-2 := by linarith
  have h3 : (0:ℝ) < n-3 := by linarith
  have h0 : (0:ℝ) < n := by linarith
  unfold rate
  positivity

lemma Bounds.hermF (h : Bounds A) : (F₄ A).IsHermitian := by
  have g := herm h.upper.pos
  simp only [conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_one] at g
  exact sub_right_inj.mp g

lemma Bounds.ends (h : Bounds A) {r : ℝ} (hr : r ∈ spectrum ℝ (F₄ A)) :
    -rate n < r ∧ r ≤ rate n := by
  have hf : IsSelfAdjoint (F₄ A) := h.hermF
  have lo : -rate n ≤ r := (algebraMap_le_iff_le_spectrum hf).mp (by
    rw [Algebra.algebraMap_eq_smul_one,neg_smul,neg_le_iff_add_nonneg,add_comm]
    exact h.lower.pos) r hr
  refine ⟨lo.lt_of_ne ?_,(le_algebraMap_iff_spectrum_le hf).mp ?_ r hr⟩
  · rintro rfl
    obtain ⟨x,hx,e⟩ := mem_iff.mp hr
    exact hx (h.lower.kill x (by rw [add_mulVec,smul_mulVec,one_mulVec,e,neg_smul,add_neg_cancel]))
  · rw [Algebra.algebraMap_eq_smul_one]
    exact sub_nonneg.mp h.upper.pos

lemma Bounds.norm (h : Bounds A) (hn : 4 ≤ n) : ‖F₄ A‖ ≤ rate n := by
  rw [norm_eig h.hermF,pi_norm_le_iff_of_nonneg (rate_pos hn).le]
  intro i
  rw [Function.comp_apply,RCLike.norm_ofReal,abs_le]
  have e := h.ends (h.hermF.eigenvalues_mem_spectrum_real i)
  exact ⟨e.1.le,e.2⟩

omit [DecidableEq m] in
lemma common_eigen (hn : 4 ≤ n) {x : m → K} (hx : Common A x) :
    F₄ A *ᵥ x = rate n • x := by
  unfold Common at hx
  have g (i j k l : Fin n) : (A i * A j * A k * A l) *ᵥ x = (1/(n:ℝ))^4 • x := by
    simp only [← mulVec_mulVec,hx,mulVec_smul]
    module
  have hc (j k : Fin n) (hk : k ∈ rest j) : (both j k).card = n-2 := by
    rw [both,card_erase_of_mem hk,rest,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have hi (j k : Fin n) (hk : k ∈ rest j) (i : Fin n) (hi : i ∈ both j k) :
      ((both j k).erase i).card = n-3 := by rw [card_erase_of_mem hi,hc j k hk]; omega
  rw [F₄,ifFour]
  simp only [sum_mulVec,g,sum_const]
  have e (j k : Fin n) (hk : k ∈ rest j) :
      (∑ i ∈ both j k, ((both j k).erase i).card • ((1/(n:ℝ))^4 • x)) =
      (n-2) • ((n-3) • ((1/(n:ℝ))^4 • x)) := by
    rw [sum_congr rfl (fun i h => congrArg (fun a : ℕ => a • ((1/(n:ℝ))^4 • x))
      (hi j k hk i h)),sum_const,hc j k hk]
  have h0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have er (j : Fin n) : (rest j).card = n-1 := by simp [rest]
  conv_lhs =>
    arg 2; ext j
    rw [sum_congr rfl (e j),sum_const,er j]
  simp only [sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,rate,
    Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 3 ≤ n),Nat.cast_one,Nat.cast_ofNat]
  match_scalars
  field_simp

lemma Bounds.equality (h : Bounds A) (hn : 4 ≤ n) :
    ‖F₄ A‖ = rate n ↔ ∃ x, x ≠ 0 ∧ Common A x := by
  constructor
  · intro he
    by_contra bad
    suffices g : ‖F₄ A‖ < rate n from g.ne he
    rw [norm_eig h.hermF,pi_norm_lt_iff (rate_pos hn)]
    intro i
    rw [Function.comp_apply,RCLike.norm_ofReal,abs_lt]
    have hi := h.hermF.eigenvalues_mem_spectrum_real i
    have e := h.ends hi
    refine ⟨e.1,e.2.lt_of_ne fun eq => ?_⟩
    rw [eq] at hi
    obtain ⟨x,hx,ex⟩ := mem_iff.mp hi
    exact bad ⟨x,hx,h.upper.kill x (by
      rw [sub_mulVec,smul_mulVec,one_mulVec,ex,sub_self])⟩
  · rintro ⟨x,hx,ex⟩
    have hi : rate n ∈ spectrum ℝ (F₄ A) := mem_iff.mpr ⟨x,hx,common_eigen hn ex⟩
    exact (h.norm hn).antisymm ((le_abs_self _).trans (eig_le h.hermF hi))

/-- The zero sum includes the zero-dimensional case. Otherwise a common top
direction for the sum must split its eigenvalue equally among all inputs. -/
def Extremal (A : Fin n → Mat m K) :=
  S A = 0 ∨ ∃ x : m → K, x ≠ 0 ∧ ∀ i, A i *ᵥ x = (‖S A‖ / n) • x

theorem norm_and_equality (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) :
    ‖F₄ A‖ ≤ rate n * ‖S A‖^4 ∧ (‖F₄ A‖ = rate n * ‖S A‖^4 ↔ Extremal A) := by
  by_cases hz : S A = 0
  · have h (i) : A i = 0 := le_antisymm
      ((single_le_sum (f := A) (fun j _ => ha j) (mem_univ i)).trans hz.le) (ha i)
    have z : F₄ A = 0 := by simp [F₄,h]
    simp [z,Extremal,hz]
  have hp := norm_pos_iff.mpr hz
  let Y := fun i => ‖S A‖⁻¹ • A i
  have hs : S Y ≤ 1 := by
    have g := scalePos (inv_pos.mpr hp).le (sub_nonneg.mpr (le_norm (Spos ha).posSemidef.isHermitian))
    rw [smul_sub,inv_smul_smul₀ hp.ne',sub_nonneg] at g
    simpa only [Y,S,← smul_sum] using g
  have h := normalized hn (fun i => scalePos (inv_pos.mpr hp).le (ha i)) hs
  have e : ‖F₄ Y‖ = ‖F₄ A‖ / ‖S A‖^4 := by
    unfold Y
    rw [F_scale,norm_real,Real.norm_of_nonneg (by positivity),inv_pow,div_eq_inv_mul]
  have h1 : ‖F₄ Y‖ ≤ rate n := h.norm hn
  have h2 : ‖F₄ Y‖ = rate n ↔ ∃ x, x ≠ 0 ∧ Common Y x := h.equality hn
  rw [e,div_le_iff₀ (by positivity)] at h1
  rw [e,div_eq_iff (by positivity)] at h2
  refine ⟨h1,h2.trans ?_⟩
  rw [Extremal,or_iff_right hz]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  unfold Common Y
  apply forall_congr'
  intro i
  rw [smul_mulVec,inv_smul_eq_iff₀ hp.ne',smul_smul,mul_one_div]
