module

public import Recht.Expansion
public import Recht.Spectral

@[expose] public section

open Matrix Zhang Finset
open scoped MatrixOrder ComplexOrder
namespace Recht
noncomputable section
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {n : ℕ} {m K : Type*} [Fintype m] [DecidableEq m] [RCLike K]
variable {A : Fin n → Mat m K}

lemma parameter (hn : 5 ≤ n) :
    0 < t n ∧ t n ≤ 1/5 ∧ (t n ≤ 1/6 ∨ t n = 1/5) := by
  have h : (5:ℝ) ≤ n := by exact_mod_cast hn
  unfold t
  refine ⟨one_div_pos.mpr (by linarith),
    one_div_le_one_div_of_le (by norm_num) h,?_⟩
  rcases hn.eq_or_lt with e|e
  · subst n; norm_num
  · exact Or.inl (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast e : (6:ℝ) ≤ n))

lemma rate_eq (hn : 5 ≤ n) : rate n = b n * B (t n) := by
  have h : (5:ℝ) ≤ n := by exact_mod_cast hn
  have : (0:ℝ) < n-2 := by linarith
  have : (0:ℝ) < n := by linarith
  unfold rate b B t
  field_simp

lemma TV (ha : ∀ i, 0 ≤ A i) (hs : S A ≤ 1) : 0 ≤ T A - V A := by
  simpa only [herm (ha _),mul_sub,sub_mul,mul_one,sum_sub_distrib,T,V] using
    sum_nonneg (s := univ) (fun i _ => ((cert (sub_nonneg.mpr hs)).sand (A i)).pos)

lemma ST (ha : ∀ i, 0 ≤ A i) (hs : S A ≤ 1) : 0 ≤ S A - T A := by
  unfold S T
  rw [← sum_sub_distrib]
  refine sum_nonneg fun i _ => ?_
  have hi : A i ≤ 1 := (single_le_sum (f := A) (fun j _ => ha j) (mem_univ i)).trans hs
  have hc : Commute (A i) (1-A i) := (Commute.one_right _).sub_right (Commute.refl _)
  simpa [mul_sub] using hc.mul_nonneg (ha i) (sub_nonneg.mpr hi)

def W (A : Fin n → Mat m K) := T A - t n • (S A*S A)

lemma spread (hn : 5 ≤ n) (ha : ∀ i, 0 ≤ A i) :
    Cert (W A) (fun x => ∀ i, A i *ᵥ x = t n • (S A *ᵥ x)) := by
  have h (i) : (A i - t n • S A)ᴴ = A i - t n • S A := by
    simp [sHerm ha,herm (ha i)]
  refine (certSum fun i => Zhang.square (h i)).change ?_ ?_
  · have : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,sum_sub_distrib,← smul_sum,
      ← sum_mul,← mul_sum,sum_const,card_univ,Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ,W,S,T,t]
    match_scalars <;> field_simp; ring
  · intro x hx i
    simpa [sub_mulVec,smul_mulVec,sub_eq_zero] using hx i

def D (r : ℝ) (M : Mat m K) := beta r • (1 : Mat m K) - (1-2*r) • (1-M)

lemma positive (hn : 5 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : S A ≤ 1) :
    Cert (cfc (P (t n)) (S A) - (R A (t n) + (2*t n) • F₃ A - (t n)^2 • F₂ A))
      (fun x => ∀ i, A i *ᵥ (D (t n) (S A) *ᵥ x) =
        t n • (S A *ᵥ (D (t n) (S A) *ᵥ x))) := by
  obtain ⟨_,ht,_⟩ := parameter hn
  have hb := beta_pos ht
  have h : 0 < 1-2*t n := by linarith
  have a := ((spread hn ha).sand (D (t n) (S A))).scale (inv_pos.mpr hb)
  have v := (cert (TV ha hs)).scale h
  have w := ((cert (ST ha hs)).sand (1-S A)).scale (div_pos (pow_pos h 2) hb)
  refine ((a.add v).add w).change ?_ (fun _ hx => hx.1.1)
  rw [P_eval (show IsSelfAdjoint (S A) from sHerm ha)]
  simp only [D,W,R,F₃,F₂,conjTranspose_sub,conjTranspose_smul,star_trivial,
    conjTranspose_one,sHerm ha,mul_sub,sub_mul,add_mul,mul_add,one_mul,mul_one,
    smul_mul_assoc,mul_smul_comm,mul_assoc]
  match_scalars <;> field_simp <;> (try unfold beta) <;> ring

def center (r : ℝ) (M : Mat m K) :=
  (1/(8*(r+1/5))) • (C r • (1 : Mat m K) - (2*L r) • M)

lemma cubic (ha : ∀ i, 0 ≤ A i) {Z : Mat m K} (h : Zᴴ = Z) :
    0 ≤ U A - T A*Z - Z*T A + Z*S A*Z := by
  have e := sum_nonneg (s := univ) (fun i _ => ((cert (ha i)).sand (A i-Z)).pos)
  convert e using 1
  simp only [conjTranspose_sub,h,herm (ha _),mul_sub,sub_mul,sum_sub_distrib,
    ← sum_mul,← mul_sum,S,T,U]
  simp only [mul_assoc,← sum_mul,← mul_sum]
  module

lemma negative (hn : 5 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : S A ≤ 1) :
    0 ≤ cfc (N (t n)) (S A) - (R A (1/5) - (2*(1/5:ℝ)) • F₃ A + (1/5:ℝ)^2 • F₂ A) := by
  have ht := (parameter hn).1
  have he : (center (t n) (S A))ᴴ = center (t n) (S A) := by simp [center,sHerm ha]
  have h := add_nonneg (scalePos (show (0:ℝ) ≤ 1+2/5 by norm_num) (TV ha hs))
    (scalePos (show 0 ≤ 4*(t n+1/5) by positivity) (cubic ha he))
  convert h using 1
  rw [N_eval (show IsSelfAdjoint (S A) from sHerm ha)]
  simp only [center,R,F₃,F₂,pow_two,mul_sub,sub_mul,add_mul,mul_add,one_mul,mul_one,
    smul_mul_assoc,mul_smul_comm,mul_assoc]
  match_scalars <;> field_simp <;> (try simp only [L,C]) <;> ring

theorem analytic (hn : 5 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : S A ≤ 1) : Bounds A := by
  obtain ⟨ht,hu,hc⟩ := parameter hn
  obtain ⟨gp,gn⟩ := gaps (Spos ha) hs ht.le hc
  have hb := bpos hn
  constructor
  · have a := (gp.add (positive hn ha hs)).scale hb
    have g := cert (sub_nonneg.mpr (estimate A hn ha hs (t n)).1)
    refine (a.add g).change ?_ ?_
    · rw [rate_eq hn]; module
    intro x hx i
    obtain ⟨⟨e,f⟩,_⟩ := hx
    have ed : D (t n) (S A) *ᵥ x = beta (t n) • x := by
      simp [D,sub_mulVec,smul_mulVec,e]
    specialize f i
    rw [ed,mulVec_smul,mulVec_smul,e,smul_comm (t n)] at f
    exact (smul_right_injective _ (beta_pos hu).ne') f
  · have a := (gn.add (cert (negative hn ha hs))).scale hb
    have g := cert (sub_nonneg.mpr (estimate A hn ha hs (1/5)).2)
    refine (a.add g).change ?_ (fun _ hx => hx.1.1)
    rw [rate_eq hn]
    module
