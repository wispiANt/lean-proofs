module

public import FixedProof.Packets.OnePacket
public import FixedProof.Packets.Perturb
public import Mathlib.Analysis.Complex.Liouville
public import FixedProof.LastTools.Indep

@[expose] public section

/-!
# Comparison of joint laws on words

`compare`: if a row is read at `(x', y')` instead of `(x, y)`, `y' - x' = y - x`, the correlation with an observation of
other rows changes by `O(τ η (|x - x'| + |y - y'|))`. The same with an additive weight.
-/

open Finset LastTools

set_option linter.unusedSectionVars false

namespace Packets

/-- the joint kernel of two functions of an outcome -/
def fib {Ω X Y : Type*} [Fintype Ω] [DecidableEq X] [DecidableEq Y] (w : Ω → ℂ) (A : Ω → X) (B : Ω → Y) (x : X) (y : Y) : ℂ :=
  ∑ ω, if A ω = x ∧ B ω = y then w ω else 0

lemma form_fib {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (w : Ω → ℂ)
    (A : Ω → X) (B : Ω → Y) (a : X → ℂ) (b : Y → ℂ) : form (fib w A B) a b = ∑ ω, w ω * (a (A ω) * b (B ω)) := by
  simp only [form, fib, sum_mul]
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [Fintype.sum_eq_single (A ω) fun x hx => sum_eq_zero fun y _ => by simp [hx.symm],
    Fintype.sum_eq_single (B ω) fun y hy => by simp [hy.symm]]
  simp; ring

lemma fib_prod {ι Ω X Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq X] [DecidableEq Y]
    (w : ι → Ω → ℂ) (A : Ω → X) (B : Ω → Y) (x : ι → X) (y : ι → Y) :
    ∏ p, fib (w p) A B (x p) (y p) =
      fib (fun ω : ι → Ω => ∏ p, w p (ω p)) (fun ω p => A (ω p)) (fun ω p => B (ω p)) x y := by
  simp only [fib]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : (fun p => A (ω p)) = x ∧ (fun p => B (ω p)) = y
  · rw [ite_eq_left h]
    refine prod_congr rfl fun p _ => ?_
    rw [ite_eq_left ⟨congrFun h.1 p, congrFun h.2 p⟩]
  · rw [ite_eq_right h]
    have : ∃ p, ¬(A (ω p) = x p ∧ B (ω p) = y p) := by
      by_contra hc; push Not at hc
      exact h ⟨funext fun p => (hc p).1, funext fun p => (hc p).2⟩
    obtain ⟨p, hp⟩ := this
    exact prod_eq_zero (mem_univ p) (ite_eq_right hp)

/-- the image of a weight -/
def push {Ω X : Type*} [Fintype Ω] [DecidableEq X] (w : Ω → ℝ) (A : Ω → X) (x : X) : ℝ := ∑ ω, if A ω = x then w ω else 0

lemma sum_push {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X] (w : Ω → ℝ) (A : Ω → X) (g : X → ℝ) :
    ∑ x, push w A x * g x = ∑ ω, w ω * g (A ω) := by
  simp only [push, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [Fintype.sum_eq_single (A ω) fun x hx => by simp [hx.symm]]; simp

lemma push_prod {ι Ω X : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq X] (w : ι → Ω → ℝ) (A : Ω → X)
    (x : ι → X) : ∏ p, push (w p) A (x p) = push (fun ω : ι → Ω => ∏ p, w p (ω p)) (fun ω p => A (ω p)) x := by
  simp only [push]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : (fun p => A (ω p)) = x
  · rw [ite_eq_left h]
    exact prod_congr rfl fun p _ => ite_eq_left (congrFun h p)
  · rw [ite_eq_right h]
    obtain ⟨p, hp⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ p) (ite_eq_right hp)

lemma push_nonneg {Ω X : Type*} [Fintype Ω] [DecidableEq X] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (A : Ω → X) (x : X) :
    0 ≤ push w A x := sum_nonneg fun ω _ => by split_ifs <;> simp [hw]

lemma cmu_push {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X] (w : Ω → ℝ) (A : Ω → X) (g : X → ℂ) :
    cmu (push w A) g = ∑ ω, w ω • g (A ω) := by
  simp only [cmu, push, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [Fintype.sum_eq_single (A ω) fun x hx => by simp [hx.symm]]; simp

variable {r N : ℕ} [NeZero r]

section one
variable {η a : ℝ} {v : Fin r → ℝ} {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜] {see : Out r N → 𝒜}
  {E : Finset (Fin r)} {i l : Fin r}

lemma nrm_push (f : 𝒜 → ℂ) : nrm (push (wt η v) see) f = nA η v fun ω => f (see ω) := by
  rw [nrm, nA, sum_push (wt η v) see fun x => ‖f x‖ ^ 2]

/-- the law of a letter as image -/
lemma push_rd (h : Small r N η a v) {x y : ℤ} (hx : |x| ≤ N) (hy : |y| ≤ N) :
    push (wt η v) (rd (N := N) i x y) = law η v (y - x) := by
  funext j
  have := sum_rd (N := N) (by have := h.hr; omega) η h.hv i hx hy fun l => if l = j then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at this
  rw [push, this, law]; push_cast; ring

/-- the weight `1 + λ U` -/
noncomputable def wU (η : ℝ) (v : Fin r → ℝ) (z : ℂ) (U : Out r N → ℝ) (ω : Out r N) : ℂ := wt η v ω * (1 + z * U ω)

lemma sum_wt_norm_le (h : Small r N η a v) {F : Out r N → ℂ} {U : Out r N → ℝ} {u : ℝ} (hU : ∀ ω, |U ω| ≤ u) :
    ‖∑ ω, wt η v ω • ((U ω : ℂ) * F ω)‖ ≤ u * nA η v F := by
  have hu : 0 ≤ u := (abs_nonneg _).trans (hU (1, none))
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hu (nA_nonneg _ _ _)) |>.2
  refine (norm_sq_sum_le univ (fun ω _ => h.wt_nonneg ω) (sum_wt_one η v) _).trans ?_
  rw [mul_pow, h.nA_sq, mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have := pow_le_pow_left₀ (abs_nonneg _) (hU ω) 2
  rw [sq_abs] at this
  nlinarith [mul_nonneg (h.wt_nonneg ω) (sq_nonneg ‖F ω‖)]

lemma nA_rd (h : Small r N η a v) {x y : ℤ} (hx : |x| ≤ N) (hy : |y| ≤ N) (ψ : Fin r → ℂ) :
    nA (N := N) η v (fun ω => ψ (rd i x y ω)) = nB η v (y - x) ψ := by
  rw [← nrm_push, push_rd h hx hy]; rfl

lemma block_K (h : Small r N η a v) (ha : a ≤ 1 / 8) (hs : ∀ f : 𝒜 → ℂ, Adm E i l fun ω => f (see ω)) {x y : ℤ}
    (hx : |x| ≤ N) (hy : |y| ≤ N) {U : Out r N → ℝ} (hU : ∀ ω, |U ω| ≤ a) (hU0 : ∑ ω, wt η v ω * U ω = 0) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    Block (push (wt η v) see) (law η v (y - x)) (fib (wU η v z U) see (rd i x y)) 1 a a (7 / 8) := by
  have e0 : ∀ f ψ, form (fib (wU η v z U) see (rd i x y)) f ψ = ∑ ω, wt η v ω • (f (see ω) * ψ (rd i x y ω)) +
      z * ∑ ω, wt η v ω • ((U ω : ℂ) * (f (see ω) * ψ (rd i x y ω))) := by
    intro f ψ
    rw [form_fib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    simp only [wU, Complex.real_smul]; ring
  have hyx : |y - x| ≤ 2 * N := by rw [abs_le] at *; omega
  have ha0 := h.a_nonneg
  constructor
  · rw [e0]
    have h1 : ∑ ω : Out r N, (wt η v ω : ℂ) = 1 := by exact_mod_cast sum_wt_one η v
    have h2 : ∑ ω : Out r N, (wt η v ω : ℂ) * U ω = 0 := by exact_mod_cast hU0
    simp [h1, h2]
  · intro ψ hψ
    rw [e0]
    have h1 : ∑ ω : Out r N, wt η v ω • ((1 : ℂ) * ψ (rd i x y ω)) = 0 := by
      simp only [one_mul]
      rw [← cmu_push (wt η v) (rd i x y) ψ, push_rd h hx hy]; exact hψ
    rw [h1, zero_add, norm_mul]
    simp only [one_mul]
    have := sum_wt_norm_le h (F := fun ω => ψ (rd i x y ω)) hU
    rw [nA_rd h hx hy] at this
    calc _ ≤ 1 * (a * nB η v (y - x) ψ) := mul_le_mul hz this (norm_nonneg _) zero_le_one
      _ = a * nrm (law η v (y - x)) ψ := by rw [one_mul]; rfl
  · intro f hf
    rw [e0]
    simp only [mul_one]
    rw [← cmu_push (wt η v) see f, hf, zero_add, norm_mul, nrm_push]
    calc _ ≤ 1 * (a * nA η v fun ω => f (see ω)) :=
          mul_le_mul hz (sum_wt_norm_le h hU) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · intro f ψ hf hψ
    rw [e0, nrm_push]
    have c1 := corr h (hs f) hyx (ψ := ψ) (by simpa [cmu] using hψ)
    have c2 : ‖∑ ω, wt η v ω • ((U ω : ℂ) * (f (see ω) * ψ (rd i x y ω)))‖ ≤
        a * ((nA η v fun ω => f (see ω)) * nB η v (y - x) ψ) := by
      have t1 := cs_weight (ν := wt η v) h.wt_nonneg (fun ω => (U ω : ℂ) * f (see ω)) (fun ω => ψ (rd i x y ω))
      have t2 : √(∑ ω, wt η v ω * ‖(U ω : ℂ) * f (see ω)‖ ^ 2) ≤ a * nA η v fun ω => f (see ω) := by
        refine Real.sqrt_le_iff.2 ⟨mul_nonneg ha0 (nA_nonneg _ _ _), ?_⟩
        rw [mul_pow, h.nA_sq, mul_sum]
        refine sum_le_sum fun ω _ => ?_
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) (hU ω) 2
        nlinarith [mul_nonneg (h.wt_nonneg ω) (sq_nonneg ‖f (see ω)‖)]
      rw [← nA_rd (N := N) (i := i) h hx hy, ← mul_assoc]
      refine le_trans (le_of_eq ?_) (t1.trans (mul_le_mul_of_nonneg_right t2 (Real.sqrt_nonneg _)))
      congr 1
      exact sum_congr rfl fun ω _ => by rw [Complex.real_smul]; ring
    have h0 : 0 ≤ (nA η v fun ω => f (see ω)) * nB η v (y - x) ψ := mul_nonneg (nA_nonneg _ _ _) (nB_nonneg _ _ _ _)
    calc _ ≤ 3 / 4 * ((nA η v fun ω => f (see ω)) * nB η v (y - x) ψ) +
          1 * (a * ((nA η v fun ω => f (see ω)) * nB η v (y - x) ψ)) := by
          refine (norm_add_le _ _).trans (add_le_add c1 ?_)
          rw [norm_mul]; exact mul_le_mul hz c2 (norm_nonneg _) zero_le_one
      _ ≤ 7 / 8 * ((nA η v fun ω => f (see ω)) * nB η v (y - x) ψ) := by nlinarith
      _ = _ := by rw [mul_assoc]; rfl

lemma block_D (h : Small r N η a v) (ha : a ≤ 1 / 8) (hs : ∀ f : 𝒜 → ℂ, Adm E i l fun ω => f (see ω))
    {x y x' y' : ℤ} (hx : |x| ≤ N) (hy : |y| ≤ N) (hx' : |x'| ≤ N) (hy' : |y'| ≤ N) (hd : y' - x' = y - x)
    {U : Out r N → ℝ} (hU : ∀ ω, |U ω| ≤ a) {z : ℂ} (hz : ‖z‖ ≤ 1)
    {H a0 : ℝ} (hH : ((x - x').natAbs + (y - y').natAbs : ℝ) ≤ H) (ha0 : a ≤ a0) :
    Block (push (wt η v) see) (law η v (y - x))
      (fun s t => fib (wU η v z U) see (rd i x' y') s t - fib (wU η v z U) see (rd i x y) s t) 0
      (a * (16 * r.factorial * a0 * η * H)) (a * (16 * r.factorial * a0 * η * H)) (16 * r.factorial * a0 * η * H) := by
  set m : ℝ := (x - x').natAbs + (y - y').natAbs with hm
  have e0 : ∀ f ψ, form (fun s t => fib (wU η v z U) see (rd i x' y') s t - fib (wU η v z U) see (rd i x y) s t) f ψ =
      ∑ ω, wt η v ω • ((1 + z * U ω) * f (see ω) * (ψ (rd i x' y' ω) - ψ (rd i x y ω))) := by
    intro f ψ
    have : form (fun s t => fib (wU η v z U) see (rd i x' y') s t - fib (wU η v z U) see (rd i x y) s t) f ψ =
        form (fib (wU η v z U) see (rd i x' y')) f ψ - form (fib (wU η v z U) see (rd i x y)) f ψ := by
      simp only [form, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [this, form_fib, form_fib, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    simp only [wU, Complex.real_smul]; ring
  have hyx : |y - x| ≤ 2 * N := by rw [abs_le] at *; omega
  have h0 := h.a_nonneg
  have h00 := h0.trans ha0
  have hη := h.hη
  have hm0 : 0 ≤ m := by positivity
  have hmH : a * η * m ≤ a0 * η * H := by gcongr
  have hH0 := hm0.trans hH
  constructor
  · rw [e0]; simp
  · intro ψ hψ
    rw [e0]
    have h1 : ∑ ω : Out r N, wt η v ω • ((1 : ℂ) * (1 : ℂ) * (ψ (rd i x' y' ω) - ψ (rd i x y ω))) = 0 := by
      simp only [one_mul, smul_sub, sum_sub_distrib]
      rw [← cmu_push (wt η v) (rd i x y) ψ, ← cmu_push (wt η v) (rd i x' y') ψ, push_rd h hx hy, push_rd h hx' hy', hd,
        sub_self]
    have h2 : ∑ ω : Out r N, wt η v ω • ((1 + z * U ω) * 1 * (ψ (rd i x' y' ω) - ψ (rd i x y ω))) =
        z * ∑ ω, wt η v ω • ((U ω : ℂ) * 1 * (ψ (rd i x' y' ω) - ψ (rd i x y ω))) := by
      have : ∑ ω : Out r N, wt η v ω • ((1 + z * U ω) * 1 * (ψ (rd i x' y' ω) - ψ (rd i x y ω))) =
          ∑ ω : Out r N, wt η v ω • ((1 : ℂ) * (1 : ℂ) * (ψ (rd i x' y' ω) - ψ (rd i x y ω))) +
          z * ∑ ω, wt η v ω • ((U ω : ℂ) * 1 * (ψ (rd i x' y' ω) - ψ (rd i x y ω))) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun ω _ => ?_
        simp only [Complex.real_smul]; ring
      rw [this, h1, zero_add]
    rw [h2, norm_mul]
    have c := change (x' := x') (y' := y') h (hs fun _ => 1) hyx ψ (U := fun ω => (U ω : ℂ)) h0
      (fun ω => by rw [Complex.norm_real]; exact hU ω)
    have n1 : nA η v (fun ω : Out r N => (1 : ℂ)) = 1 := by simp [nA, sum_wt_one]
    rw [n1, one_mul, ← hm] at c
    calc _ ≤ 1 * (8 * r.factorial * a * η * m * a * nB η v (y - x) ψ) := mul_le_mul hz c (norm_nonneg _) zero_le_one
      _ = 8 * r.factorial * (a * η * m) * (a * nB η v (y - x) ψ) := by ring
      _ ≤ 16 * r.factorial * (a0 * η * H) * (a * nB η v (y - x) ψ) := by
          have := nB_nonneg η v (y - x) ψ
          gcongr; norm_num
      _ = a * (16 * r.factorial * a0 * η * H) * nB η v (y - x) ψ := by ring
  · intro f _
    rw [e0]
    simp only [sub_self, mul_zero, smul_zero, sum_const_zero, norm_zero]
    have := nrm_nonneg (push (wt η v) see) f
    positivity
  · intro f ψ _ _
    rw [e0, nrm_push]
    have hU2 : ∀ ω, ‖1 + z * (U ω : ℂ)‖ ≤ 2 := by
      intro ω
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_real]
      have : ‖z‖ * ‖U ω‖ ≤ 1 * a := mul_le_mul hz (hU ω) (norm_nonneg _) zero_le_one
      linarith
    have c := change (x' := x') (y' := y') h (hs f) hyx ψ (by norm_num) hU2
    rw [← hm] at c
    refine c.trans ?_
    have h3 : 0 ≤ (nA η v fun ω => f (see ω)) * nB η v (y - x) ψ := mul_nonneg (nA_nonneg _ _ _) (nB_nonneg _ _ _ _)
    calc _ = 16 * r.factorial * (a * η * m) * ((nA η v fun ω => f (see ω)) * nB η v (y - x) ψ) := by ring
      _ ≤ 16 * r.factorial * (a0 * η * H) * ((nA η v fun ω => f (see ω)) * nB η v (y - x) ψ) := by gcongr
      _ = _ := by rw [show nrm (law η v (y - x)) ψ = nB η v (y - x) ψ from rfl]; ring

end one

section word
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- mean over the outcomes of all packets -/
noncomputable abbrev EW (N : ℕ) (η : ℝ) (v : ι → Fin r → ℝ) (F : (ι → Out r N) → ℝ) : ℝ :=
  imean (fun p => wt (N := N) η (v p)) F

variable {η a0 S : ℝ} {a : ι → ℝ} {v : ι → Fin r → ℝ} {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜] {see : Out r N → 𝒜}
  {E : Finset (Fin r)} {i l : Fin r}

lemma nrm_word {X : Type*} [Fintype X] [DecidableEq X] (A : Out r N → X) (α : (ι → X) → ℝ) :
    nrm (fun x : ι → X => ∏ p, push (wt η (v p)) A (x p)) (fun x => (α x : ℂ)) =
      √(EW N η v fun ω => α (fun p => A (ω p)) ^ 2) := by
  have : (fun x : ι → X => ∏ p, push (wt η (v p)) A (x p)) =
      push (fun ω : ι → Out r N => ∏ p, wt η (v p) (ω p)) (fun ω p => A (ω p)) := by
    funext x; exact push_prod (fun p => wt η (v p)) A x
  rw [this, nrm, sum_push (fun ω : ι → Out r N => ∏ p, wt η (v p) (ω p)) (fun ω p => A (ω p)) fun x => ‖(α x : ℂ)‖ ^ 2]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

/-- the constant in `compare` -/
noncomputable def cmpC (r : ℕ) (S : ℝ) : ℝ := 1024 * r.factorial * Real.exp (64 * S)

/-- **Comparison (A)**, with and without an additive weight. -/
theorem compare (h : ∀ p, Small r N η (a p) (v p)) (ha : ∀ p, a p ≤ a0) (ha8 : a0 ≤ 1 / 8) (hS : ∑ p, a p ^ 2 ≤ S)
    (hs : ∀ f : 𝒜 → ℂ, Adm E i l fun ω => f (see ω)) {x y x' y' : ℤ} (hx : |x| ≤ N) (hy : |y| ≤ N) (hx' : |x'| ≤ N)
    (hy' : |y'| ≤ N) (hd : y' - x' = y - x) {H : ℝ} (hH : ((x - x').natAbs + (y - y').natAbs : ℝ) ≤ H)
    (hH1 : 0 < a0 * η * H) (hH2 : 16 * r.factorial * a0 * η * H < 1 / 16) (α : (ι → 𝒜) → ℝ) (β : (ι → Fin r) → ℝ)
    {U : ι → Out r N → ℝ} (hU : ∀ p ω, |U p ω| ≤ a p) (hU0 : ∀ p, ∑ ω, wt η (v p) ω * U p ω = 0) :
    |EW N η v fun ω => α (fun p => see (ω p)) * (β (fun p => rd i x' y' (ω p)) - β (fun p => rd i x y (ω p)))| ≤
        cmpC r S * (a0 * η * H) * (√(EW N η v fun ω => α (fun p => see (ω p)) ^ 2) *
          √(EW N η v fun ω => β (fun p => rd i x y (ω p)) ^ 2)) ∧
      |EW N η v fun ω => (∑ p, U p (ω p)) *
          (α (fun p => see (ω p)) * (β (fun p => rd i x' y' (ω p)) - β (fun p => rd i x y (ω p))))| ≤
        cmpC r S * (a0 * η * H) * (√(EW N η v fun ω => α (fun p => see (ω p)) ^ 2) *
          √(EW N η v fun ω => β (fun p => rd i x y (ω p)) ^ 2)) := by
  set M := cmpC r S * (a0 * η * H) * (√(EW N η v fun ω => α (fun p => see (ω p)) ^ 2) *
          √(EW N η v fun ω => β (fun p => rd i x y (ω p)) ^ 2)) with hM
  set Φ : (ι → Out r N) → ℝ := fun ω =>
    α (fun p => see (ω p)) * (β (fun p => rd i x' y' (ω p)) - β (fun p => rd i x y (ω p))) with hΦ
  set P : ℂ → ℂ := fun z => ∑ ω : ι → Out r N, (∏ p, wU η (v p) z (U p) (ω p)) * (Φ ω : ℂ) with hP
  have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have hyx : |y - x| ≤ 2 * N := by rw [abs_le] at *; omega
  have bd : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖P z‖ ≤ M := by
    intro z hz
    have hν : ∀ p : ι, law η (v p) (y - x) = push (wt η (v p)) (rd (N := N) i x y) := fun p => (push_rd (h p) hx hy).symm
    have key := perturb (μ := fun p => push (wt η (v p)) see) (ν := fun p => law η (v p) (y - x))
      (fun p => push_nonneg (h p).wt_nonneg see)
      (fun p => by have := sum_push (wt η (v p)) see fun _ => 1; simpa [sum_wt_one] using this)
      (fun p => (h p).law_pos hyx) (fun p => (h p).law_sum _)
      (K := fun p => fib (wU η (v p) z (U p)) see (rd i x y))
      (D := fun p s t => fib (wU η (v p) z (U p)) see (rd i x' y') s t - fib (wU η (v p) z (U p)) see (rd i x y) s t)
      (ε := a) (ρ := 7 / 8) (h := 16 * r.factorial * a0 * η * H) (S := S) (fun p => (h p).a_nonneg) (by norm_num)
      (by norm_num) (by have := mul_pos (mul_pos (by norm_num : (0:ℝ) < 16) hfac) hH1; linarith)
      (by linarith) hS (fun p => block_K (h p) ((ha p).trans ha8) hs hx hy (hU p) (hU0 p) hz)
      (fun p => block_D (h p) ((ha p).trans ha8) hs hx hy hx' hy' hd (hU p) hz hH (ha p))
      (fun x => (α x : ℂ)) (fun x => (β x : ℂ))
    have e1 : ∀ x1 y1, (fun p => fib (wU η (v p) z (U p)) see (rd i x1 y1)) = fun p => fib (wU η (v p) z (U p)) see
      (rd (N := N) i x1 y1) := fun _ _ => rfl
    simp only [add_sub_cancel, fib_prod] at key
    rw [form_fib, form_fib, ← sum_sub_distrib] at key
    simp only [hν] at key
    rw [nrm_word see α, nrm_word (rd i x y) β] at key
    refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
    · congr 1
      refine sum_congr rfl fun ω _ => ?_
      simp only [hΦ]; push_cast; ring
    · rw [hM, cmpC, show 8 * S / (1 - 7 / 8) = 64 * S by ring]; ring
  constructor
  · have := bd 0 (by simp)
    have e : P 0 = ((EW N η v Φ : ℝ) : ℂ) := by simp [hP, wU, imean]
    rwa [e, Complex.norm_real] at this
  · have hder : HasDerivAt P (∑ ω : ι → Out r N, (∑ p, (∏ q ∈ univ.erase p, wU η (v q) 0 (U q) (ω q)) *
        (wt η (v p) (ω p) * U p (ω p) : ℂ)) * (Φ ω : ℂ)) 0 := by
      refine HasDerivAt.fun_sum fun ω _ => HasDerivAt.mul_const ?_ _
      have := HasDerivAt.fun_finsetProd (u := univ) (f := fun p z => wU η (v p) z (U p) (ω p))
        (f' := fun p => (wt η (v p) (ω p) * U p (ω p) : ℂ)) (x := (0 : ℂ)) fun p _ => by
          unfold wU
          have := (((hasDerivAt_id (0 : ℂ)).mul_const (U p (ω p) : ℂ)).const_add 1).const_mul (wt η (v p) (ω p) : ℂ)
          simpa using this
      simpa [smul_eq_mul] using this
    have hd : Differentiable ℂ P := by
      intro z; simp only [hP, wU]; fun_prop
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1) one_pos hd.diffContOnCl
      fun z hz => bd z (by rw [mem_sphere_zero_iff_norm] at hz; exact hz.le)
    rw [hder.deriv, div_one] at this
    have e : ∑ ω : ι → Out r N, (∑ p, (∏ q ∈ univ.erase p, wU η (v q) 0 (U q) (ω q)) *
        (wt η (v p) (ω p) * U p (ω p) : ℂ)) * (Φ ω : ℂ) =
        ((EW N η v fun ω => (∑ p, U p (ω p)) * Φ ω : ℝ) : ℂ) := by
      simp only [imean, Complex.ofReal_sum]
      refine sum_congr rfl fun ω _ => ?_
      have : ∀ p, (∏ q ∈ univ.erase p, wU η (v q) 0 (U q) (ω q)) * (wt η (v p) (ω p) * U p (ω p) : ℂ) =
          (∏ q, (wt η (v q) (ω q) : ℂ)) * U p (ω p) := by
        intro p
        rw [← prod_erase_mul univ _ (mem_univ p)]
        simp only [wU, zero_mul, add_zero, mul_one]; ring
      simp only [this, ← mul_sum]
      push_cast; ring
    rwa [e, Complex.norm_real] at this

end word

end Packets
