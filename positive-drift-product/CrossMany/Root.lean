module
public import CrossMany.Statements
public import Unequal.Estimates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
@[expose] public section
noncomputable section
open Finset Real Unequal
namespace CrossMany
variable {r : ℕ} {p : Fin r → ℝ} {x z : ℝ}

theorem factors (p : Fin r → ℝ) (x : ℝ) :
    (∏ i, (p i + (1-p i)*x)) = ∏ i, (1-(1-x)*(1-p i)) :=
  prod_congr rfl fun _ _ => by ring

-- Strict chord argument adapted from Unequal.section_root.
theorem root_barrier (hr : 2 ≤ r) (hp : Valid p) (hx : Root p x)
    (z1 : z < 1) (hz : z ≤ ∏ i, (p i+(1-p i)*z)) : z ≤ x := by
  let q := fun i => 1-p i
  have h0 (i) : 0 < q i := sub_pos.mpr (hp i).2
  have h1 (i) : q i < 1 := sub_lt_self _ (hp i).1
  obtain ⟨x0,x1,ex⟩ := hx
  rw [factors] at hz ex
  change z ≤ ∏ i, (1-(1-z)*q i) at hz
  change ∏ i, (1-(1-x)*q i) = x at ex
  by_contra! lt
  have hy : 0 < 1-x := by linarith
  have hy' : 1-x < 1 := by linarith
  let θ := (1-z)/(1-x)
  have t0 : 0 < θ := div_pos (by linarith) hy
  have t1 : θ < 1 := (div_lt_one hy).mpr (by linarith)
  have te : θ*(1-x) = 1-z := div_mul_cancel₀ _ hy.ne'
  let i : Fin r := ⟨0, by omega⟩
  let J := (univ : Finset (Fin r)).erase i
  let Q := ∏ j ∈ J, (1-(1-x)*q j)
  have ch := chord (J := J) (q := q) t0.le t1.le hy hy' (fun j _ => h0 j) (fun j _ => h1 j)
  rw [te] at ch
  change _ ≤ 1-θ+θ*Q at ch
  have eQ : (1-(1-x)*q i)*Q = x := by
    exact (mul_prod_erase univ (fun j => 1-(1-x)*q j) (mem_univ i)).trans ex
  have Q1 : Q < 1 := by
    have jm : (⟨1, by omega⟩ : Fin r) ∈ J := mem_erase.mpr ⟨by simp [i, Fin.ext_iff], mem_univ _⟩
    have : Q < ∏ _j ∈ J, (1:ℝ) := prod_lt_prod₀ (fun j _ => by nlinarith [h0 j, h1 j])
      (fun j _ => by nlinarith [h0 j]) ⟨_, jm, by nlinarith [h0 ⟨1, by omega⟩]⟩
    simpa using this
  rw [← mul_prod_erase univ (fun j => 1-(1-z)*q j) (mem_univ i)] at hz
  have ap := mul_pos hy (h0 i)
  have u := mul_le_mul_of_nonneg_left ch (show 0 ≤ 1-(1-z)*q i by nlinarith [h0 i, h1 i])
  have e : (1-z)*q i = θ*((1-x)*q i) := by rw [← te]; ring
  have p : 0 < θ*((1-x)*q i)*(1-θ)*(1-Q) :=
    mul_pos (mul_pos (mul_pos t0 ap) (by linarith)) (by linarith)
  have hz' := hz.trans u
  rw [e] at hz'
  have ez : z = 1-θ+θ*x := by linarith
  have := congrArg (θ*·) eQ
  linarith

theorem root_unique (hr : 2 ≤ r) (hp : Valid p) (hd : 0 < drift p) :
    ∃! θ, Root p θ := by
  let Q := ∑ i, (1-p i)
  have hQ : 1 < Q := sub_pos.mp hd
  let h := (Q-1)/(2*Q)
  have h0 : 0 < h := div_pos (by linarith) (by linarith)
  have h1 : h < 1 := (div_lt_one (by linarith : 0 < 2*Q)).mpr (by linarith)
  let G := fun x : ℝ => x - ∏ i, (p i+(1-p i)*x)
  have c : ContinuousOn G (Set.Icc 0 (1-h)) := by unfold G; fun_prop
  have g0 : G 0 < 0 := by simpa [G] using prod_pos (s := univ) (f := p) (fun i _ => (hp i).1)
  have g1 : 0 < G (1-h) := by
    unfold G
    rw [sub_pos, factors, sub_sub_cancel]
    refine lt_of_le_of_lt (Unequal.prod_exp h0.le h1.le (fun i _ => sub_lt_self 1 (hp i).1)) ?_
    change exp (-(h*Q)) < 1-h
    rw [exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos _)]
    have e : h * (2*Q) = Q-1 := div_mul_cancel₀ _ (by linarith)
    have v := mul_lt_mul_of_pos_left (show 1 < Q-h*Q by linarith) h0
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (h*Q)) (sub_nonneg.mpr h1.le)]
  obtain ⟨θ, ⟨a,b⟩, e⟩ := intermediate_value_Ioo (by linarith) c ⟨g0,g1⟩
  have ht : Root p θ := ⟨a, by linarith, (sub_eq_zero.mp e).symm⟩
  exact ⟨θ, ht, fun y hy => le_antisymm (root_barrier hr hp ht hy.2.1 hy.2.2.ge)
    (root_barrier hr hp hy ht.2.1 ht.2.2.ge)⟩

theorem root_gap (hp : Valid p) (hx : Root p x) (hd : 0 < drift p) :
    1/(1-x) ≤ 1+1/(2*drift p) := by
  obtain ⟨x0,x1,ex⟩ := hx
  rw [factors] at ex
  have hh := sub_pos.mpr x1
  have g : x ≤ exp (-((1-x)*(1+drift p))) := by
    unfold drift
    rw [add_sub_cancel]
    exact ex.ge.trans (Unequal.prod_exp hh.le (by linarith)
      (fun i _ => sub_lt_self 1 (hp i).1))
  have lg := (log_le_iff_le_exp x0).mpr g
  have u := self_le_sinh_iff.mpr (neg_nonneg.mpr (log_nonpos x0.le x1.le))
  rw [sinh_eq, neg_neg, exp_neg, exp_log x0] at u
  have b : (1-x)*(1+drift p) ≤ (x⁻¹-x)/2 := by linarith
  field_simp at b ⊢
  nlinarith [mul_pos hh (show 0 < 1-x by linarith)]
end CrossMany
