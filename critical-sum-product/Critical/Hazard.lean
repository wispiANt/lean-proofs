module
public import Critical.All
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set Real ProbabilityTheory Filter Topology MeasureTheory
namespace Critical.Finite
local notation "I" => Ioo (0 : ℝ) 1
variable {n : ℕ} {u q : ℝ}

def haz (n : ℕ) (u q : ℝ) := ((n:ℝ)-u)*(q*atom u (n-u) q)/F n q u
def aux (n : ℕ) (u q : ℝ) := haz n u q + u + 1 - (n+1 : ℝ)*q

theorem F_pos (hu : u ∈ Icc (0 : ℝ) n) (hq : q ∈ I) : 0 < F n q u := by
  simpa using F_strict n hq (show -1 ∈ Icc (-1 : ℝ) n by constructor <;> linarith)
    ⟨by linarith [hu.1],hu.2⟩ (by linarith [hu.1] : -1 < u)

theorem F_deriv (hu : u ∈ Icc (0 : ℝ) n) (hq : q ∈ I) :
    HasDerivAt (fun x => F n x u) (-((n:ℝ)-u)*atom u (n-u) q/(1-q)) q := by
  rcases hu.2.eq_or_lt with e|l
  · simp [e]; exact hasDerivAt_const _ _
  have d := Gap.tail_deriv (by linarith [hu.1] : 0 < u+1) (sub_pos.mpr l) hq
  rw [pdf_upper (sub_nonneg.mpr l.le) hq,← neg_div,← neg_mul] at d
  exact d

theorem haz_deriv (hu : u ∈ Icc (0 : ℝ) n) (hq : q ∈ I) :
    HasDerivAt (haz n u) (haz n u q * aux n u q / (q*(1-q))) q := by
  have d := atom_deriv hu.1 (sub_nonneg.mpr hu.2) hq 0
  rw [pdf_parent hu.1 (sub_nonneg.mpr hu.2) hq,pdf_upper (sub_nonneg.mpr hu.2) hq] at d
  simp only [sub_zero,zero_mul,one_mul] at d
  have e := (d.const_mul ((n:ℝ)-u)).div (F_deriv hu hq) (F_pos hu hq).ne'
  convert e using 1 <;> try rfl
  have a := hq.1
  have b := sub_pos.mpr hq.2
  have c := F_pos hu hq
  unfold aux haz
  field_simp
  ring

theorem haz_pos (hu : u ∈ Ico (0 : ℝ) n) (hq : q ∈ I) : 0 < haz n u q := by
  have a := F_step hq (Ico_subset_Icc_self hu)
  rw [← sub_pos,F_diff hq (Ico_subset_Icc_self hu)] at a
  exact div_pos (mul_pos (sub_pos.mpr hu.2) (mul_pos hq.1 a)) (F_pos (Ico_subset_Icc_self hu) hq)

theorem haz_bounds (hu : u ∈ Icc (0 : ℝ) n) (hq : q ∈ I) :
    0 < aux n u q ∧ haz n u q ≤ n-u := by
  have a : 0 < u+1 := by linarith [hu.1]
  rcases hu.2.eq_or_lt with e|l
  · subst u
    simp only [aux,haz,sub_self,zero_mul,zero_div,zero_add,le_refl,and_true]
    nlinarith [hq.2,Nat.cast_nonneg (α := ℝ) n]
  have b := sub_pos.mpr l
  let v := (n:ℝ)-u
  have B : 0 < v := b
  have d := beta_affine hu.1 B.le hq 0
  simp only [sub_zero,one_mul,zero_mul,zero_sub,neg_mul] at d
  have m : haz n u q = v - v*betaTail (u+1) (v+1) q / F n q u := by
    change betaTail (u+1) (v+1) q - F n q u = -(q * atom u v q) at d
    change v*(q*atom u v q)/F n q u = _
    rw [show q*atom u v q = F n q u - betaTail (u+1) (v+1) q by linarith]
    have := F_pos hu hq
    field_simp
  have c : 0 < v+1 := by linarith
  refine ⟨?_,by rw [m]; exact sub_le_self _ (div_nonneg
    (mul_pos B (beta_interior a c hq).1).le (F_pos hu hq).le)⟩
  have w := integral_strict hq.2 ((pdf_integrable a.le c.le).const_mul v)
    ((pdf_integrable a.le B.le).const_mul ((n+1:ℝ)*(1-q))) (by
      intro x hx
      have hx' : x ∈ I := ⟨hq.1.trans hx.1,hx.2⟩
      rw [pdf_parent hu.1 B.le hx',pdf_upper B.le hx']
      have d : 0 < atom u v x := by
        have y := betaPDFReal_pos hx'.1 hx'.2 a c
        rw [pdf_parent hu.1 B.le hx'] at y
        exact pos_of_mul_pos_right y (by linarith [hu.1])
      rw [show u+v+1 = (n:ℝ)+1 by unfold v; ring,← mul_div_assoc,lt_div_iff₀ (sub_pos.mpr hx.2)]
      linarith only [mul_pos (mul_pos (mul_pos B (show (0:ℝ) < n+1 by positivity)) d) (sub_pos.mpr hx.1)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at w
  have w' : v*betaTail (u+1) (v+1) q < ((n+1:ℝ)*(1-q))*F n q u := by
    change _ < _ * betaTail (u+1) v q
    simpa only [betaTail,ite_eq_right c.ne',ite_eq_right B.ne',zero_add] using w
  have z := (div_lt_iff₀ (F_pos hu hq)).mpr w'
  unfold aux
  rw [m]
  linarith only [z,show v = n-u from rfl]

theorem haz_lim (hu : u ∈ Icc (0 : ℝ) n) :
    Tendsto (haz n u) (𝓝[<] 1) (𝓝 (n-u)) := by
  have h : Tendsto (fun x : ℝ => ((n:ℝ)+1)*x-u-1) (𝓝[<] 1) (𝓝 (n-u)) := by
    have e : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
    convert ((e.const_mul ((n:ℝ)+1)).sub_const u).sub_const 1 using 2
    simp; ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with x hx
    have a := (haz_bounds hu hx).1
    unfold aux at a
    linarith
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with x hx
  exact (haz_bounds hu hx).2
end Critical.Finite
