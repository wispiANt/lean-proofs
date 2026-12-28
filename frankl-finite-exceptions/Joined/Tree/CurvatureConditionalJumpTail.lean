module

public import Joined.Tree.CurvatureLabelForcing

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators Pointwise

namespace WindowTree

/-- A nonnegative weight determined by the exposed label pair can
be retained in the conditional tail estimate. -/
theorem curvature_history_weighted_tail {Ω H : Type*} [Fintype Ω] [Fintype H]
    (hist : Ω → H) (W : H → ℝ) (F : Ω → ℝ) (C : ℝ)
    (hW : ∀ y, 0 ≤ W y)
    (hF : ∀ x, finiteHistoryAverage (fun _ => 1) F hist x ≤ C) :
    (𝔼 x : Ω, W (hist x)*F x) ≤ C*(𝔼 x : Ω, W (hist x)) := by
  have h := finite_history_pairing (fun _ => 1) F hist (fun _ => zero_le_one) W
  simp only [one_mul] at h
  have he : (𝔼 x : Ω, W (hist x)*F x) =
      𝔼 x : Ω, W (hist x)*finiteHistoryAverage (fun _ => 1) F hist x := by
    simp only [expect_eq_sum_div_card,h]
  rw [he,mul_expect]
  exact expect_le_expect fun x _ => by
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hF x) (hW _)

/-- The conditional jump-square tail uses the unconditional score
residual of the same two-part order experiment. -/
theorem curvature_part_jump_tail {n N : ℕ} (A : Row n) (B : Row N)
    (c : Fin n → ℝ) (d : Fin N → ℝ) (M m u : ℝ) (hM : 0 ≤ M) (hc : ∀ x, |c x| ≤ M)
    (s t : Fin n) (hst : s ≠ t)
    (T : Equiv.Perm (Fin n) × Equiv.Perm (Fin N) → ℝ)
    (hT : ∀ p, |T p-m| ≤ 2*M) (hu : 20*M ≤ u) :
    let Ω := Equiv.Perm (Fin n) × Equiv.Perm (Fin N)
    let Z (p : Ω) := (∑ x ∈ p.1 • A,c x)+(∑ y ∈ p.2 • B,d y)
    let Δ (p : Ω) := c (p.1 t)-c (p.1 s)
    (𝔼 p : Ω, (Δ p)^2*(if u < Z p then (Z p)^2 else 0)) ≤
      (9*(𝔼 p : Ω, (T p-m-Z p)^2))*(𝔼 p : Ω, (Δ p)^2) := by
  classical
  intro Ω Z Δ
  let hist (p : Ω) := (p.1 s,p.1 t)
  let F (p : Ω) := if u < Z p then (Z p)^2 else 0
  let R := 𝔼 p : Ω, (T p-m-Z p)^2
  refine curvature_history_weighted_tail hist (fun xy => (c xy.2-c xy.1)^2) F (9*R)
    (fun _ => sq_nonneg _) ?_
  intro p
  let x := p.1 s
  let y := p.1 t
  have hxy : x ≠ y := fun h => hst (p.1.injective h)
  let pos (q : Ω) := (q.1.symm x,q.1.symm y)
  have ht (z : Fin n × Fin n) (hz : z ∈ (univ : Finset Ω).image pos) :
      ∃ e : Equiv.Perm Ω, (∀ q, pos q = z ↔ pos (e q) = (s,t)) ∧
        ∀ q, pos q = z → |Z (e q)-Z q| ≤ 8*M := by
    obtain ⟨q,_,hq⟩ := mem_image.mp hz
    have hz' : z ∈ (univ : Finset (Equiv.Perm (Fin n))).image (fun q => (q.symm x,q.symm y)) :=
      mem_image.mpr ⟨q.1,mem_univ _,hq⟩
    obtain ⟨e,he,he'⟩ := curvature_force_label_positions A c M hM hc x y hxy s t hst z hz'
    refine ⟨e.prodCongr (Equiv.refl _),fun q => he q.1,?_⟩
    intro q hq
    change |(∑ j ∈ e q.1 • A,c j)+(∑ j ∈ q.2 • B,d j)-
      ((∑ j ∈ q.1 • A,c j)+(∑ j ∈ q.2 • B,d j))| ≤ _
    rw [add_sub_add_right_eq_sub]
    exact he' q.1 hq
  have h := curvature_conditioned_truncated_score pos (s,t) T Z m M u (8*M) hM
    (by positivity) hT (by linarith only [hu]) ht
  rw [history_average_eq_expect]
  have he : (univ.filter fun q : Ω => hist q = hist p) = univ.filter (fun q => pos q = (s,t)) := by
    ext q
    simp only [mem_filter,mem_univ,true_and,hist,pos,Prod.mk.injEq,x,y]
    constructor
    · intro hq
      exact ⟨by rw [← hq.1]; simp,by rw [← hq.2]; simp⟩
    · intro hq
      exact ⟨by simpa only [Equiv.apply_symm_apply] using (congrArg q.1 hq.1).symm,
        by simpa only [Equiv.apply_symm_apply] using (congrArg q.1 hq.2).symm⟩
  calc
    _ = 𝔼 q ∈ univ.filter (fun q => pos q = (s,t)), F q := by
      apply expect_congr _ (fun _ _ => rfl)
      ext q
      simp only [mem_filter,mem_univ,true_and]
      have hh := Finset.ext_iff.mp he q
      simp only [mem_filter,mem_univ,true_and] at hh
      exact hh
    _ ≤ _ := h

end WindowTree
