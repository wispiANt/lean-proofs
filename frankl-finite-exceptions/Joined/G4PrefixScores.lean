module

public import Joined.BridgeRootError
public import Joined.G4ClippedPullback
public import Joined.Window.Statements

@[expose] public section

/-! Represent the coupled prefix discrepancies as differences between
the discrete and Gaussian linear scores. -/

open Finset
open scoped RealInnerProductSpace

noncomputable section

namespace Diffuse

def g4ExtendFin {M : ℕ} (f : Fin M → ℝ) (j : ℕ) : ℝ :=
  if h : j < M then f ⟨j,h⟩ else 0

theorem g4_sum_range_prefix {M : ℕ} (f : Fin M → ℝ) (y : ℕ) (hy : y ≤ M) :
    (∑ i ∈ range y, g4ExtendFin f i) = ∑ j ∈ univ.filter (fun j : Fin M => j.val < y), f j := by
  classical
  refine sum_bij (fun i hi => ⟨i,(mem_range.mp hi).trans_le hy⟩) ?_ ?_ ?_ ?_
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _,mem_range.mp hi⟩
  · exact fun _ _ _ _ h => congrArg Fin.val h
  · exact fun j hj => ⟨j.val,mem_range.mpr (mem_filter.mp hj).2,rfl⟩
  · intro i hi
    exact dif_pos ((mem_range.mp hi).trans_le hy)

theorem g4_prefix_centered_row {M : ℕ} (X : Finset (Fin M)) (a : ℝ) (y : ℕ) (hy : y ≤ M) :
    (∑ i ∈ range y, g4ExtendFin (fun j => (if j ∈ X then 1 else 0)-a) i) =
      centeredPrefix X a y := by
  classical
  rw [g4_sum_range_prefix _ y hy,sum_sub_distrib,sum_boole,sum_const,nsmul_eq_mul]
  have he : (univ.filter (fun j : Fin M => j.val < y)).filter (· ∈ X) =
      X.filter (fun j => j.val < y) := by
    ext j
    simp [and_comm]
  rw [he]
  have hc : (univ.filter (fun j : Fin M => j.val < y)).card = y := by
    have h := g4_sum_range_prefix (fun _ : Fin M => (1:ℝ)) y hy
    have h₁ : (∑ i ∈ range y, g4ExtendFin (fun _ : Fin M => (1:ℝ)) i) = (y:ℝ) := by
      calc
        _ = ∑ _i ∈ range y, (1:ℝ) := sum_congr rfl (fun i hi =>
          dif_pos ((mem_range.mp hi).trans_le hy))
        _ = _ := by simp
    rw [h₁] at h
    simpa using h.symm
  rw [hc,centeredPrefix,countPrefix,mul_comm a]

theorem g4_prefix_centered_gaussian {M : ℕ} (g : Vec M) (σ : ℝ) (y : ℕ) (hy : y ≤ M) :
    (∑ i ∈ range y, g4ExtendFin (fun j => σ*(g j-(∑ k, g k)/(M:ℝ))) i) =
      σ*⟪prefixVec M y,g⟫ := by
  classical
  rw [g4_sum_range_prefix _ y hy,← mul_sum,PiLp.inner_apply]
  simp only [RCLike.inner_apply',conj_trivial]
  unfold prefixVec
  simp only [WithLp.toLp_ofLp]
  congr 1
  have hc : (univ.filter (fun j : Fin M => j.val < y)).card = y := by
    have h := g4_sum_range_prefix (fun _ : Fin M => (1:ℝ)) y hy
    have h₁ : (∑ i ∈ range y, g4ExtendFin (fun _ : Fin M => (1:ℝ)) i) = (y:ℝ) := by
      calc
        _ = ∑ _i ∈ range y, (1:ℝ) := sum_congr rfl (fun i hi =>
          dif_pos ((mem_range.mp hi).trans_le hy))
        _ = _ := by simp
    rw [h₁] at h
    simpa using h.symm
  simp_rw [sub_mul,ite_mul,one_mul,zero_mul]
  rw [sum_sub_distrib,sum_sub_distrib,← sum_filter,← mul_sum,sum_const,nsmul_eq_mul,hc]
  ring

theorem g4_total_row_gaussian {M d : ℕ} (hM : 0 < M) (X : Finset (Fin M))
    (hX : X.card = d) (q : Vec M) (σ : ℝ) :
    (∑ i ∈ range M, g4ExtendFin (fun j => (if j ∈ X then 1 else 0)-(d:ℝ)/M) i) = 0 ∧
    (∑ i ∈ range M, g4ExtendFin (fun j => σ*(q j-(∑ k, q k)/(M:ℝ))) i) = 0 := by
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [g4_prefix_centered_row _ _ _ le_rfl,g4_prefix_centered_gaussian _ _ _ le_rfl]
  constructor
  · unfold centeredPrefix countPrefix
    simp only [Fin.isLt,filter_true,hX,div_mul_cancel₀ _ hm,sub_self]
  · have he : prefixVec M M = 0 := by
      ext i
      change (if i.val < M then (1:ℝ) else 0)-(M:ℝ)/M = 0
      simp [i.isLt,hm]
    rw [he,inner_zero_left,mul_zero]

theorem g4_coupled_weighted_score {M d L : ℕ} (hL : 0 < L) (hM : 2*L ≤ M)
    (v : Vec M) (hv : Antitone v) (X : Finset (Fin M)) (hX : X.card = d) (g : Vec M)
    (r A C : ℝ) (hr : 0 < r) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (herr : ∀ y ≤ M, |bridgeError ((d:ℝ)/M) X g y| ≤ C*(A+Real.log (2+(min y (M-y):ℕ)/r))) :
    let c := clipCoefficients v ⟨L-1,by omega⟩ ⟨M-L,by omega⟩
    let w : Vec M := WithLp.toLp 2 (fun i => c i-(∑ j, c j)/(M:ℝ))
    let σ := Real.sqrt (((d:ℝ)/M)*(1-(d:ℝ)/M))
    |Window.score w.ofLp X-σ*⟪w,g⟫| ≤
      2*C*‖v‖*(A+Real.log (2+(L:ℝ)/r)+4)/Real.sqrt (L:ℝ) := by
  intro c w σ
  let a := (d:ℝ)/M
  let f (j : Fin M) : ℝ := (if j ∈ X then 1 else 0)-a
  let q (j : Fin M) : ℝ := σ*(g j-(∑ k, g k)/(M:ℝ))
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  obtain ⟨hf,hq⟩ := g4_total_row_gaussian (by omega) X hX g σ
  have hi : ∀ y ∈ Ico L (M-L+1), |(∑ i ∈ range y, g4ExtendFin f i)-
      (∑ i ∈ range y, g4ExtendFin q i)| ≤ C*(A+Real.log (2+(min y (M-y):ℕ)/r)) := by
    intro y hy
    have hy' : y ≤ M := by have := mem_Ico.mp hy; omega
    rw [g4_prefix_centered_row _ _ _ hy',g4_prefix_centered_gaussian _ _ _ hy']
    exact (bridgeError_eq_inner a X g y) ▸ herr y hy'
  have hb := g4_clipped_prefix_bound hL hM v hv (g4ExtendFin f) (g4ExtendFin q) r A C hr hA hC hf hq hi
  dsimp only at hb
  have hsum (u : Fin M → ℝ) :
      (∑ i ∈ range M, g4ExtendFin c.ofLp i*g4ExtendFin u i) = ∑ j : Fin M, c j*u j := by
    calc
      _ = ∑ i ∈ range M, g4ExtendFin (fun j : Fin M => c j*u j) i := by
        apply sum_congr rfl
        intro i hi
        simp only [g4ExtendFin,dif_pos (mem_range.mp hi)]
      _ = _ := by simp [g4_sum_range_prefix _ M le_rfl]
  change |(∑ i ∈ range M,g4ExtendFin c.ofLp i*g4ExtendFin f i)-
    (∑ i ∈ range M,g4ExtendFin c.ofLp i*g4ExtendFin q i)| ≤ _ at hb
  rw [hsum f,hsum q] at hb
  have he₁ : (∑ j : Fin M, c j*f j) = Window.score w.ofLp X := by
    unfold f Window.score
    simp_rw [mul_sub,mul_ite,mul_one,mul_zero]
    change _ = ∑ j ∈ X, (c j-(∑ k,c k)/(M:ℝ))
    rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul,sum_sub_distrib,
      sum_const,nsmul_eq_mul,hX]
    change (∑ x ∈ X,c x) - (∑ x,c x)*((d:ℝ)/M) = (∑ x ∈ X,c x)-(d:ℝ)*((∑ x,c x)/M)
    ring
  have he₂ : (∑ j : Fin M, c j*q j) = σ*⟪w,g⟫ := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply',conj_trivial,q,w,WithLp.toLp_ofLp]
    change (∑ j, c j*(σ*(g j-(∑ k,g k)/(M:ℝ)))) =
      σ*(∑ j, (c j-(∑ k,c k)/(M:ℝ))*g j)
    simp_rw [show ∀ j : Fin M, c j*(σ*(g j-(∑ k,g k)/(M:ℝ))) =
      σ*(c j*(g j-(∑ k,g k)/(M:ℝ))) from fun _ => by ring]
    rw [← mul_sum]
    congr 1
    simp_rw [mul_sub,sub_mul]
    rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,← mul_sum]
    ring
  rw [he₁,he₂] at hb
  exact hb

end Diffuse
