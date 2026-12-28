module

public import Joined.WindowMerge.OrderedPairAverages
public import Joined.WindowMerge.Orientation
public import Joined.WindowMerge.OrientationCubic
public import Joined.WindowMerge.Triple

@[expose] public section

open Finset
open scoped BigOperators
namespace WindowMerge

theorem position_sample_expect {P Λ I : Type*} [Fintype P] [Fintype Λ] [Fintype I]
    [DecidableEq P] [DecidableEq Λ] [DecidableEq I] [Nonempty (P ≃ Λ)]
    (s : I ↪ P) (H : (I ↪ Λ) → ℝ) :
    (𝔼 p : P ≃ Λ, H (s.trans p.toEmbedding)) = 𝔼 e, H e := by
  letI : Nonempty (I ↪ P) := ⟨s⟩
  have he (t : I ↪ P) :
      (𝔼 p : P ≃ Λ, H (t.trans p.toEmbedding)) = 𝔼 p : P ≃ Λ, H (s.trans p.toEmbedding) := by
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair s t s.injective t.injective
    refine Fintype.expect_equiv (Equiv.equivCongr σ.symm (Equiv.refl Λ)) _ _ ?_
    intro p
    apply congrArg H
    ext i
    exact congrArg p (hσ i).symm
  have ht (p : P ≃ Λ) : (𝔼 t : I ↪ P, H (t.trans p.toEmbedding)) = 𝔼 e, H e := by
    refine Fintype.expect_equiv ((Equiv.refl I).embeddingCongr p) _ _ ?_
    intro t
    apply congrArg H
    ext i
    rfl
  calc
    _ = 𝔼 t : I ↪ P, 𝔼 p : P ≃ Λ, H (t.trans p.toEmbedding) := by
      simp_rw [he,Fintype.expect_const]
    _ = _ := by rw [expect_comm]; simp_rw [ht,Fintype.expect_const]

theorem sum_embedding_fin_three {α : Type*} [Fintype α] [DecidableEq α] (f : α → α → α → ℝ) :
    (∑ e : Fin 3 ↪ α, f (e 2) (e 1) (e 0)) =
    ∑ i, ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, f i j k := by
  have h₂ (i : α) (v : Fin 2 → α) :
      @Fin.cons 2 (fun _ => α) i v 2 = v 1 := @Fin.cons_succ 2 (fun _ => α) i v 1
  rw [sum_embedding_fin_succ (n := 2) (fun v => f (v 2) (v 1) (v 0))]
  simp only [h₂,Fin.cons_one,Fin.cons_zero]
  rw [← sum_embedding_fin_two (fun i j => ∑ k ∈ (univ.erase i).erase j, f i j k)]
  refine sum_congr rfl fun e _ => ?_
  have he : univ \ univ.image e = (univ.erase (e 1)).erase (e 0) := by
    ext i
    simp [Fin.exists_fin_two,eq_comm]
  rw [he]

theorem average_square_bound {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) :
    (𝔼 i, f i)^2 ≤ 𝔼 i, (f i)^2 := by
  let m := 𝔼 i, f i
  have h : 0 ≤ 𝔼 i, ((f i)^2 - (2*m)*f i + m^2) :=
    expect_nonneg fun i _ => by nlinarith [sq_nonneg (f i-m)]
  rw [expect_add_distrib,expect_sub_distrib,← mul_expect,Fintype.expect_const] at h
  unfold m at h
  linarith

section
variable {P Λ : Type*} [Fintype P] [Fintype Λ]
    [DecidableEq P] [DecidableEq Λ] [Nonempty (P ≃ Λ)]

theorem position_gap_mean (i j : P) (hij : i ≠ j) (v : Λ → ℝ) (d : ℝ)
    (hc : ∑ i, v i = 0) (hn : d * (∑ i, (v i)^2) = (Fintype.card Λ : ℝ)-1) :
    (𝔼 p : P ≃ Λ, (v (p i)-v (p j))^2) = 2/d := by
  let s : Fin 2 ↪ P := ⟨![j,i],by
    intro a b; fin_cases a <;> fin_cases b <;> simp [hij,Ne.symm hij]⟩
  have hN : 2 ≤ Fintype.card Λ := by
    simpa using Fintype.card_le_of_injective _ (s.trans
      (Classical.choice (inferInstance : Nonempty (P ≃ Λ))).toEmbedding).injective
  erw [position_sample_expect s (fun e => (v (e 1)-v (e 0))^2),
    Fintype.expect_eq_sum_div_card,sum_embedding_fin_two (fun a b => (v a-v b)^2)]
  have hcard : (Fintype.card (Fin 2 ↪ Λ) : ℝ) =
      Fintype.card Λ * ((Fintype.card Λ : ℝ)-1) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    simp [Nat.descFactorial_succ,Nat.cast_sub (by omega : 1 ≤ Fintype.card Λ),mul_comm]
  rw [hcard,ordered_pair_gap_mean d v (by exact_mod_cast (show 1 < Fintype.card Λ by omega)) hn hc]

theorem position_cubic_mean (s : Fin 3 ↪ P) (v : Λ → ℝ) :
    (𝔼 p : P ≃ Λ, cubicMergeTerm (v (p (s 0))) (v (p (s 1))) (v (p (s 2)))) =
      tripleMean v := by
  let t := (Equiv.swap (0 : Fin 3) 2).toEmbedding.trans s
  have hN : 3 ≤ Fintype.card Λ := by
    simpa using Fintype.card_le_of_injective _ (s.trans
      (Classical.choice (inferInstance : Nonempty (P ≃ Λ))).toEmbedding).injective
  let F (e : Fin 3 ↪ Λ) := cubicMergeTerm (v (e 2)) (v (e 1)) (v (e 0))
  have ht : t 2 = s 0 ∧ t 1 = s 1 ∧ t 0 = s 2 := by
    exact ⟨rfl,rfl,rfl⟩
  simp only [← ht.1,← ht.2.1,← ht.2.2]
  change (𝔼 p : P ≃ Λ, F (t.trans p.toEmbedding)) = _
  rw [position_sample_expect,Fintype.expect_eq_sum_div_card]
  unfold F
  rw [sum_embedding_fin_three (fun i j k => cubicMergeTerm (v i) (v j) (v k))]
  have hcard : (Fintype.card (Fin 3 ↪ Λ) : ℝ) =
      Fintype.card Λ * ((Fintype.card Λ : ℝ)-1)*((Fintype.card Λ : ℝ)-2) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card Λ),
      Nat.cast_sub (by omega : 2 ≤ Fintype.card Λ),Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [hcard]
  rfl

end

theorem orientation_cubic_moments {P Λ : Type*} [Fintype P] [Fintype Λ]
    [DecidableEq P] [DecidableEq Λ] [Nonempty (P ≃ Λ)] (s : Fin 3 ↪ P)
    (v : Λ → ℝ) (τ d : ℝ) (hτ : 0 ≤ τ) (hd : 0 < d)
    (hv : ∀ i, |v i| ≤ τ) (hc : ∑ i, v i = 0)
    (hn : d * (∑ i, (v i)^2) = (Fintype.card Λ : ℝ)-1) :
    (𝔼 p : P ≃ Λ, orientationCubic (fun j => v (p (s j)))) = tripleMean v ∧
    |tripleMean v| ≤ 4*τ/d ∧
    (𝔼 p : P ≃ Λ, (orientationCubic (fun j => v (p (s j))))^2) ≤ 32*τ^4/d := by
  let F (p : P ≃ Λ) (e : StartLetters) :=
    cubicMergeTerm (v (p (s (e 0)))) (v (p (s (e 1)))) (v (p (s (e 2))))
  have hm (e : StartLetters) : (𝔼 p, F p e) = tripleMean v :=
    position_cubic_mean (e.toEmbedding.trans s) v
  have ha (e : StartLetters) : |tripleMean v| ≤ 4*τ/d ∧ (𝔼 p, (F p e)^2) ≤ 32*τ^4/d := by
    let w := fun _ : P ≃ Λ => (Fintype.card (P ≃ Λ) : ℝ)⁻¹
    let X := fun i (p : P ≃ Λ) => v (p (s (e i)))
    have hgap (i j : Fin 3) (hij : i ≠ j) :
        (∑ p, w p*(X i p-X j p)^2) ≤ 2/d := by
      rw [← position_gap_mean (s (e i)) (s (e j)) (s.injective.ne (e.injective.ne hij)) v d hc hn,
        Fintype.expect_eq_sum_div_card,div_eq_inv_mul,mul_sum]
    rw [← hm e,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
      div_eq_inv_mul,div_eq_inv_mul _ (Fintype.card (P ≃ Λ) : ℝ),mul_sum,mul_sum]
    exact cubic_merge_moments w (X 0) (X 1) (X 2) τ d hτ hd (fun _ => by unfold w; positivity)
      (fun _ => ⟨hv _,hv _,hv _⟩) (hgap 0 1 (by decide)) (hgap 1 2 (by decide))
  refine ⟨?_,(ha 1).1,?_⟩
  · change (𝔼 p, 𝔼 e, F p e) = _
    rw [expect_comm]
    simp_rw [hm,Fintype.expect_const]
  · change (𝔼 p, (𝔼 e, F p e)^2) ≤ _
    refine (expect_le_expect fun p _ => average_square_bound (F p)).trans ?_
    rw [expect_comm,← Fintype.expect_const (ι := StartLetters) (32*τ^4/d)]
    exact expect_le_expect fun e _ => (ha e).2

end WindowMerge
