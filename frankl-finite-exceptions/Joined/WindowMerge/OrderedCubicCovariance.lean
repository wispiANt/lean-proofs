module

public import Joined.WindowMerge.OrderedCubic
public import Joined.WindowMerge.OrderedTripleCovariance
public import Joined.WindowMerge.PoolUniform

@[expose] public section

open Finset
open scoped BigOperators
namespace WindowMerge
noncomputable section

variable {P Λ : Type*} [Fintype P] [Fintype Λ]
    [DecidableEq P] [DecidableEq Λ] [Nonempty (P ≃ Λ)]

theorem disjoint_position_covariance (s t : Fin 3 ↪ P)
    (hst : ∀ i j, s i ≠ t j) (f : Finset Λ → ℝ) (hN : 6 ≤ Fintype.card Λ)
    (hm : (𝔼 p : P ≃ Λ, f (univ.image (p ∘ s))) = 0) :
    (𝔼 p : P ≃ Λ, f (univ.image (p ∘ s))*f (univ.image (p ∘ t))) ≤
      (3*((Fintype.card Λ:ℝ)-2)/((Fintype.card Λ-3).choose 3:ℝ))*
        (𝔼 p : P ≃ Λ, (f (univ.image (p ∘ s)))^2) := by
  let O := Fin (Fintype.card Λ - 6)
  let Q := Fin 3 ⊕ (Fin 3 ⊕ O)
  let I := Fin 3 ⊕ Fin 3
  letI : Nonempty (Q ≃ Λ) := ⟨Fintype.equivOfCardEq (by
    simp only [Q,O,Fintype.card_sum,Fintype.card_fin]; omega)⟩
  let a : I ↪ P := ⟨Sum.elim s t,by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (s.injective h)
    · exact (hst i j h).elim
    · exact (hst j i h.symm).elim
    · exact congrArg Sum.inr (t.injective h)⟩
  let b : I ↪ Q := ⟨Sum.elim Sum.inl (Sum.inr ∘ Sum.inl),by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))⟩
  let H (u : I ↪ Λ) := f (univ.image (u ∘ Sum.inl))*f (univ.image (u ∘ Sum.inr))
  have he (g : Finset Λ → ℝ) : (𝔼 p : P ≃ Λ, g (univ.image (p ∘ s))) =
      (∑ S ∈ (univ : Finset Λ).powersetCard 3, g S)/((univ : Finset Λ).powersetCard 3).card := by
    rw [Fintype.expect_eq_sum_div_card]
    simpa only [image_image,card_image_of_injective _ s.injective,card_univ,Fintype.card_fin]
      using ordered_image_uniform (β := P) (univ.image s) g
  rw [he] at hm
  have hpos : 0 < (((univ : Finset Λ).powersetCard 3).card : ℝ) := by
    rw [card_powersetCard,card_univ]
    exact_mod_cast Nat.choose_pos (by omega : 3 ≤ Fintype.card Λ)
  have hf := (div_eq_zero_iff.mp hm).resolve_right hpos.ne'
  change (𝔼 p : P ≃ Λ, H (a.trans p.toEmbedding)) ≤ _
  rw [position_sample_expect,← position_sample_expect b H,he (fun S => (f S)^2)]
  exact ordered_disjoint_triple_covariance (O := O) f hN hf

theorem centered_average_square {I : Type*} [Fintype I] [Nonempty I]
    (f : I → ℝ) (m : ℝ) (hm : (𝔼 i, f i) = m) :
    (𝔼 i, (f i-m)^2) ≤ 𝔼 i, (f i)^2 := by
  simp_rw [sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,
    Fintype.expect_const,hm]
  nlinarith

theorem orientation_stat_covariance (s t : Fin 3 ↪ P)
    (hst : ∀ i j, s i ≠ t j) (v : Λ → ℝ) (hN : 6 ≤ Fintype.card Λ)
    (F : (Fin 3 → ℝ) → ℝ) (m : ℝ) (G : (Fin 3 → Λ) → ℝ)
    (heq : ∀ x : Fin 3 → Λ, (𝔼 e : StartLetters, G (x ∘ e)) = F (v ∘ x))
    (hm : (𝔼 p : P ≃ Λ, F (fun j => v (p (s j)))) = m) :
    (𝔼 p : P ≃ Λ, (F (fun j => v (p (s j)))-m)*
        (F (fun j => v (p (t j)))-m)) ≤
      (3*((Fintype.card Λ:ℝ)-2)/((Fintype.card Λ-3).choose 3:ℝ))*
        (𝔼 p : P ≃ Λ, (F (fun j => v (p (s j)))-m)^2) := by
  let f := fun S => orderedReservoirMean S G - m
  have he (p : P ≃ Λ) (r : Fin 3 ↪ P) :
      f (univ.image (p ∘ r)) = F (fun j => v (p (r j)))-m := by
    unfold f
    rw [← ordered_reservoir_mean_eq _ (p.injective.comp r.injective)]
    exact congrArg (· - m) (heq _)
  have hz : (𝔼 p : P ≃ Λ, f (univ.image (p ∘ s))) = 0 := by
    simp_rw [he,expect_sub_distrib,hm,Fintype.expect_const,sub_self]
  simpa only [he] using disjoint_position_covariance s t hst f hN hz

theorem orientation_cubic_covariance (s t : Fin 3 ↪ P)
    (hst : ∀ i j, s i ≠ t j) (v : Λ → ℝ) (hN : 6 ≤ Fintype.card Λ)
    (hm : (𝔼 p : P ≃ Λ, orientationCubic (fun j => v (p (s j)))) = tripleMean v) :
    (𝔼 p : P ≃ Λ, (orientationCubic (fun j => v (p (s j)))-tripleMean v)*
        (orientationCubic (fun j => v (p (t j)))-tripleMean v)) ≤
      (3*((Fintype.card Λ:ℝ)-2)/((Fintype.card Λ-3).choose 3:ℝ))*
        (𝔼 p : P ≃ Λ, (orientationCubic (fun j => v (p (s j)))-tripleMean v)^2) := by
  exact orientation_stat_covariance s t hst v hN orientationCubic (tripleMean v)
    (fun x => cubicMergeTerm (v (x 0)) (v (x 1)) (v (x 2))) (fun _ => rfl) hm

end
end WindowMerge
