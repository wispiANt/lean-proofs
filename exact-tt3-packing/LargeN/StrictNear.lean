module
public import LargeN.Rigidity
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace LargeN

def CyclicOn (adj : V → V → Prop) (S : Finset V) : Prop :=
  ∃ c : V → Fin 3, Balanced S c ∧ ∀ u ∈ S, ∀ v ∈ S, c v = c u + 1 → adj u v

def StrictNear : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ ∃ n₁ : ℕ,
    ∀ (V : Type) (adj : V → V → Prop) (S : Finset V),
    IsTour adj → n₁ ≤ #S → DistLT adj S (δ * #S ^ 2) →
    ¬ CyclicOn adj S → ∃ E ⊆ S, (#E : ℝ) ≤ ε * #S ∧ ∀ k, Unc adj E k →
      ∃ m, Unc adj S m ∧ (m + 3 + 3 * yus #S ≤ (#S).choose 2 ∨ (m : ℝ) ≤ k + (1 / 2 + ε) * #S)


lemma strict_cost {k N L u d : ℕ} {X X₀ : ℤ}
    (hL : N + k - 1 ≤ L) (hk : 0 < k)
    (hX : X + 600 * k * (k + 1) ≤ X₀) (hX0 : X₀ ≤ 2 * N)
    (hu : k.choose 2 = 3 * d + u) :
    X ≤ 2 * ((L : ℤ) - (u + 2 * k + 3)) := by
  have h2 : 2 * k.choose 2 ≤ k * k := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  zify at h2 hu
  have h3 : (N : ℤ) + k - 1 ≤ L := by omega
  have h4 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  nlinarith

set_option maxHeartbeats 1000000 in
theorem strict_near (hP : ∀ η : ℝ, 0 < η → η ≤ 1 / 10 ^ 9 → PartitionStmt η)
    (hE : ∀ η : ℝ, 0 < η → η ≤ 1 / 10 ^ 9 → ExceptStmt η)
    (hC : ∀ η : ℝ, 0 < η → η ≤ 1 / 10 ^ 9 → CoreStmt η) : StrictNear := by
  intro ε hε _
  obtain ⟨η, h0, h1, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 10 ^ 9 ∧ η ≤ ε :=
    ⟨min ε (1 / 10 ^ 9), lt_min hε (by norm_num), min_le_right _ _, min_le_left _ _⟩
  obtain ⟨nP, hP⟩ := hP η h0 h1
  obtain ⟨nE, hE⟩ := hE η h0 h1
  obtain ⟨nC, hC⟩ := hC η h0 h1
  obtain ⟨M, hM⟩ := exists_nat_ge (1000 / η)
  refine ⟨η ^ 3 / 2000, by positivity, nP + 2 * nE + 2 * nC + 2 * M + 10, ?_⟩
  intro V adj S hT hn hdist hnot
  obtain ⟨E, hES, c, hEc, hcore, herr⟩ := hP V adj S hT (by omega) hdist
  set A := S \ E with hA
  have hEA : Disjoint E A := disjoint_sdiff
  have hSu : E ∪ A = S := union_sdiff_of_subset hES
  have hcard : #S = #E + #A := by rw [← hSu, card_union_of_disjoint hEA]
  have hη2 : η ^ 2 ≤ η / 10 ^ 9 := by nlinarith
  have hA0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
  have hEη : (#E : ℝ) ≤ η * #A / 10 ^ 9 := by nlinarith [mul_le_mul_of_nonneg_right hη2 hA0]
  have hηA : η * #A ≤ #A / 10 ^ 9 := by nlinarith
  have hEA' : #E ≤ #A := by
    have : (#E : ℝ) ≤ #A := by nlinarith
    exact_mod_cast this
  have hbig : 1000 ≤ η * #A := by
    have a : (M : ℝ) ≤ #A := by exact_mod_cast (show M ≤ #A by omega)
    have := (div_le_iff₀ h0).1 (hM.trans a)
    linarith
  have hScast : (#S : ℝ) = #E + #A := by exact_mod_cast hcard
  have hηS : η * #A ≤ ε * #S := by
    rw [hScast]; have : (0 : ℝ) ≤ #E := Nat.cast_nonneg _
    nlinarith
  refine ⟨E, hES, by nlinarith, ?_⟩
  rintro k' ⟨D₀, hD0, hk'⟩
  obtain ⟨u₀, hu0⟩ : ∃ u₀, (#E).choose 2 = 3 * #D₀ + u₀ := by
    have := near_uncov hT hD0
    exact ⟨(#E).choose 2 - 3 * #D₀, by omega⟩
  obtain ⟨L, hL⟩ : ∃ L, L + 3 * yus #S = (#S).choose 2 := by
    have := (L0_bounds (n := #S) (by omega)).1
    exact ⟨(#S).choose 2 - 3 * yus #S, by omega⟩
  have hLb := L0_bounds (n := #S) (by omega)
  obtain ⟨e1, e2⟩ := near_exc_le A c (by omega)
  obtain ⟨D₁, b1, b2, b3, b4, hexc, b6⟩ :
      ∃ D, IsPack adj (E ∪ A) D ∧ (∀ x ∈ E, ∀ y ∈ E, ¬ Cov D x y) ∧
        (∀ v ∈ A, degIn A (Cov D) v ≤ #E + 2) ∧
        #{p ∈ E ×ˢ A | ¬ Cov D p.1 p.2} ≤ 2 * #E ∧
        exc A c (Cov D) ≤ 2 * ((L : ℤ) - (u₀ + 2 * #E + 3)) ∧
        exc A c (fun _ _ => False) ≤ exc A c (Cov D) + #E * #A + 6 := by
    by_cases hk : 0 < #E
    · obtain ⟨D,a,b,g,d,e,f⟩ := hE V adj A E c hT (by omega) hEA hEc hcore herr
      exact ⟨D,a,b,fun v hv => (g v hv).trans (by omega),d,
        strict_cost (N := #A) (by omega) hk e e1 hu0,by omega⟩
    have ee : E = ∅ := card_eq_zero.1 (by omega)
    have eq : A = S := by simpa [ee] using hSu
    have eu : u₀ = 0 := by simp [ee] at hu0; omega
    rw [← eq] at hL hnot
    rw [ee,empty_union,card_empty,eu]
    by_cases bal : Balanced A c
    · have hd : (defects adj A c).Nonempty := by
        by_contra hnone
        apply hnot
        refine ⟨c, bal, fun u hu v hv e => hT.of_not ?_ ?_⟩
        · intro he
          subst v
          generalize c u = j at e
          revert e; revert j; decide
        exact fun vu => hnone ⟨(v,u),mem_filter.2 ⟨mk_mem_product hv hu,e,vu⟩⟩
      obtain ⟨D,pack,deg,drop⟩ := seed hT hcore hηA (by nlinarith) hbig hd
      refine ⟨D,pack,by simp,by simpa using deg,by simp,?_,?_⟩ <;> push_cast <;> omega
    have hu := strict_unbalanced A c (by omega) bal
    refine ⟨∅,⟨by simp,by simp⟩,by simp,by simp [degIn,Cov],by simp,?_,?_⟩ <;>
      rw [show Cov (∅ : Finset (Finset V)) = (fun _ _ => False) from by funext u v; simp [Cov]] <;>
      push_cast <;> omega
  -- the least integer `R₂` with `3 a_i + 200 ≤ 2 R₂`
  obtain ⟨R₂, r1, r2⟩ : ∃ R₂ : ℕ, (∀ i, 3 * #{v ∈ A | c v = i} + 200 ≤ 2 * R₂) ∧
      ∃ i, 2 * R₂ ≤ 3 * #{v ∈ A | c v = i} + 201 := by
    obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i : Fin 3 => #{v ∈ A | c v = i}) ⟨0, by simp⟩
    refine ⟨(3 * #{v ∈ A | c v = i} + 201) / 2, fun j => ?_, i, by omega⟩
    have := hi j (mem_univ _)
    omega
  have hR2 : (R₂ : ℝ) ≤ #A / 2 + η * #A / 100 + 101 := by
    obtain ⟨i, hi⟩ := r2
    have a := (abs_le.1 (hcore.1 i)).2
    have hi' : 2 * (R₂ : ℝ) ≤ 3 * #{v ∈ A | c v = i} + 201 := by exact_mod_cast hi
    nlinarith [mul_le_mul_of_nonneg_right hη2 hA0]
  have hlow : -(η ^ 2 * #A ^ 2 / 500) ≤ (exc A c (Cov D₁) : ℝ) := by
    have a := near_exc_ge A c hcore.1
    have b : (exc A c (fun _ _ => False) : ℝ) ≤ exc A c (Cov D₁) + #E * #A + 6 := by exact_mod_cast b6
    have d := mul_le_mul_of_nonneg_right hEc hA0
    have f : η ^ 2 ≤ 1 := by nlinarith
    have g : (η ^ 2 * #A) ^ 2 ≤ η ^ 2 * #A ^ 2 := by
      have : 0 ≤ η ^ 2 * (#A : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith [show 1000^2 ≤ η^2 * (#A : ℝ)^2 by rw [← mul_pow]; nlinarith]
  obtain ⟨D₂, d1, d2, d3⟩ := hC V adj A c (Cov D₁) (max (L - (u₀ + 2 * #E + 3)) R₂) hT
    (fun _ _ h => h.symm) (by omega) hcore
    (fun v hv => by
      have : (degIn A (Cov D₁) v : ℝ) ≤ #E + 2 := by exact_mod_cast b3 v hv
      nlinarith)
    (fun i => (r1 i).trans (by have := le_max_right (L - (u₀ + 2 * #E + 3)) R₂; omega))
    (by
      rw [Nat.cast_max]
      refine max_le ?_ (by nlinarith)
      have : ((L - (u₀ + 2 * #E + 3) : ℕ) : ℝ) ≤ #E + #A := by
        exact_mod_cast (show L - (u₀ + 2 * #E + 3) ≤ #E + #A by omega)
      nlinarith)
    (by have := le_max_left (L - (u₀ + 2 * #E + 3)) R₂; omega) hlow
  have hU := near_join hT hEA hD0 b1 d1 b2 d2 hu0 b4 d3
  rw [hSu] at hU
  refine ⟨_, hU, ?_⟩
  by_cases hc : R₂ < L - (u₀ + 2 * #E + 3)
  · left; rw [max_eq_left hc.le]; omega
  · right; rw [max_eq_right (not_lt.1 hc)]
    have : (u₀ : ℝ) ≤ k' := by exact_mod_cast (show u₀ ≤ k' by omega)
    push_cast
    have hE0 : (0 : ℝ) ≤ #E := Nat.cast_nonneg _
    have : (1 / 2 + ε) * (#S : ℝ) = #E / 2 + #A / 2 + ε * #S := by rw [hScast]; ring
    linarith

end LargeN
