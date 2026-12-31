module
public import OneSymbol.Charging

@[expose] public noncomputable section
namespace OneSymbol
open Finset SpreadLemma Real
open scoped Classical
variable {n k l : ℕ} {p t b m s ε : ℝ} {E : Submodule (RF n l) (Coeff (RF n l) n)}

theorem conditional_bound (a : Plan n t ε b m)
    (ideal : ∀ I f, f ∈ E → shift I f ∈ E)
    (zero : ∀ f ∈ E, ∀ g ∈ E, mulCoeff f g = 0)
    (vis : ∀ U S, S ∈ visible (restricted E U) → Witness E S U)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (he : 0 < ε) (S : Sites n) :
    avg t (fun X => flag (S ∈ visible (restricted E (S ∪ X)))) ≤
      flag (b < S.card) + ε + ∑ Z ∈ outputs a E, bill t m Z S := by
  let B := outputs a E
  let ok := fun X => S ∈ visible (restricted E (S ∪ X))
  let bad := fun X => ok X ∧ ¬ reached m B S X
  have hr := reached_bound ht ht1 m B S
  have hbad : avg t (fun X => flag (bad X)) ≤ flag (b < S.card) + ε := by
    by_cases h : b < S.card
    · rw [flag_yes h]
      have h1 := avg_mono ht ht1 (f := fun X => flag (bad X)) (g := fun _ => 1)
        (fun X => by unfold flag; split <;> norm_num)
      rw [avg_const] at h1
      exact h1.trans (le_add_of_nonneg_right he.le)
    rw [flag_no h, zero_add, avg_flag]
    let w := fun X => @ite ℝ (bad X) (Classical.propDecidable _) (biasedW t X) 0
    by_contra! hx
    have good (X) (hw : w X ≠ 0) : bad X := by
      by_contra hn
      exact hw (by simp [w,hn])
    obtain ⟨X,Z,hw,hz,hs,hsub,hsize,hd⟩ := first_piece a ideal zero (le_of_not_gt h) w
      (fun X => by by_cases hh : bad X <;> simp [w,hh,biasedW_nonneg ht ht1])
      (fun X => by unfold w; split; exact le_rfl; exact biasedW_nonneg ht ht1 X)
      hx.le he (fun X hw => vis _ _ (good X hw).1)
    apply (good X hw).2
    refine ⟨Z,mem_filter.mpr ⟨mem_univ _,hz,hsize⟩,⟨hs,hd⟩,?_⟩
    intro i hi
    exact (mem_union.mp (hsub (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  refine le_trans ?_ (add_le_add hbad hr)
  rw [← avg_add]
  apply avg_mono ht ht1
  intro X
  change flag (ok X) ≤ flag (bad X) + flag (reached m B S X)
  unfold flag bad
  split_ifs <;> norm_num; tauto

theorem convert_bound (a : Plan n t ε b m)
    (ideal : ∀ I f, f ∈ E → shift I f ∈ E)
    (zero : ∀ f ∈ E, ∀ g ∈ E, mulCoeff f g = 0)
    (vis : ∀ U S, S ∈ visible (restricted E U) → Witness E S U)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hpt : (1-p)*t = p) (he : 0 < ε) (hs : 1 ≤ s) :
    (∑ U : Sites n, p^U.card * (1-2*p)^(n-U.card) * (visible (restricted E U)).card) ≤
      exp (n*p-b/2) + ε + mass p (outputs a E) * exp (costBound s b m) := by
  have hsub (U : Sites n) (S) (hS : S ∈ visible (restricted E U)) : S ⊆ U := by
    obtain ⟨f,_,hf,_,h⟩ := vis U S hS
    exact h S hf
  rw [← law hpt (fun U => visible (restricted E U)) hsub]
  refine (avg_mono hp hp1 (conditional_bound a ideal zero vis ht ht1 he)).trans ?_
  rw [avg_add,avg_add,avg_const,avg_sum p (outputs a E) (bill t m)]
  apply add_le_add (add_le_add_left (large_tail hp hp1 n b) _)
  unfold mass
  rw [sum_mul]
  exact sum_le_sum fun Z hZ => bill_bound hpt hp hp1 hs Z (mem_filter.mp hZ).2.2

theorem finite_conversion (hk : 3 ≤ k) (a : Plan n t ε b m)
    (G : Subgroup (Equiv.Perm (Fin n))) (F : Finset (Fin n → Fin k))
    (hf : Agrees F) (hg : StableWords G F)
    (hp : p = 1/(k:ℝ)) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hpt : (1-p)*t = p) (he : 0 < ε) (hs : 1 ≤ s) :
    ∃ B : Finset (Sites n),
      (∀ S ∈ B, ∀ T ∈ B, ∀ g ∈ G, ∀ h ∈ G,
        (S.map g.toEmbedding ∩ T.map h.toEmbedding).Nonempty) ∧
      (F.card : ℝ)/(k:ℝ)^n ≤ exp (n*p-b/2) + ε + mass p B * exp (costBound s b m) := by
  obtain ⟨E,ideal,zero,stable,_,vis,_,hd⟩ := certificate hk G F hf hg
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by rw [hp,div_le_iff₀ (by linarith : (0:ℝ) < k)]; linarith
  refine ⟨outputs a E,?_,?_⟩
  · intro S hS T hT
    exact outputs_intersect a.hp a.hp1 a.hL stable (mem_filter.mp hS).2.1 (mem_filter.mp hT).2.1
  refine hd.trans ?_
  have hc := convert_bound a ideal zero vis hp0 hp1 ht ht1 hpt he hs
  simpa only [hp,← mul_div_assoc,mul_one] using hc

end OneSymbol
