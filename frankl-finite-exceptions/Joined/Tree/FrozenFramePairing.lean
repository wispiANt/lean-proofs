module

public import Joined.Tree.PrivateFrameAgreement
public import Joined.Tree.PrivateFrozenRankComparison

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- A split threshold depends on the two tested rows at each feasible
split. Its absolute disagreement is bounded by the sum of the two
row-test disagreements, with all bottom passes retained. -/
theorem split_threshold_test_distance {Ω I : Type*} (S : Finset Ω) (R : Finset I)
    (P Q H J : Ω → I → Prop) :
    (𝔼 p ∈ S, |(if ∃ i ∈ R, P p i ∧ Q p i then (1 : ℝ) else 0)-
      (if ∃ i ∈ R, H p i ∧ J p i then 1 else 0)|) ≤
      ∑ i ∈ R, (𝔼 p ∈ S, (|(if P p i then (1 : ℝ) else 0)-(if H p i then 1 else 0)|+
        |(if Q p i then (1 : ℝ) else 0)-(if J p i then 1 else 0)|)) := by
  let e (p : Ω) (i : I) := |(if P p i then (1 : ℝ) else 0)-(if H p i then 1 else 0)|+
    |(if Q p i then (1 : ℝ) else 0)-(if J p i then 1 else 0)|
  change _ ≤ ∑ i ∈ R, 𝔼 p ∈ S, e p i
  rw [← expect_sum_comm]
  refine expect_le_expect fun p _ => ?_
  have hn (i : I) : 0 ≤ e p i := add_nonneg (abs_nonneg _) (abs_nonneg _)
  by_cases h : ∀ i ∈ R, (P p i ↔ H p i) ∧ (Q p i ↔ J p i)
  · have he : (∃ i ∈ R, P p i ∧ Q p i) ↔ ∃ i ∈ R, H p i ∧ J p i := by
      constructor
      · rintro ⟨i,hi,hp,hq⟩
        exact ⟨i,hi,(h i hi).1.mp hp,(h i hi).2.mp hq⟩
      · rintro ⟨i,hi,hp,hq⟩
        exact ⟨i,hi,(h i hi).1.mpr hp,(h i hi).2.mpr hq⟩
    have hz := sum_nonneg (s := R) fun i _ => hn i
    by_cases hp : ∃ i ∈ R, P p i ∧ Q p i
    · simpa only [hp,he.mp hp,ite_true,sub_self,abs_zero] using hz
    · have hq := mt he.mpr hp
      simpa only [hp,hq,ite_false,sub_self,abs_zero] using hz
  · push Not at h
    obtain ⟨i,hi,he⟩ := h
    have h₁ : 1 ≤ e p i := by
      by_cases hp : P p i <;> by_cases hh : H p i <;> by_cases hq : Q p i <;> by_cases hj : J p i <;>
        simp_all [e]
    have h₂ : |(if ∃ i ∈ R, P p i ∧ Q p i then (1 : ℝ) else 0)-
      (if ∃ i ∈ R, H p i ∧ J p i then 1 else 0)| ≤ 1 := by split <;> split <;> norm_num
    exact h₂.trans (h₁.trans (single_le_sum (fun j _ => hn j) hi))

/-- The same comparison with an explicit decision for the two
existential tests, so a concrete experiment can reuse either rule. -/
theorem split_threshold_distance_with_decisions {Ω I : Type*} (S : Finset Ω) (R : Finset I)
    (P Q H J : Ω → I → Prop)
    (D : ∀ p, Decidable (∃ i ∈ R, P p i ∧ Q p i))
    (E : ∀ p, Decidable (∃ i ∈ R, H p i ∧ J p i)) :
    (𝔼 p ∈ S, |(@ite ℝ (∃ i ∈ R, P p i ∧ Q p i) (D p) 1 0)-
      (@ite ℝ (∃ i ∈ R, H p i ∧ J p i) (E p) 1 0)|) ≤
      ∑ i ∈ R, (𝔼 p ∈ S, (|(if P p i then (1 : ℝ) else 0)-(if H p i then 1 else 0)|+
        |(if Q p i then (1 : ℝ) else 0)-(if J p i then 1 else 0)|)) := by
  refine le_trans (le_of_eq (expect_congr rfl fun p (_ : p ∈ S) => ?_))
    (split_threshold_test_distance S R P Q H J)
  by_cases hp : ∃ i ∈ R, P p i ∧ Q p i <;> by_cases hq : ∃ i ∈ R, H p i ∧ J p i <;>
    simp only [hp,hq,ite_true,ite_false]

set_option maxHeartbeats 850000 in
/-- A function attached to the unordered aggregate can be moved
outside the conditional frozen order means. -/
theorem aggregate_frame_conditional_pairing {m N k l : ℕ} (A : Row m) (B : Row N)
    (hA : A ∈ slice m k) (hB : B ∈ slice N l)
    (F : Equiv.Perm (Fin m) × Equiv.Perm (Fin N) → ℝ)
    (w : Row m → Row N → ℝ) :
    let H (X : Row m) (Y : Row N) :=
      𝔼 π ∈ univ.filter (fun π : Equiv.Perm (Fin m) => π • A = X),
        𝔼 ρ ∈ univ.filter (fun ρ : Equiv.Perm (Fin N) => ρ • B = Y), F (π,ρ)
    (𝔼 π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), F π*w (π.1 • A) (π.2 • B)) =
      𝔼 π : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), H (π.1 • A) (π.2 • B)*w (π.1 • A) (π.2 • B) := by
  intro H
  obtain ⟨R,hR,hRD⟩ := private_frame_order_disintegration A hA
  obtain ⟨T,hT,hTD⟩ := private_frame_order_disintegration B hB
  let S := (univ : Finset (Equiv.Perm (Fin m))).filter (fun π => π • A = A)
  let V := (univ : Finset (Equiv.Perm (Fin N))).filter (fun ρ => ρ • B = B)
  have hS : S.Nonempty := ⟨1,mem_filter.mpr ⟨mem_univ _,one_smul _ _⟩⟩
  have hV : V.Nonempty := ⟨1,mem_filter.mpr ⟨mem_univ _,one_smul _ _⟩⟩
  have htransport (Z : Equiv.Perm (Fin m) × Equiv.Perm (Fin N) → ℝ) :
      (𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), Z p) =
        𝔼 X ∈ slice m k, 𝔼 π ∈ S, 𝔼 Y ∈ slice N l, 𝔼 ρ ∈ V, Z (R X*π,T Y*ρ) := by
    rw [← univ_product_univ,expect_product]
    calc
      _ = 𝔼 π : Equiv.Perm (Fin m), 𝔼 Y ∈ slice N l, 𝔼 ρ ∈ V, Z (π,T Y*ρ) :=
        expect_congr rfl fun π _ => hTD (fun ρ => Z (π,ρ))
      _ = _ := hRD _
  rw [htransport,htransport]
  refine expect_congr rfl fun X hx => ?_
  rw [expect_comm,expect_comm (s := S) (t := slice N l)]
  refine expect_congr rfl fun Y hy => ?_
  have hr (π : Equiv.Perm (Fin m)) (hp : π ∈ S) : (R X*π) • A = X := by
    rw [mul_smul,(mem_filter.mp hp).2,(hR X hx).1]
  have ht (ρ : Equiv.Perm (Fin N)) (hp : ρ ∈ V) : (T Y*ρ) • B = Y := by
    rw [mul_smul,(mem_filter.mp hp).2,(hT Y hy).1]
  have he (G : Equiv.Perm (Fin m) × Equiv.Perm (Fin N) → ℝ) :
      (𝔼 π ∈ S, 𝔼 ρ ∈ V, G (R X*π,T Y*ρ)*w ((R X*π) • A) ((T Y*ρ) • B)) =
      (𝔼 π ∈ S, 𝔼 ρ ∈ V, G (R X*π,T Y*ρ))*w X Y := by
    rw [mul_comm,mul_expect]
    refine expect_congr rfl fun π hp => ?_
    rw [mul_expect]
    exact expect_congr rfl fun ρ hq => by rw [hr π hp,ht ρ hq,mul_comm]
  change (𝔼 π ∈ S, 𝔼 ρ ∈ V, F (R X*π,T Y*ρ)* w ((R X*π) • A) ((T Y*ρ) • B)) = _
  rw [he]
  have hleft : (𝔼 π ∈ S, 𝔼 ρ ∈ V, F (R X*π,T Y*ρ)) = H X Y := by
    calc
      _ = 𝔼 π ∈ S, 𝔼 ρ ∈ univ.filter (fun ρ => ρ • B = Y), F (R X*π,ρ) :=
        expect_congr rfl fun π _ => conditional_frame_order B Y (T Y) (hT Y hy).1 _
      _ = _ := conditional_frame_order A X (R X) (hR X hx).1
        (fun π => 𝔼 ρ ∈ univ.filter (fun ρ => ρ • B = Y), F (π,ρ))
  rw [hleft]
  symm
  calc
    _ = 𝔼 π ∈ S, 𝔼 ρ ∈ V, H X Y*w X Y :=
      expect_congr rfl fun π hp => expect_congr rfl fun ρ hq => by rw [hr π hp,ht ρ hq]
    _ = _ := by rw [expect_const hV,expect_const hS]

end WindowTree
