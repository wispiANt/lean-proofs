module

public import Joined.HiddenAdditionPopulation

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 480000

private theorem expect_variance_le_square {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) :
    (𝔼 x ∈ S, (f x-(𝔼 y ∈ S, f y))^2) ≤ 𝔼 x ∈ S, (f x)^2 := by
  by_cases hS : S.Nonempty
  · let m := 𝔼 y ∈ S, f y
    change (𝔼 x ∈ S, (f x-m)^2) ≤ _
    have h (x : Ω) : (f x-m)^2 = (f x)^2-(2*m)*f x+m^2 := by ring
    simp only [h,expect_add_distrib,expect_sub_distrib,← mul_expect,expect_const hS]
    change (𝔼 x ∈ S, (f x)^2)-2*m*m+m^2 ≤ _
    nlinarith only [sq_nonneg m]
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    simp [he]

/-- The actual one-label addition has second moment bounded by the
conditional hidden square norm, divided by the unobserved margin. -/
theorem hidden_part_addition_square_bound {n d : ℕ} (mode : HiddenFieldMode)
    (X : Row n) (g : Row n → ℝ) (hd : d ≤ n)
    (hRoom : HiddenFieldMode.rec (motive := fun _ => Prop)
      (X.card+2 ≤ d) (X.card+d+2 ≤ n) mode) :
    let den : ℝ := HiddenFieldMode.rec (motive := fun _ => ℝ)
      ((d-X.card : ℕ) : ℝ) ((n-X.card-d : ℕ) : ℝ) mode
    let B := 𝔼 A ∈ hiddenPartRows mode d X, g A
    (𝔼 x ∈ Xᶜ, ((𝔼 A ∈ hiddenPartRows mode d (insert x X), g A)-B)^2) ≤
      (𝔼 A ∈ hiddenPartRows mode d X, (g A)^2)/den := by
  classical
  intro den B
  have hComp : Xᶜ.card = n-X.card := by rw [card_compl,Fintype.card_fin]
  cases mode with
  | contains =>
    change X.card+2 ≤ d at hRoom
    let D := Xᶜ.powersetCard (d-X.card)
    let F := fun A => g (X ∪ A)
    have hBase (G : Row n → ℝ) :
        (𝔼 A ∈ hiddenPartRows .contains d X, G A) =
          𝔼 A ∈ D, G (X ∪ A) := by
      have hEq : hiddenPartRows .contains d X = (slice n d).filter (X ⊆ ·) := by
        ext A
        simp only [hiddenPartRows,mem_filter]
      rw [hEq]
      exact expect_supersets_by_extensions X rfl (show X.card ≤ d by omega) G
    have hStep (x : Fin n) (hx : x ∈ Xᶜ) :
        (𝔼 A ∈ hiddenPartRows .contains d (insert x X), g A) =
          𝔼 A ∈ D.filter (fun A => x ∈ A), F A := by
      have hX : Disjoint X {x} := disjoint_singleton_right.mpr (mem_compl.mp hx)
      have H := expect_containing_extensions_with_test X {x} hX rfl (by omega : X.card ≤ d) g
      have hUnion : insert x X = X ∪ {x} := by rw [union_comm,singleton_union]
      rw [hUnion]
      simpa only [singleton_subset_iff,D,F] using H
    dsimp only [B,den,HiddenFieldMode.rec]
    rw [hBase g,hBase (fun A => (g A)^2)]
    have hExpected : (𝔼 x ∈ Xᶜ, ((𝔼 A ∈ hiddenPartRows .contains d (insert x X), g A)-
        (𝔼 A ∈ D, F A))^2) =
        𝔼 x ∈ Xᶜ, ((𝔼 A ∈ D.filter (fun A => x ∈ A), F A)-(𝔼 A ∈ D, F A))^2 :=
      expect_congr rfl (fun x hx => congrArg (fun t : ℝ => (t-(𝔼 A ∈ D, F A))^2) (hStep x hx))
    rw [hExpected]
    have H := hidden_addition_population_variance Xᶜ (d := d-X.card) .contains
      (by omega) (by omega) F
    change (𝔼 x ∈ Xᶜ, ((𝔼 A ∈
      @filter _ (fun A : Row n => x ∈ A) (fun A => Classical.propDecidable (x ∈ A)) D, F A)-
        (𝔼 A ∈ D, F A))^2) ≤
      (𝔼 A ∈ D, (F A-(𝔼 B ∈ D, F B))^2)/((d-X.card : ℕ) : ℝ) at H
    simp only [filter_congr_decidable D (fun A : Row n => _ ∈ A)
      (fun A => Classical.propDecidable (_ ∈ A))] at H
    exact H.trans (div_le_div_of_nonneg_right (expect_variance_le_square D F) (by positivity))
  | avoids =>
    change X.card+d+2 ≤ n at hRoom
    let D := Xᶜ.powersetCard d
    have hBase (G : Row n → ℝ) :
        (𝔼 A ∈ hiddenPartRows .avoids d X, G A) = 𝔼 A ∈ D, G A := by
      have H := expect_avoiding_extensions_with_test (d := d) X ∅ G
      have hf : D.filter (Disjoint (∅ : Row n)) = D := by ext A; simp
      rw [union_empty,show Xᶜ.powersetCard d = D from rfl,hf] at H
      exact H
    have hStep (x : Fin n) :
        (𝔼 A ∈ hiddenPartRows .avoids d (insert x X), g A) =
          𝔼 A ∈ D.filter (fun A => x ∉ A), g A := by
      simpa only [union_comm X {x},singleton_union,disjoint_singleton_left] using
        expect_avoiding_extensions_with_test (d := d) X {x} g
    dsimp only [B,den,HiddenFieldMode.rec]
    rw [hBase g,hBase (fun A => (g A)^2)]
    simp only [hStep]
    have H := hidden_addition_population_variance Xᶜ (d := d) .avoids
      (by omega) (by omega) g
    rw [show Xᶜ.card-d = n-X.card-d from by rw [hComp]] at H
    change (𝔼 x ∈ Xᶜ, ((𝔼 A ∈
      @filter _ (fun A : Row n => x ∉ A) (fun A => Classical.propDecidable (x ∉ A)) D, g A)-
        (𝔼 A ∈ D, g A))^2) ≤
      (𝔼 A ∈ D, (g A-(𝔼 B ∈ D, g B))^2)/((n-X.card-d : ℕ) : ℝ) at H
    simp only [filter_congr_decidable D (fun A : Row n => _ ∉ A)
      (fun A => Classical.propDecidable (_ ∉ A))] at H
    exact H.trans (div_le_div_of_nonneg_right (expect_variance_le_square D g) (by positivity))

end WindowRanks
