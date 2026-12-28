module

public import Joined.HiddenFieldExchangeTower
public import Joined.HiddenPartDriftSummation

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

theorem hidden_add_label_average {n d : ℕ} (mode : HiddenFieldMode) (X : Row n)
    (hFit : HiddenFieldMode.rec (motive := fun _ => Prop)
      (X.card+1 ≤ d) (X.card+1+d ≤ n) mode)
    (g : Row n → ℝ) :
    (𝔼 x ∈ Xᶜ, 𝔼 A ∈ hiddenPartRows mode d (insert x X), g A) =
      𝔼 A ∈ hiddenPartRows mode d X, g A := by
  classical
  have h := hidden_part_terminal_mean mode (Nat.le_succ X.card) hFit X rfl g
  have hSet : hiddenPartRows .contains (X.card+1) X =
      (slice n (X.card+1)).filter (X ⊆ ·) := by
    ext Y
    simp only [hiddenPartRows,mem_filter]
  rw [hSet,expect_supersets_by_extensions X rfl (Nat.le_succ X.card)] at h
  rw [show X.card.succ-X.card = 1 by omega] at h
  refine (expect_nbij (fun x : Fin n => ({x} : Row n)) ?_ ?_ ?_ ?_).trans h
  · intro x hx
    exact mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hx,card_singleton x⟩
  · intro x _
    have he : insert x X = X ∪ {x} := by ext y; simp [or_comm]
    rw [he]
  · intro x _ y _ he
    exact singleton_inj.mp he
  · intro A hA
    obtain ⟨x,hx⟩ := card_eq_one.mp (mem_powersetCard.mp hA).2
    exact ⟨x,(mem_powersetCard.mp hA).1 (by simp [hx]),hx.symm⟩

/-- In a step that deletes inside and adds outside, the outside
addition has zero drift and the remaining drift is the inside
deletion-and-reextension operator on the product hidden field. -/
theorem hidden_product_mixed_step_drift {n m d e : ℕ}
    (mode : HiddenFieldMode) (U : Row n) (V : Row m)
    (hI : HiddenFieldMode.rec (motive := fun _ => Prop) (U.card ≤ d) (U.card+d ≤ n) mode)
    (hO : HiddenFieldMode.rec (motive := fun _ => Prop)
      (V.card+1 ≤ e) (V.card+1+e ≤ m) mode) (he : e ≤ m)
    (g : Row n → Row m → ℝ) :
    let G (A : Row n) := 𝔼 B ∈ hiddenPartRows mode e V, g A B
    let F (X : Row n) (Y : Row m) :=
      𝔼 A ∈ hiddenPartRows mode d X, 𝔼 B ∈ hiddenPartRows mode e Y, g A B
    (𝔼 x ∈ U, 𝔼 y ∈ Vᶜ, (F (U.erase x) (insert y V)-F U V)) =
      hiddenPartDeletionDrift mode d G U := by
  intro G F
  have hV : Vᶜ.Nonempty := by
    have h : V.card < m := by
      cases mode <;> simp only [HiddenFieldMode.rec] at hO <;> omega
    rw [← card_pos,card_compl,Fintype.card_fin]
    omega
  have hY (X : Row n) : (𝔼 y ∈ Vᶜ, F X (insert y V)) = F X V := by
    dsimp only [F]
    rw [expect_comm]
    exact expect_congr rfl (fun A _ => hidden_add_label_average mode V hO (g A))
  simp only [expect_sub_distrib,expect_const hV,hY,hiddenPartDeletionDrift]
  refine congrArg₂ (· - ·) ?_ rfl
  apply expect_congr rfl
  intro x hx
  have hC : (U.erase x).card+1 = U.card := card_erase_add_one hx
  have hFit : HiddenFieldMode.rec (motive := fun _ => Prop)
      ((U.erase x).card+1 ≤ d) ((U.erase x).card+1+d ≤ n) mode := by rw [hC]; exact hI
  have H := hidden_add_label_average mode (U.erase x) hFit G
  exact H.symm

end WindowRanks
