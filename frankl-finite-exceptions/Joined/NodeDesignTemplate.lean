module

public import Joined.NodePrefix

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_design_template {r q t m N g : ℕ}
    (hr : 0 < r) (hq : 12000 < q) (ht : r ≤ 100*t) (hm : t ≤ m)
    (hn : N+t ≤ r*g) (hN : r*g ≤ 2*N) :
    let z := 12*r/q+1
    let s := r*g-N-z
    z ≤ t ∧ N+s+z = r*g ∧
    ∃ (A : Row m) (label : Fin s ↪ Fin N), A.card+z = t ∧
      ∀ a b : ℕ, a ≤ t-z → b ≤ s →
      ∃ (M : Row m) (T : Row N), M ⊆ A ∧ M.card = a ∧ T ⊆ univ.map label ∧ T.card = b ∧
        T = (univ.filter fun j : Fin s => j.val < T.card).map label := by
  intro z s
  have hq₀ : 0 < q := by omega
  have hz : z ≤ t := by
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul hq₀).mpr
    have : t * 12000 ≤ t*q := Nat.mul_le_mul_left _ hq.le
    omega
  have hs : s ≤ N := (Nat.sub_le _ z).trans (Nat.sub_le_iff_le_add.mpr (by rw [← two_mul];exact hN))
  have hA : t-z ≤ m := (Nat.sub_le _ _).trans hm
  let A := (univ : Row (t-z)).map (Fin.castLEEmb hA)
  have hcard : A.card = t-z := by simp [A]
  have hnz : N+z ≤ r*g := (Nat.add_le_add_left hz _).trans hn
  have he : N+s+z = r*g := by
    rw [Nat.add_assoc,show s+z = r*g-N from Nat.sub_add_cancel (Nat.le_sub_of_add_le (by rw [Nat.add_comm];exact hnz)),Nat.add_sub_of_le ((Nat.le_add_right N z).trans hnz)]
  refine ⟨hz,he,A,Fin.castLEEmb hs,by rw [hcard,Nat.sub_add_cancel hz],?_⟩
  intro a b ha hb
  obtain ⟨M,hm,hM⟩ := exists_subset_card_eq (s:=A) (ha.trans hcard.ge)
  obtain ⟨T,ht,hT,hprefix⟩ := node_prefix (Fin.castLEEmb hs) hb
  exact ⟨M,T,hm,hM,ht,hT,hprefix⟩

end Window.Pairs
