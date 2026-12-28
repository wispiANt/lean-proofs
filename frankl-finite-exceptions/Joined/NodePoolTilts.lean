module

public import Joined.NodeAllocation
public import Joined.NodeCyclicFull

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_pool_tilts {m N s r K g H marks : ℕ} (label : Fin s ↪ Fin N)
    (A B : Finset ℕ) (hd : Disjoint A B) (hr : 0 < r) (ha : r ≤ 3*A.card) (hb : r ≤ 3*B.card)
    (hslot : ∀ b : ℕ, r ≤ 3*b → 4*(s/b+1) ≤ g)
    (T : Row N) (ht : T ⊆ univ.map label)
    (hp : T = (univ.filter fun j : Fin s => j.val < T.card).map label)
    (w : Fin m → ℝ) (v : Fin N → ℝ) (X Y : ℝ)
    (hw : NodeCyclicTilt r K H marks w X) (hv : NodeCyclicTilt r g H T.card v Y)
    (U : Finset ℕ) (hu : U ⊆ A ∨ U ⊆ B) (b : ℕ) (he : U.card = b)
    (hb₀ : 0 < b) (hbr : 5*b ≤ 3*r) :
    let Q := nodeRecipients label A B U
    Q ⊆ univ.map label ∧ 4*Q.card ≤ b*g ∧
    ∃ j z : ℕ, T.card = j+z ∧ (T ∩ Q).card = z ∧
      (∀ k, b*(K-H) ≤ k → k ≤ b*(K+H) → NodeTiltBound k marks 0 w (b*X)) ∧
      (∀ l, b*(g-H) ≤ l → l ≤ b*(g+H) → NodeTiltBound l j z v (b*Y)) := by
  intro Q
  have ha' : 0 < A.card := by omega
  have hb' : 0 < B.card := by omega
  obtain ⟨h₁,_,C,I,hc,_,hi,_,hpref⟩ :=
    node_allocation label A B hd ha' hb' (hslot _ ha) (hslot _ hb) U hu
  rw [he] at h₁ hi
  have hrows : r ≤ 3*C.card := by rcases hc with rfl|rfl <;> assumption
  have hsize : T.card ≤ s := by simpa using card_le_card ht
  have hz : (T ∩ Q).card ≤ T.card := card_le_card inter_subset_left
  refine ⟨(node_recipients label A B hd ha' hb').2.2.1 U,h₁,
    T.card-(T ∩ Q).card,(T ∩ Q).card,(Nat.sub_add_cancel hz).symm,rfl,
    hw b C.card marks 0 I hb₀ hbr hrows hi rfl (Nat.zero_le _),
    hv b C.card _ _ I hb₀ hbr hrows hi (Nat.sub_add_cancel hz) ?_⟩
  exact le_of_eq ((congrArg (fun S => (S ∩ Q).card) hp).trans (hpref _ hsize))

end Window.Pairs
