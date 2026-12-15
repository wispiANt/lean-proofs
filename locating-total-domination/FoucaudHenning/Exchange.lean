module

public import FoucaudHenning.Reserve
public import FoucaudHenning.Projection

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace FoucaudHenning
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Dropping coordinates from S is safe if the old outside population
remains dominated and the reservations cover every omitted outsider. -/
theorem exchange_td {S B : Finset V} (m : Marked G S) (p : P G S ⊆ B)
    (out : ∀ x ∉ S, ∃ y ∈ B, G.Adj x y)
    (duty : ∀ x ∉ S, x ∉ B → Duties G S (tr G (P G S) x) B) :
    TD G B := by
  intro b
  by_cases bs : b ∈ S
  · by_cases bp : b ∈ P G S
    · obtain ⟨z,zs,e⟩ := (mem_patterns G).mp (mem_filter.mp bp).2
      by_cases zb : z ∈ B
      · exact ⟨z,zb,(sees G e).symm⟩
      have single : tr G (P G S) z = {b} := by
        rw [← restrict_tr G (P_sub G S),e,inter_eq_left.mpr (singleton_subset_iff.mpr bp)]
      exact (duty z zs zb).2 b single
    obtain ⟨z,zp,e⟩ := m b bs bp
    exact ⟨z,p zp,(sees G e).symm⟩
  exact out b bs

theorem exchange_locate {S B : Finset V} (m : Marked G S) (p : P G S ⊆ B)
    (duty : ∀ x ∉ S, x ∉ B → Duties G S (tr G (P G S) x) B)
    (sep : ∀ x ∉ S, x ∉ B → ∀ y ∉ S, y ∉ B → tr G B x = tr G B y → x = y) :
    ∀ x ∉ B, ∀ y ∉ B, tr G B x = tr G B y → x = y := by
  intro x xb y yb e
  have eq := shrink G p e
  by_cases xs : x ∈ S
  · have xp : x ∉ P G S := fun h => xb (p h)
    by_cases ys : y ∈ S
    · exact owner_unique G m xs xp ys eq
    exact (xb ((duty y ys yb).1 x xs xp eq)).elim
  by_cases ys : y ∈ S
  · exact (yb ((duty x xs xb).1 y ys (fun h => yb (p h)) eq.symm)).elim
  exact sep x xs xb y ys yb e

theorem second_set {S D : Finset V} (td : TD G S) (m : Marked G S)
    (sub : S ⊆ D) (n : k G S + (D \ S).card ≤ k G D)
    (split : ∀ x ∉ D, ∀ y ∉ D, tr G D x = tr G D y →
      tr G (X G D) x = tr G (X G D) y → x = y) :
    ∃ B : Finset V, LTD G B ∧ B.card ≤ 2 * k G D := by
  obtain ⟨L,pl,_,cl,dom,proj⟩ := project G td
  obtain ⟨K,ck,r⟩ := reserve G td m (reps G D)
  let H := D \ S
  let B := (L ∪ H) ∪ (K ∪ X G D)
  have l : L ⊆ B := Subset.trans subset_union_left subset_union_left
  have p := pl.trans l
  have h : H ⊆ B := Subset.trans subset_union_right subset_union_left
  have u : K ⊆ B := Subset.trans subset_union_left subset_union_right
  have v : X G D ⊆ B := Subset.trans subset_union_right subset_union_right
  have omitted (x : V) (xs : x ∉ S) (xb : x ∉ B) : x ∉ D :=
    fun xd => xb (h (mem_sdiff.mpr ⟨xd,xs⟩))
  have duty (x : V) (xs : x ∉ S) (xb : x ∉ B) : Duties G S (tr G (P G S) x) B := by
    have rep := repeated G (omitted x xs xb) (fun g => xb (v g))
    have a := r _ rep
    rw [restrict_tr G ((P_sub G S).trans sub)] at a
    exact duties_mono G u a
  refine ⟨B,⟨exchange_td G m p ?_ duty,exchange_locate G m p duty ?_⟩,?_⟩
  · intro x xs
    obtain ⟨y,hy,a⟩ := dom x xs
    exact ⟨y,l hy,a⟩
  · intro x xs xb y ys yb e
    apply split x (omitted x xs xb) y (omitted y ys yb) _ (shrink G v e)
    have st := proj x xs y ys (shrink G l e)
    ext z
    rw [mem_tr,mem_tr]
    by_cases zd : z ∈ D
    · by_cases zs : z ∈ S
      · rw [adj_eq G st zs]
      rw [adj_eq G e (h (mem_sdiff.mpr ⟨zd,zs⟩))]
    simp [zd]
  · have size : B.card ≤ (L.card + H.card) + (K.card + (X G D).card) :=
      (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))
    have c := reps_card G D
    unfold H at size
    omega

end FoucaudHenning
