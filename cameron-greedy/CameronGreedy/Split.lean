module
public import CameronGreedy.Orbit
import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section
namespace CameronGreedy
open Finset Equiv

variable {n r : ℕ} (B : Finset (Point n r)) (S : Finset (Fin n)) (i : Fin n)

def countIn := (S.filter fun j => column B j = column B i).card

theorem count_eq {i j : Fin n} (h : column B i = column B j) :
    countIn B S i = countIn B S j := by simp only [countIn,h]

theorem count_pos (hi : i ∈ S) : 0 < countIn B S i :=
  card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩

theorem count_mono {S T : Finset (Fin n)} (h : S ⊆ T) :
    countIn B S i ≤ countIn B T i :=
  card_le_card (filter_subset_filter _ h)

theorem count_add : countIn B S i + countIn B Sᶜ i = countIn B univ i := by
  unfold countIn
  rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _)
    disjoint_compl_right), ← filter_union, union_compl]

def splitGroup : Subgroup (Perm (Fin n)) :=
  stabilizer (sym n) B ⊓ stabilizer (sym n) ({⟨S,rfl⟩} : Finset (Point n S.card))

theorem mem_split (g : Perm (Fin n)) :
    g ∈ splitGroup B S ↔ g ∈ stabilizer (sym n) B ∧ ∀ k, g k ∈ S ↔ k ∈ S := by
  change (_ ∧ ∀ x ∈ ({⟨S,rfl⟩} : Finset (Point n S.card)), ∀ k, g k ∈ x.val ↔ k ∈ x.val) ↔ _
  simp

theorem orbit_split :
    MulAction.orbit (splitGroup B S) i =
      ↑(univ.filter fun j => column B j = column B i ∧ (j ∈ S ↔ i ∈ S)) := by
  ext j
  simp only [MulAction.mem_orbit_iff, mem_coe, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨ha,hb⟩ := (mem_split B S g.val).mp g.property
    exact ⟨(column_eq B _ _).mpr fun x hx => ha x hx i, hb i⟩
  · rintro ⟨he,hs⟩
    have h : swap i j ∈ splitGroup B S := by
      refine (mem_split B S _).mpr ⟨column_swap B he.symm, fun k => ?_⟩
      rw [swap_apply_def]
      split
      · subst k; exact hs
      · split
        · subst k; exact hs.symm
        · rfl
    exact ⟨⟨swap i j,h⟩, swap_apply_left _ _⟩

noncomputable def size := Nat.card (splitGroup B S)

theorem size_pos : 0 < size B S := Nat.card_pos

theorem size_child (x : Point n r) :
    size B x.val = order (sym n) (insert x B) := by
  have e : splitGroup B x.val = stabilizer (sym n) (insert x B) := by
    ext g
    rw [mem_split, mem_child, act_fixed]
    rfl
  rw [size, e, order]

theorem size_empty : size B ∅ = order (sym n) B := by
  have e : splitGroup B ∅ = stabilizer (sym n) B := by
    ext g
    simp [mem_split]
  rw [size,e,order]

theorem order_fix :
    size B S = (if i ∈ S then countIn B S i else countIn B Sᶜ i) *
      Nat.card (MulAction.stabilizer (splitGroup B S) i) := by
  have k := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (splitGroup B S) i)
  rw [Nat.card_prod, orbit_split, Nat.card_coe_set_eq, Set.ncard_coe_finset] at k
  rw [size, ← k]
  congr 1
  unfold countIn
  split
  · next h =>
      congr 1
      ext j
      simp [h, and_comm]
  · next h =>
      congr 1
      ext j
      simp [h, and_comm]

theorem fix_insert (g : Perm (Fin n)) (hg : g i = i) :
    g ∈ splitGroup B (insert i S) ↔ g ∈ splitGroup B S := by
  rw [mem_split, mem_split]
  apply and_congr_right
  intro _
  have e (k) : g k = i ↔ k = i := by rw [← hg, g.injective.eq_iff, hg]
  constructor
  · intro h k
    by_cases hk : k = i
    · subst k; rw [hg]
    simpa [e,hk] using h k
  · intro h k
    simp [e,h]

theorem ratio (hi : i ∉ S) :
    size B S * countIn B (insert i S) i = size B (insert i S) * countIn B Sᶜ i := by
  let e : MulAction.stabilizer (splitGroup B (insert i S)) i ≃
      MulAction.stabilizer (splitGroup B S) i :=
    { toFun := fun g => ⟨⟨g.val.val,(fix_insert B S i _ g.property).mp g.val.property⟩,g.property⟩
      invFun := fun g => ⟨⟨g.val.val,(fix_insert B S i _ g.property).mpr g.val.property⟩,g.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [order_fix B S i, order_fix B (insert i S) i, ite_eq_right hi, ite_eq_left (mem_insert_self _ _),
    Nat.card_congr e]
  ac_rfl

end CameronGreedy
