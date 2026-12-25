module

public import Shen.Structure.Staircase.Distances
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace BrualdiShen.Staircase
open Finset

variable {R C : Type*} [Fintype R] [DecidableEq R] {A : R → C → ℤ}

/-- A deletion is charged once even if a mismatch also occurs there. -/
def cost (A : R → C → ℤ) (D : Finset R) (x y : C) (d : ℤ) : ℕ :=
  (D ∪ univ.filter (fun i => A i x ≠ d * A i y)).card

theorem cost_bound {D E : Finset R} (he : E ⊆ D) (x y : C) (d : ℤ) :
    cost A E x y d ≤ D.card + #{i : {i // i ∉ D} | A i x ≠ d * A i y} := by
  let T := univ.filter (fun i : {i // i ∉ D} => A i x ≠ d * A i y)
  let e : {i // i ∉ D} ↪ R := ⟨Subtype.val, Subtype.val_injective⟩
  have sub : E ∪ univ.filter (fun i => A i x ≠ d * A i y) ⊆ D ∪ T.map e := by
    intro i hi
    by_cases h : i ∈ D
    · exact mem_union_left _ h
    have hi' := (mem_union.mp hi).resolve_left (fun hi => h (he hi))
    exact mem_union_right _ (mem_map.mpr ⟨⟨i,h⟩, mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp hi').2⟩, rfl⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by rw [card_map]))

/-- The full-sample deletion dominates all leave-one-out deletions.
The bound includes the case of no surviving rows. -/
theorem leave_one_out [Fintype C] (hs : ∀ i x, IsSign (A i x)) (a : C)
    (D : Finset R) (E : C → Finset R) (he : ∀ x, E x ⊆ D)
    (hn : ∀ x y z, ¬ Cross (fun (i : {i // i ∉ D}) w => A i w) x y z)
    (f : C → ℕ) (cap : ∀ x, f x ≤ Fintype.card R)
    (h : ∀ x y, x ≠ y → ∀ d, IsSign d → f x ≤ cost A (E x) x y d) :
    ∑ x, f x ≤ Fintype.card C * D.card + 4 * Fintype.card R := by
  let g := fun x => f x - D.card
  have hc : Fintype.card {i // i ∉ D} = Fintype.card R - D.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hg : Charge (fun (i : {i // i ∉ D}) w => A i w) g := by
    constructor
    · intro x
      rw [hc]
      exact Nat.sub_le_sub_right (cap x) _
    intro x y hne d hd
    have := (h x y hne d hd).trans (cost_bound (he x) x y d)
    exact Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; exact this)
  have total : ∑ x, g x ≤ 4 * Fintype.card R := by
    by_cases b : Nonempty {i // i ∉ D}
    · exact (hg.total (fun i w => hs i w) b.some a hn).trans
        (Nat.mul_le_mul_left _ (by rw [hc]; exact Nat.sub_le ..))
    have empty : IsEmpty {i // i ∉ D} := not_nonempty_iff.mp b
    have hz (x) : g x = 0 := Nat.eq_zero_of_le_zero (by
      simpa only [Fintype.card_eq_zero] using hg.cap x)
    simp [hz]
  calc
    _ ≤ ∑ x, (D.card + g x) := sum_le_sum fun x _ => by dsimp [g]; omega
    _ ≤ _ := by simpa [sum_add_distrib] using Nat.add_le_add_left total (Fintype.card C * D.card)

def fiber (A : R → C → ℤ) (x y z : C) (u v : ℤ) : Finset R :=
  univ.filter fun i => A i x * A i y = u ∧ A i x * A i z = v

/-- One fixed choice per ordered column triple, shared by every dictionary. -/
structure Rule (A : R → C → ℤ) (L : C → C → C → Finset R) : Prop where
  realizes : ∀ x y z, ∃ u v, IsSign u ∧ IsSign v ∧ L x y z = fiber A x y z u v
  minimal : ∀ x y z u v, IsSign u → IsSign v → (L x y z).card ≤ (fiber A x y z u v).card

omit [DecidableEq R] in
theorem exists_rule (A : R → C → ℤ) : ∃ L, Rule A L := by
  classical
  have aux (x y z : C) : ∃ L : Finset R,
      (∃ u v, IsSign u ∧ IsSign v ∧ L = fiber A x y z u v) ∧
      ∀ u v, IsSign u → IsSign v → L.card ≤ (fiber A x y z u v).card := by
    let P := fun n => ∃ u v, IsSign u ∧ IsSign v ∧ (fiber A x y z u v).card = n
    have hex : ∃ n, P n := ⟨_, 1, 1, .inl rfl, .inl rfl, rfl⟩
    obtain ⟨u,v,hu,hv,e⟩ := Nat.find_spec hex
    exact ⟨_, ⟨u,v,hu,hv,rfl⟩, fun a b ha hb => e.le.trans
      (Nat.find_min' hex ⟨a,b,ha,hb,rfl⟩)⟩
  choose L hl using aux
  exact ⟨L, fun x y z => (hl x y z).1, fun x y z => (hl x y z).2⟩

def deleted (L : C → C → C → Finset R) (S : Finset C) : Finset R :=
  S.biUnion fun x => S.biUnion fun y => S.biUnion fun z => L x y z

variable {L : C → C → C → Finset R}

omit [Fintype R] in
theorem deleted_mono {S T : Finset C} (h : S ⊆ T) : deleted L S ⊆ deleted L T := by
  intro i hi
  simp only [deleted, mem_biUnion] at hi ⊢
  obtain ⟨x,hx,y,hy,z,hz,e⟩ := hi
  exact ⟨x,h hx,y,h hy,z,h hz,e⟩

omit [Fintype R] in
theorem deleted_bound (L : C → C → C → Finset R) (S : Finset C) :
    (deleted L S).card ≤ ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, (L x y z).card :=
  card_biUnion_le.trans (sum_le_sum fun _ _ =>
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))

theorem Rule.clean (h : Rule A L) {S : Finset C} {x y z : C}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    ¬ Cross (fun (i : {i // i ∉ deleted L S}) w => A i w) x y z := by
  intro hc
  obtain ⟨u,v,hu,hv,e⟩ := h.realizes x y z
  obtain ⟨i,hi⟩ := hc u v hu hv
  apply i.property
  simp only [deleted, mem_biUnion]
  exact ⟨x,hx,y,hy,z,hz,by rw [e]; exact mem_filter.mpr ⟨mem_univ _,hi⟩⟩

variable {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq C]

/-- Cost bound for an arbitrary sample with replacement. Deleting a position
does not remove another position that happens to hold the same column. -/
theorem Rule.sample_bound (h : Rule A L) (hs : ∀ i x, IsSign (A i x))
    (p : I → C) (a : I) (f : I → ℕ) (cap : ∀ x, f x ≤ Fintype.card R)
    (test : ∀ x y, x ≠ y → ∀ d, IsSign d →
      f x ≤ cost A (deleted L ((univ.erase x).image p)) (p x) (p y) d) :
    ∑ x, f x ≤ Fintype.card I * (∑ x, ∑ y, ∑ z, (L (p x) (p y) (p z)).card)
      + 4 * Fintype.card R := by
  let S := univ.image p
  have hp (x : I) : p x ∈ S := mem_image_of_mem p (mem_univ x)
  have he (x : I) : deleted L ((univ.erase x).image p) ⊆ deleted L S :=
    deleted_mono (image_mono p (erase_subset _ _))
  have hn (x y z : I) :
      ¬ Cross (fun (i : {i // i ∉ deleted L S}) w => A i (p w)) x y z := by
    intro hc
    apply h.clean (hp x) (hp y) (hp z)
    intro u v hu hv
    exact hc u v hu hv
  refine (leave_one_out (fun i x => hs i (p x)) a (deleted L S) _ he hn f cap test).trans ?_
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  have im (g : C → ℕ) : ∑ x ∈ S, g x ≤ ∑ x, g (p x) :=
    sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  refine (deleted_bound L S).trans ?_
  refine (im (fun x => ∑ y ∈ S, ∑ z ∈ S, (L x y z).card)).trans (sum_le_sum ?_)
  intro x _
  refine (im (fun y => ∑ z ∈ S, (L (p x) y z).card)).trans (sum_le_sum ?_)
  exact fun y _ => im (fun z => (L (p x) (p y) z).card)

end BrualdiShen.Staircase
