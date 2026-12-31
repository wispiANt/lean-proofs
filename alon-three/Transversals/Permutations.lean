module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

-- Sampling
section
/-
Containment under sampling without replacement. This only uses
invariance under exchanging any two objects of the same list, as
holds for independent uniform permutations of the lists.
-/

open Finset
namespace MaximumTransversals.Sampling
variable {A Y : Type*} [DecidableEq A] [Fintype Y]

/-- Every a has a list B in which the number discarded is at
most a σ fraction. For each b in B an injective change to the
outcome can send an occurrence of a to b, preserving all other
occurrences away from a and b. Swapping them suffices. -/
def SymmetricLists (L : Y → Finset A) (σ : ℝ) :=
  ∀ a : A, ∃ B : Finset A, a ∈ B ∧
    (∀ y : Y, ((B ∩ L y).card : ℝ) ≤ σ * B.card) ∧
    ∀ b ∈ B, ∃ f : Y → Y, Function.Injective f ∧
      (∀ y, a ∈ L y → b ∈ L (f y)) ∧
      (∀ y x, x ≠ a → x ≠ b → x ∈ L y → x ∈ L (f y))

def event (L : Y → Finset A) (W : Finset A) := univ.filter (fun y => W ⊆ L y)

lemma fresh (L : Y → Finset A) {σ : ℝ} (good : SymmetricLists L σ)
    (a : A) (W : Finset A) (new : a ∉ W) :
    ((event L (insert a W)).card : ℝ) ≤ σ * (event L W).card := by
  obtain ⟨B,ha,bound,swap⟩ := good a
  have pos : 0 < (B.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨a,ha⟩
  have comp (b : A) (hb : b ∈ B) :
      (event L (insert a W)).card ≤ ((event L W).filter fun y => b ∈ L y).card := by
    by_cases bw : b ∈ W
    · apply card_le_card
      intro y hy
      obtain ⟨_,h⟩ := insert_subset_iff.mp (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,h bw⟩
    obtain ⟨f,inj,hit,others⟩ := swap b hb
    apply card_le_card_of_injOn f _ inj.injOn
    intro y hy
    obtain ⟨m,h⟩ := insert_subset_iff.mp (mem_filter.mp hy).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hit y m⟩
    intro x hx
    exact others y x (fun e => new (e ▸ hx)) (fun e => bw (e ▸ hx)) (h hx)
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = ∑ _b ∈ B, ((event L (insert a W)).card : ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ b ∈ B, ∑ y ∈ event L W, if b ∈ L y then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro b hb
      rw [sum_boole]
      exact_mod_cast comp b hb
    _ ≤ ∑ _y ∈ event L W, σ * B.card := by
      rw [sum_comm]
      apply sum_le_sum
      intro y hy
      rw [sum_boole,filter_mem_eq_inter]
      exact bound y
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem objects (L : Y → Finset A) {σ : ℝ} (hs : 0 ≤ σ) (good : SymmetricLists L σ)
    (W : Finset A) : ((event L W).card : ℝ) ≤ σ^W.card * Fintype.card Y := by
  induction W using Finset.induction_on with
  | empty => simp [event]
  | @insert a W ha ih =>
    rw [card_insert_of_notMem ha,pow_succ',mul_assoc]
    exact (fresh L good a W ha).trans (mul_le_mul_of_nonneg_left ih hs)

variable {Z : Type*} [DecidableEq Z]

/-- Every object contains at most q sites. This covers q=1 too. -/
theorem sites {σ : ℝ} (hs : 0 ≤ σ) (top : σ ≤ 1) (q : ℕ)
    (L : Y → Finset A) (good : SymmetricLists L (σ^q)) (obj : Z → A)
    (cap : ∀ a, ∀ T : Finset Z, (T.filter fun z => obj z = a).card ≤ q)
    (D : Y → Finset Z) (link : ∀ y, ∀ z ∈ D y, obj z ∈ L y) (W : Finset Z) :
    ((univ.filter fun y => W ⊆ D y).card : ℝ) ≤ σ^W.card * Fintype.card Y := by
  have count : W.card ≤ q * (W.image obj).card := by
    calc
      _ = _ := card_eq_sum_card_image obj W
      _ ≤ ∑ _x ∈ W.image obj, q := sum_le_sum fun x _ => cap x W
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  have sub : (univ.filter fun y => W ⊆ D y) ⊆ event L (W.image obj) := by
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact link y z ((mem_filter.mp hy).2 hz)
  apply (Nat.cast_le.mpr (card_le_card sub)).trans
  apply (objects L (pow_nonneg hs q) good (W.image obj)).trans
  rw [← pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs top count) (Nat.cast_nonneg _)

end MaximumTransversals.Sampling
end

-- Shuffles
section
/-
Actual shuffles of the sites or atoms of one unit. A permutation
preserves list names, and a fixed set of marked positions pulls back
to the discarded objects. The same shuffle works for all records.
-/

open Finset
namespace MaximumTransversals.Shuffles
open Sampling

variable {A J Z Y : Type*}

/-- The permutation group of the partition into named lists. -/
def group (name : A → J) : Subgroup (Equiv.Perm A) where
  carrier := {π | ∀ a, name (π a) = name a}
  one_mem' _ := rfl
  mul_mem' {π τ} hp ht a := (hp (τ a)).trans (ht a)
  inv_mem' {π} hp a := by
    change name (π.symm a) = name a
    simpa using (hp (π.symm a)).symm

/-- One shuffle is exactly a tuple of unrestricted permutations, one
per list. Thus the uniform law agrees with independent list shuffles. -/
def byList (name : A → J) :
    group name ≃ ((j : J) → Equiv.Perm {x // name x = j}) where
  toFun π j := π.val.subtypePerm (p := fun x => name x = j)
    (fun x => by rw [π.property x])
  invFun f := ⟨(Equiv.sigmaFiberEquiv name).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv name)),
    fun a => (f (name a) ⟨a,rfl⟩).property⟩
  left_inv π := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    rfl
  right_inv f := by
    funext j
    apply Equiv.ext
    rintro ⟨a,rfl⟩
    rfl

variable [DecidableEq A] [Fintype A] [DecidableEq J] (name : A → J)

instance finiteGroup : Fintype (group name) :=
  Fintype.subtype (univ.filter fun π : Equiv.Perm A => ∀ a, name (π a) = name a)
    (fun π => by rw [mem_filter,and_iff_right (mem_univ _)]; rfl)

def fibre (j : J) : Finset A := univ.filter (fun a => name a = j)

def discard (M : Finset A) (π : group name) : Finset A :=
  univ.filter fun a => π.val a ∈ M

omit [Fintype A] [DecidableEq J] in
def exchange (a b : A) (same : name b = name a) : group name := by
  refine ⟨Equiv.swap a b,?_⟩
  intro x
  by_cases ha : x = a
  · rw [ha,Equiv.swap_apply_left,same]
  by_cases hb : x = b
  · rw [hb,Equiv.swap_apply_right,same]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Pulling a fixed discard set back through a uniform shuffle
gives precisely the symmetry needed by the sampling bound. -/
theorem symmetric (M : Finset A) (σ : ℝ)
    (small : ∀ j, ((fibre name j ∩ M).card : ℝ) ≤ σ * (fibre name j).card) :
    SymmetricLists (discard name M) σ := by
  intro a
  let B := fibre name (name a)
  refine ⟨B,mem_filter.mpr ⟨mem_univ _,rfl⟩,?_,?_⟩
  · intro π
    have bound : (B ∩ discard name M π).card ≤ (B ∩ M).card := by
      apply card_le_card_of_injOn π.val _ π.val.injective.injOn
      intro x hx
      obtain ⟨inList,marked⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        (π.property x).trans (mem_filter.mp inList).2⟩,(mem_filter.mp marked).2⟩
    exact (Nat.cast_le.mpr bound).trans (small (name a))
  · intro b hb
    let τ := exchange name a b (mem_filter.mp hb).2
    refine ⟨fun π => π * τ,fun _ _ h => mul_right_cancel h,?_,?_⟩
    · intro π ha
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change π.val (Equiv.swap a b b) ∈ M
      rw [Equiv.swap_apply_right]
      exact (mem_filter.mp ha).2
    · intro π x xa xb hx
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change π.val (Equiv.swap a b x) ∈ M
      rw [Equiv.swap_apply_of_ne_of_ne xa xb]
      exact (mem_filter.mp hx).2

variable [DecidableEq Z]

omit [Fintype A] in
/-- Embed local losses in the ambient set. Objects outside the unit
are singleton lists with no losses. This also covers an empty unit. -/
theorem embed (e : A ↪ Z) (L : Y → Finset A) {σ : ℝ} (hs : 0 ≤ σ)
    (good : SymmetricLists L σ) :
    SymmetricLists (fun y => (L y).map e) σ := by
  intro z
  by_cases own : ∃ a, e a = z
  · obtain ⟨a,rfl⟩ := own
    obtain ⟨B,ha,bound,swap⟩ := good a
    refine ⟨B.map e,(mem_map' e).mpr ha,?_,?_⟩
    · intro y
      rw [← map_inter,card_map,card_map]
      exact bound y
    · intro w hw
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hw
      obtain ⟨f,inj,hit,others⟩ := swap b hb
      refine ⟨f,inj,fun y hy => (mem_map' e).mpr (hit y ((mem_map' e).mp hy)),?_⟩
      intro y x xa xb hx
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      exact (mem_map' e).mpr (others y u (fun h => xa (congrArg e h))
        (fun h => xb (congrArg e h)) hu)
  · have clear (y : Y) : z ∉ (L y).map e := by
      intro hz
      obtain ⟨a,_,eq⟩ := mem_map.mp hz
      exact own ⟨a,eq⟩
    refine ⟨{z},mem_singleton_self _,?_,?_⟩
    · intro y
      have empty : {z} ∩ (L y).map e = ∅ := by
        ext x
        simp only [mem_inter,mem_singleton,notMem_empty,iff_false]
        rintro ⟨rfl,hx⟩
        exact clear y hx
      rw [empty,card_empty,card_singleton,Nat.cast_zero,Nat.cast_one,mul_one]
      exact hs
    · intro _ _
      exact ⟨id,Function.injective_id,fun y hy => (clear y hy).elim,fun _ _ _ _ h => h⟩

/-- Use σ for site lists and σ^q for lists of whole atoms. -/
theorem ambient (e : A ↪ Z) (M : Finset A) {σ : ℝ} (hs : 0 ≤ σ)
    (small : ∀ j, ((fibre name j ∩ M).card : ℝ) ≤ σ * (fibre name j).card) :
    SymmetricLists (fun π => (discard name M π).map e) σ :=
  embed e _ hs (symmetric name M σ small)

/-- The resulting finite count for an arbitrary set of ambient objects. -/
theorem containment (e : A ↪ Z) (M : Finset A) {σ : ℝ} (hs : 0 ≤ σ)
    (small : ∀ j, ((fibre name j ∩ M).card : ℝ) ≤ σ * (fibre name j).card)
    (W : Finset Z) :
    ((event (fun π => (discard name M π).map e) W).card : ℝ) ≤
      σ^W.card * Fintype.card (group name) :=
  objects _ hs (ambient name e M hs small) W

/-- For whole-atom shuffles, losing an atom deletes all its sites.
At most q sites map to any one ambient atom. -/
theorem site_count {S : Type*} [Fintype S] [DecidableEq S]
    (e : A ↪ Z) (M : Finset A) {σ : ℝ} (hs : 0 ≤ σ) (top : σ ≤ 1)
    (q : ℕ) (small : ∀ j, ((fibre name j ∩ M).card : ℝ) ≤ σ^q * (fibre name j).card)
    (obj : S → Z) (cap : ∀ a, ∀ T : Finset S, (T.filter fun z => obj z = a).card ≤ q)
    (W : Finset S) :
    ((event (fun π => univ.filter fun z => obj z ∈ (discard name M π).map e) W).card : ℝ) ≤
      σ^W.card * Fintype.card (group name) :=
  Sampling.sites hs top q _ (ambient name e M (pow_nonneg hs q) small) obj cap
    (fun π => univ.filter fun z => obj z ∈ (discard name M π).map e)
    (fun _ _ hz => (mem_filter.mp hz).2) W

end MaximumTransversals.Shuffles
end

-- SampleGeo
section
namespace Slots

/-- K indexes the exterior lists of one colour. -/
structure Geo (S C K Y : Type) where
  lift : S → Y → C → K
  allowed : S → C → Prop
  inj : ∀ s y, Function.Injective (lift s y)
  clash : ∀ s t c d y, s ≠ t → lift t y c = lift s y d → ¬ allowed s c
  same : ∀ s t u c d e i j, s ≠ t → s ≠ u →
    lift t i c = lift s i d → lift u j c = lift s j e → i = j

structure Packing {S C K Y : Type} (G : Geo S C K Y) (L : Type) (M : ℕ) where
  loc : K → L
  cap : ∀ l, ∃ E : Finset K, E.card ≤ M ∧ ∀ k, loc k = l → k ∈ E
  used : S → Y → L → Prop
  image : ∀ s y k, used s y (loc k) ↔ ∃ c, G.lift s y c = k

end Slots
end
