module

public import Transversals.Permutations
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Push
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Logic.Equiv.Finset
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Transversals.Graphs
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Finset.Powerset

@[expose] public section

-- ProbBase
section
/-!
## Uniform finite laws

All randomness below is a uniformly chosen member of a nonempty finite set.
There is no general measure or independence hypothesis.
-/

open Finset
open scoped Classical
noncomputable section
namespace MaximumTransversals.Prob

variable {Ω Γ I : Type} [Fintype Ω] [Fintype Γ]

def flag (P : Prop) : ℝ := if P then 1 else 0

def chance (F : Ω → Prop) : ℝ := (∑ x, flag (F x)) / Fintype.card Ω

lemma chance_card (F : Ω → Prop) [DecidablePred F] :
    chance F = ((univ.filter F).card : ℝ) / Fintype.card Ω := by
  unfold chance
  rw [← sum_boole F]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases hx : F x <;> simp [flag, hx]

lemma nonneg (F : Ω → Prop) : 0 ≤ chance F := by
  rw [chance_card]
  positivity

lemma top (F : Ω → Prop) : chance F ≤ 1 := by
  rw [chance_card]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_nonneg _)

@[simp] lemma never : chance (fun _ : Ω => False) = 0 := by simp [chance, flag]

lemma certain [Nonempty Ω] : chance (fun _ : Ω => True) = 1 := by
  have hp : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [chance, flag, hp]

lemma mono {F G : Ω → Prop} (h : ∀ x, F x → G x) : chance F ≤ chance G := by
  rw [chance_card, chance_card]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (show univ.filter F ⊆ univ.filter G from fun x hx =>
      mem_filter.mpr ⟨mem_univ _, h x (mem_filter.mp hx).2⟩))) (Nat.cast_nonneg _)

lemma congr {F G : Ω → Prop} (h : ∀ x, F x ↔ G x) : chance F = chance G :=
  congrArg chance (funext fun x => propext (h x))

lemma either (F G : Ω → Prop) :
    chance (fun x => F x ∨ G x) ≤ chance F + chance G := by
  unfold chance
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x _
  by_cases f : F x <;> by_cases g : G x <;> simp [flag, f, g]

/-- Count a witness or several witnesses for each outcome. -/
lemma charge (U : Finset I) (F : Ω → Prop) (G : I → Ω → Prop) (b : ℝ)
    (h : ∀ x, F x → b ≤ ((U.filter (fun i => G i x)).card : ℝ)) :
    b * chance F ≤ ∑ i ∈ U, chance (G i) := by
  unfold chance
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← mul_assoc, sum_comm (s := U), mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  have bound : (∑ i ∈ U, flag (G i x)) = ((U.filter (fun i => G i x)).card : ℝ) :=
    sum_boole (fun i => G i x) U
  rw [bound]
  by_cases hf : F x
  · simpa [flag, hf] using h x hf
  · simp [flag, hf]

lemma join_le (U : Finset I) (G : I → Ω → Prop) :
    chance (fun x => ∃ i ∈ U, G i x) ≤ ∑ i ∈ U, chance (G i) := by
  rw [← one_mul (chance _)]
  apply charge
  rintro x ⟨i, hi, h⟩
  exact Nat.one_le_cast.mpr (card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, h⟩⟩)

lemma join_bound (U : Finset I) (G : I → Ω → Prop) {p : ℝ}
    (h : ∀ i ∈ U, chance (G i) ≤ p) :
    chance (fun x => ∃ i ∈ U, G i x) ≤ U.card * p := by
  exact (join_le U G).trans ((sum_le_sum h).trans_eq (by rw [sum_const, nsmul_eq_mul]))

lemma perm (e : Ω ≃ Γ) (F : Γ → Prop) :
    chance (fun x => F (e x)) = chance F := by
  unfold chance
  rw [Fintype.card_congr e, Equiv.sum_comp e (fun x => flag (F x))]

lemma product (F : Ω → Prop) (G : Γ → Prop) :
    chance (fun x : Ω × Γ => F x.1 ∧ G x.2) = chance F * chance G := by
  have prod (x : Ω) (y : Γ) : flag (F x ∧ G y) = flag (F x) * flag (G y) := by
    by_cases f : F x <;> by_cases g : G y <;> simp [flag, f, g]
  unfold chance
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm]
  simp only [prod, ← mul_sum, ← sum_mul]

lemma slices (F : Ω → Γ → Prop) :
    chance (fun x : Ω × Γ => F x.1 x.2) = (∑ x, chance (F x)) / Fintype.card Ω := by
  unfold chance
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, ← sum_mul, mul_inv_rev, mul_assoc]

lemma fix [Nonempty Ω] (F : Ω → Γ → Prop) {p : ℝ}
    (h : chance (fun x : Ω × Γ => F x.1 x.2) ≤ p) :
    ∃ x, chance (F x) ≤ p := by
  rw [slices] at h
  have hp : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : (∑ x, chance (F x)) ≤ ∑ _x : Ω, p := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    exact (div_le_iff₀ hp).mp h
  obtain ⟨x, _, h'⟩ := exists_le_of_sum_le univ_nonempty hs
  exact ⟨x, h'⟩

lemma all_coordinates [Fintype I] [DecidableEq I] (F : I → Ω → Prop) :
    chance (fun g : I → Ω => ∀ i, F i (g i)) = ∏ i, chance (F i) := by
  classical
  let B (i : I) := univ.filter (F i)
  have he : (univ.filter (fun g : I → Ω => ∀ i, F i (g i))) = Fintype.piFinset B := by
    ext g
    simp [Fintype.mem_piFinset, B]
  rw [chance_card, he, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod,
    ← prod_div_distrib]
  exact prod_congr rfl fun i _ => (chance_card (F i)).symm

lemma independent [Fintype I] [DecidableEq I] [Nonempty Ω] (i : I)
    (F : Ω → Prop) (G : (I → Ω) → Prop)
    (off : ∀ x y, (∀ j, j ≠ i → x j = y j) → (G x ↔ G y)) :
    chance (fun x : I → Ω => F (x i) ∧ G x) = chance F * chance G := by
  let e := Equiv.piSplitAt i (fun _ => Ω)
  let H := fun x => G (e.symm (Classical.arbitrary Ω, x))
  have agree (x : I → Ω) : G x ↔ H (e x).2 := by
    apply off
    intro j hj
    have := congrFun (congrArg Prod.snd
      (e.apply_symm_apply (Classical.arbitrary Ω, (e x).2))) ⟨j, hj⟩
    exact this.symm
  have hc : chance G = chance H := by
    calc
      _ = chance (fun x => True ∧ H (e x).2) := congr fun x => by simp [agree x]
      _ = chance (fun x : Ω × _ => True ∧ H x.2) := perm e (fun x => True ∧ H x.2)
      _ = _ := by rw [product (fun _ : Ω => True) H, certain, one_mul]
  rw [hc, ← product, ← perm e]
  exact congr fun x => and_congr_right fun _ => agree x

end MaximumTransversals.Prob
end
end

-- ProbLaw
section
/-!
## A fixed number of erasures in each list

For a list of length n at rate p use exactly floor(p*n) losses.
The law is a pullback of a fixed template by the uniform shuffle preserving
list names. The same shuffle simultaneously tests all records of a unit.
-/

open Finset
open scoped Classical
noncomputable section
namespace MaximumTransversals.Prob

open Shuffles
variable {A J : Type} [Fintype A] [DecidableEq A] [DecidableEq J]

/-- Number of losses in a list. -/
def load (name : A → J) (D : Finset A) (j : J) : ℕ := (fibre name j ∩ D).card

/-- A fixed pattern fits within the allowed fraction on each list. -/
def Fits (name : A → J) (q : J → ℝ) (D : Finset A) : Prop :=
  ∀ j, (load name D j : ℝ) ≤ q j * (fibre name j).card

lemma template_exists (name : A → J) (q : J → ℝ) :
    ∃ D : Finset A, ∀ j, load name D j =
      min (fibre name j).card ⌊q j * (fibre name j).card⌋₊ := by
  let size := fun j => min (fibre name j).card ⌊q j * (fibre name j).card⌋₊
  have pick (j : J) : ∃ U ⊆ fibre name j, U.card = size j :=
    exists_subset_card_eq (min_le_left _ _)
  choose U sub card using pick
  let D := univ.filter fun a => a ∈ U (name a)
  refine ⟨D, ?_⟩
  intro j
  have he : fibre name j ∩ D = U j := by
    ext a
    constructor
    · intro ha
      obtain ⟨hf, hd⟩ := mem_inter.mp ha
      have h := (mem_filter.mp hd).2
      rw [(mem_filter.mp hf).2] at h
      exact h
    · intro ha
      have hf := sub j ha
      exact mem_inter.mpr ⟨hf, mem_filter.mpr ⟨mem_univ _, by rw [(mem_filter.mp hf).2]; exact ha⟩⟩
  unfold load
  rw [he]
  exact card j

/-- One deterministic pattern, fixed before shuffling. -/
def template (name : A → J) (q : J → ℝ) : Finset A :=
  Classical.choose (template_exists name q)

lemma load_template (name : A → J) (q : J → ℝ) (j : J) :
    load name (template name q) j = min (fibre name j).card ⌊q j * (fibre name j).card⌋₊ :=
  Classical.choose_spec (template_exists name q) j

lemma template_fits (name : A → J) (q : J → ℝ) (hq : ∀ j, 0 ≤ q j) :
    Fits name q (template name q) := by
  intro j
  rw [load_template]
  apply (Nat.cast_le.mpr (min_le_right _ _)).trans
  exact Nat.floor_le (mul_nonneg (hq j) (Nat.cast_nonneg _))

/-- The actual losses under a given shuffle. -/
def sample (name : A → J) (q : J → ℝ) (π : group name) :=
  discard name (template name q) π

omit [DecidableEq J] in
@[simp] theorem mem_discard {name : A → J} {M : Finset A} {π : group name} {a : A} :
    a ∈ discard name M π ↔ π.val a ∈ M :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma load_discard (name : A → J) (M : Finset A) (π : group name) (j : J) :
    load name (discard name M π) j = load name M j := by
  unfold load
  apply le_antisymm
  · apply card_le_card_of_injOn π.val _ π.val.injective.injOn
    intro x hx
    obtain ⟨hs, hd⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (π.property x).trans (mem_filter.mp hs).2⟩,
      mem_discard.mp hd⟩
  · apply card_le_card_of_injOn π.val.symm _ π.val.symm.injective.injOn
    intro x hx
    obtain ⟨hs, hd⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_discard.mpr ?_⟩
    · have h := (π.property (π.val.symm x)).symm
      rw [π.val.apply_symm_apply] at h
      exact h.trans (mem_filter.mp hs).2
    · simpa using hd

def slice (name : A → J) (M : Finset A) (j : J) : Finset {x // name x = j} :=
  univ.filter fun x => x.val ∈ M

private lemma card_slice (name : A → J) (M : Finset A) (j : J) :
    (slice name M j).card = load name M j := by
  let f : {x // name x = j} ↪ A := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (slice name M j).map f = fibre name j ∩ M := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, a.property⟩, (mem_filter.mp ha).2⟩
    · intro hx
      obtain ⟨hf, hm⟩ := mem_inter.mp hx
      exact mem_map.mpr ⟨⟨x, (mem_filter.mp hf).2⟩, mem_filter.mpr ⟨mem_univ _, hm⟩, rfl⟩
  unfold load
  rw [← he, card_map]

/-- A smaller pattern is contained in the template after one fixed
permutation preserving every list. -/
theorem Fits.embed {name : A → J} {M : Finset A} {q : J → ℝ} (h : Fits name q M) :
    ∃ π : group name, discard name M π ⊆ template name q := by
  let D := template name q
  have pick (j : J) : ∃ t : Equiv.Perm {x // name x = j},
      ∀ a ∈ slice name M j, t a ∈ slice name D j := by
    have le : (slice name M j).card ≤ (slice name D j).card := by
      rw [card_slice, card_slice, load_template]
      exact le_min (card_le_card inter_subset_left) (Nat.le_floor (h j))
    obtain ⟨Y, sub, sz⟩ := exists_subset_card_eq le
    let e : (slice name M j) ≃ Y := Fintype.equivOfCardEq (by simpa using sz.symm)
    exact ⟨e.extendSubtype, fun a ha => sub (e.extendSubtype_mem a ha)⟩
  choose t ht using pick
  let σ := (byList name).symm t
  have map (a : A) (ha : a ∈ M) : σ.val a ∈ D := by
    let b : {x // name x = name a} := ⟨a, rfl⟩
    have hs := ht (name a) b (mem_filter.mpr ⟨mem_univ _, ha⟩)
    exact (mem_filter.mp hs).2
  refine ⟨σ⁻¹, ?_⟩
  intro a ha
  have hm : σ.val.symm a ∈ M := mem_discard.mp ha
  simpa using map _ hm

/-- The entire comparison with fresh losses. Uniform shuffling alone
suffices, without conditioning or a lower tail bound. -/
theorem Fits.compare {name : A → J} {M : Finset A} {q : J → ℝ} (h : Fits name q M)
    (F : Finset A → Prop) (inc : ∀ U V, U ⊆ V → F U → F V) :
    chance (fun π : group name => F (discard name M π)) ≤
      chance (fun π : group name => F (sample name q π)) := by
  obtain ⟨σ, hs⟩ := h.embed
  rw [← perm (Equiv.mulLeft σ)]
  apply mono
  intro π
  apply inc
  intro a ha
  have hx : σ.val (π.val a) ∈ M := (mem_discard (π := σ * π) (a := a)).mp ha
  exact mem_discard.mpr (hs (mem_discard.mpr hx))

end MaximumTransversals.Prob
end
end

-- ProbRare
section
/-!
## Conditional bounds for sampling without replacement

An event with support B is rare if its upper bound remains valid under
any increasing conditioning on coordinates outside B. The swap argument
for a single erasure and all subsequent counting use only finite sums.
-/

open Finset
open scoped Classical
noncomputable section
namespace MaximumTransversals.Prob

open Shuffles

section Events
variable {Ω A I : Type} [Fintype Ω] {Z : Ω → Finset A}
  {U V : Finset A} {F G : Ω → Prop} {p q : ℝ}

/-- The event increases with losses inside B and ignores losses elsewhere. -/
def Inside (Z : Ω → Finset A) (B : Finset A) (F : Ω → Prop) : Prop :=
  ∀ x y, (∀ a ∈ B, a ∈ Z x → a ∈ Z y) → F x → F y

/-- The event increases with losses outside B and ignores losses in B. -/
def Outside (Z : Ω → Finset A) (B : Finset A) (F : Ω → Prop) : Prop :=
  ∀ x y, (∀ a ∉ B, a ∈ Z x → a ∈ Z y) → F x → F y

/-- Upper bound stable under external increasing conditioning. -/
structure Rare (Z : Ω → Finset A) (B : Finset A) (F : Ω → Prop) (p : ℝ) : Prop where
  inside : Inside Z B F
  bound : ∀ G, Outside Z B G → chance (fun x => F x ∧ G x) ≤ p * chance G

omit [Fintype Ω] in
lemma Inside.extend (h : Inside Z U F) (sub : U ⊆ V) : Inside Z V F :=
  fun x y hxy => h x y (fun a ha => hxy a (sub ha))

omit [Fintype Ω] in
lemma Outside.restrict (h : Outside Z V F) (sub : U ⊆ V) : Outside Z U F :=
  fun x y hxy => h x y (fun a ha => hxy a (fun h => ha (sub h)))

omit [Fintype Ω] in
lemma Outside.and (h : Outside Z U F) (h' : Outside Z U G) :
    Outside Z U (fun x => F x ∧ G x) :=
  fun x y hxy hfg => ⟨h x y hxy hfg.1, h' x y hxy hfg.2⟩

omit [Fintype Ω] in
lemma Inside.away (h : Inside Z U F) (d : Disjoint U V) : Outside Z V F :=
  fun x y hxy => h x y (fun a ha => hxy a (disjoint_left.mp d ha))

lemma Rare.upper [Nonempty Ω] (h : Rare Z U F p) : chance F ≤ p := by
  simpa only [and_true, certain, mul_one] using
    h.bound (fun _ => True) (fun _ _ _ _ => trivial)

lemma Rare.extend (h : Rare Z U F p) (sub : U ⊆ V) : Rare Z V F p :=
  ⟨h.inside.extend sub, fun _ hg => h.bound _ (hg.restrict sub)⟩

lemma Rare.relax (h : Rare Z U F p) (le : p ≤ q) : Rare Z U F q :=
  ⟨h.inside, fun G hg => (h.bound G hg).trans (mul_le_mul_of_nonneg_right le (nonneg G))⟩

lemma Rare.equiv (h : Rare Z U F p) (he : ∀ x, F x ↔ G x) : Rare Z U G p :=
  (show F = G from funext fun x => propext (he x)) ▸ h

lemma Rare.join (B : Finset I) (E : I → Ω → Prop)
    (h : ∀ i ∈ B, Rare Z U (E i) p) :
    Rare Z U (fun x => ∃ i ∈ B, E i x) (B.card * p) := by
  constructor
  · rintro x y hxy ⟨i, hi, he⟩
    exact ⟨i, hi, (h i hi).inside x y hxy he⟩
  · intro G hg
    rw [mul_assoc]
    have sub : ∀ x, (∃ i ∈ B, E i x) ∧ G x → ∃ i ∈ B, E i x ∧ G x := by
      rintro x ⟨⟨i, hi, he⟩, hx⟩
      exact ⟨i, hi, he, hx⟩
    exact (mono sub).trans
      (join_bound B (fun i x => E i x ∧ G x) (fun i hi => (h i hi).bound G hg))

/-- The other direction of double counting for the swap estimate. -/
lemma pack (U : Finset I) (F : Ω → Prop) (G : I → Ω → Prop) (b : ℝ)
    (h : ∀ x, ((U.filter (fun i => G i x)).card : ℝ) ≤ b * flag (F x)) :
    ∑ i ∈ U, chance (G i) ≤ b * chance F := by
  unfold chance
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← mul_assoc, sum_comm (s := U), mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  have bound : (∑ i ∈ U, flag (G i x)) = ((U.filter (fun i => G i x)).card : ℝ) :=
    sum_boole (fun i => G i x) U
  rw [bound]
  exact h x

end Events

section Swaps
variable {A J : Type} [Fintype A] [DecidableEq A] [DecidableEq J]
  {name : A → J} {q : J → ℝ}

/-- One loss is rare even after conditioning on an arbitrary increasing
event which ignores it. The exchange may add the loss b outside {a}. -/
theorem atom (name : A → J) (q : J → ℝ) (hq : ∀ j, 0 ≤ q j) (a : A) :
    Rare (sample name q) {a} (fun π => a ∈ sample name q π) (q (name a)) := by
  refine ⟨fun _ _ h => h a (mem_singleton_self _), ?_⟩
  intro G hg
  let B := fibre name (name a)
  let Z := sample name q
  let H := fun b π => b ∈ Z π ∧ G π
  have hp : 0 < (B.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show B.Nonempty from ⟨a, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)
  have sw (b : A) (hb : b ∈ B) : chance (H a) ≤ chance (H b) := by
    let τ := exchange name a b (mem_filter.mp hb).2
    rw [← perm (Equiv.mulRight τ) (H b)]
    apply mono
    rintro π ⟨ha, he⟩
    have move : b ∈ Z (π * τ) := by
      apply mem_discard.mpr
      change π.val (Equiv.swap a b b) ∈ _
      rw [Equiv.swap_apply_right]
      exact mem_discard.mp ha
    refine ⟨move, hg π (π*τ) ?_ he⟩
    intro x hxa hx
    by_cases hxb : x = b
    · exact hxb.symm ▸ move
    · apply mem_discard.mpr
      change π.val (Equiv.swap a b x) ∈ _
      rw [Equiv.swap_apply_of_ne_of_ne (fun h => hxa (mem_singleton.mpr h)) hxb]
      exact mem_discard.mp hx
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ∑ _b ∈ B, chance (H a) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ B, chance (H b) := sum_le_sum sw
    _ ≤ (q (name a) * B.card) * chance G := by
      apply pack
      intro π
      by_cases hgπ : G π
      · have he : @Finset.filter A (fun b => H b π) (fun _ => Classical.propDecidable _) B = B ∩ Z π := by
          ext x; simp [H, hgπ]
        rw [he, show flag (G π) = 1 by simp [flag, hgπ], mul_one]
        change (load name (discard name (template name q) π) (name a) : ℝ) ≤ _
        rw [load_discard]
        exact template_fits name q hq (name a)
      · simp [H, hgπ, flag]
    _ = _ := by ring

/-- Lower bound needed only once, for the final conversion to hitting.
If the template can pay for α of every list plus |W| other losses,
all prescribed erasures W occur together with probability ≥ α^|W|. -/
theorem contains (name : A → J) (q : J → ℝ) (hq : ∀ j, q j ≤ 1) (W : Finset A)
    {α : ℝ} (ha : 0 ≤ α)
    (room : ∀ j, α * (fibre name j).card + W.card ≤ q j * (fibre name j).card) :
    α^W.card ≤ chance (fun π => W ⊆ sample name q π) := by
  induction W using Finset.induction_on with
  | empty => simp only [card_empty, pow_zero, empty_subset, certain, le_refl]
  | @insert a W hn ih =>
    let B := fibre name (name a)
    let Z := sample name q
    let E := fun π => W ⊆ Z π
    let F := fun π => insert a W ⊆ Z π
    let H := fun b π => E π ∧ b ∉ W ∧ b ∈ Z π
    have hp : 0 < (B.card : ℝ) := by
      exact_mod_cast card_pos.mpr (show B.Nonempty from ⟨a, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)
    have sw (b : A) (hb : b ∈ B) : chance (H b) ≤ chance F := by
      let τ := exchange name a b (mem_filter.mp hb).2
      rw [← perm (Equiv.mulRight τ) F]
      apply mono
      rintro π ⟨hW, hbW, hbZ⟩
      refine insert_subset_iff.mpr ⟨?_, ?_⟩
      · apply mem_discard.mpr
        change π.val (Equiv.swap a b a) ∈ _
        rw [Equiv.swap_apply_left]
        exact mem_discard.mp hbZ
      · intro x hx
        apply mem_discard.mpr
        change π.val (Equiv.swap a b x) ∈ _
        rw [Equiv.swap_apply_of_ne_of_ne (fun h : x = a => hn (h ▸ hx)) (fun h : x = b => hbW (h ▸ hx))]
        exact mem_discard.mp (hW hx)
    have step : α * chance E ≤ chance F := by
      apply le_of_mul_le_mul_left _ hp
      rw [← mul_assoc, mul_comm (B.card : ℝ) α]
      refine (charge B E H _ ?_).trans ((sum_le_sum sw).trans_eq ?_)
      · intro π he
        have eq : @Finset.filter A (fun b => H b π) (fun _ => Classical.propDecidable _) B = (B ∩ Z π) \ W := by
          ext x; simp [H, he, and_assoc, and_left_comm, and_comm]
        rw [eq]
        have hcap : α * (B.card : ℝ) + W.card ≤ ((B ∩ Z π).card : ℝ) := by
          change _ ≤ (load name (discard name (template name q) π) (name a) : ℝ)
          rw [load_discard, load_template, Nat.cast_min]
          have hr : α * (B.card : ℝ) + (W.card + 1) ≤ q (name a) * B.card := by
            simpa only [B, card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one] using room (name a)
          exact le_min (by linarith [mul_le_mul_of_nonneg_right (hq (name a)) hp.le])
            (by linarith [Nat.lt_floor_add_one (q (name a) * B.card)])
        have hsum : ((B ∩ Z π).card : ℝ) ≤ (((B ∩ Z π) \ W).card : ℝ) + W.card := by
          have hr := card_sdiff_add_card_inter (B ∩ Z π) W
          have hu := card_le_card (show (B ∩ Z π) ∩ W ⊆ W from inter_subset_right)
          exact_mod_cast (show (B ∩ Z π).card ≤ ((B ∩ Z π) \ W).card + W.card by omega)
        linarith
      · rw [sum_const, nsmul_eq_mul]
    rw [card_insert_of_notMem hn, pow_succ']
    apply (mul_le_mul_of_nonneg_left (ih ?_) ha).trans step
    intro j
    have h := room j
    rw [card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one] at h
    linarith

end Swaps

end MaximumTransversals.Prob
end
end

-- ProbCount
section
/-!
## Exponential upper tails from elementary counting

Charge the first bad object at cost at most n*p/m when at least m
objects among n must be bad. Repeat with that object excluded. An excess
of 2/J times the list length allows J steps per bit of exponent.
-/

open Finset
open scoped Classical
noncomputable section
namespace MaximumTransversals.Prob

/-- The probability target for an integer exponent. -/
abbrev risk (e : ℕ) : ℝ := ((1:ℝ)/2)^e

lemma risk_mono {a b : ℕ} (h : a ≤ b) : risk b ≤ risk a :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma risk_pos (a : ℕ) : 0 < risk a := by unfold risk; positivity

lemma risk_cost {n a e d : ℕ} (hn : n ≤ 2^d) (he : d+e ≤ a) :
    (n : ℝ) * risk a ≤ risk e := by
  calc
    _ ≤ (2:ℝ)^d * risk (d+e) :=
      mul_le_mul (by exact_mod_cast hn) (risk_mono he) (risk_pos _).le (by positivity)
    _ = _ := by unfold risk; rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num

lemma risk_add {a b e : ℕ} (ha : e+1 ≤ a) (hb : e+1 ≤ b) :
    risk a + risk b ≤ risk e := by
  apply (add_le_add (risk_mono ha) (risk_mono hb)).trans
  unfold risk
  rw [pow_succ]
  linarith

section Counting

variable {A I Ω : Type} [Fintype Ω] {Z : Ω → Finset A} {U : Finset A}
  {F : I → Ω → Prop} {B : I → Finset A} {S : Finset I}
  {p m r : ℝ}

/-- At least m of the indicated events occur. The real threshold
allows the same induction for integer fault limits and relative errors. -/
def Many (S : Finset I) (F : I → Ω → Prop) (m : ℝ) (x : Ω) : Prop :=
  m ≤ ((S.filter (fun i => F i x)).card : ℝ)

omit [Fintype Ω] in
lemma many_mono {x y : Ω} (h : ∀ i ∈ S, F i x → F i y) :
    Many S F m x → Many S F m y := by
  intro hx
  refine hx.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro i hi
  obtain ⟨hs, he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hs, h i hs he⟩

omit [Fintype Ω] in
lemma many_remove [DecidableEq I] {x : Ω} (i : I) (h : Many S F m x) :
    Many (S.erase i) F (m-1) x := by
  unfold Many at *
  have hr : (S.filter (fun j => F j x)).card ≤
      ((S.erase i).filter (fun j => F j x)).card + 1 := by
    rw [filter_erase]
    by_cases hi : i ∈ S.filter (fun j => F j x)
    · rw [card_erase_of_mem hi]
      omega
    · rw [erase_eq_of_notMem hi]
      omega
  have hr' : ((S.filter (fun j => F j x)).card : ℝ) ≤
      (((S.erase i).filter (fun j => F j x)).card : ℝ) + 1 := by exact_mod_cast hr
  linarith

/-- At each step of counting, at least m−k+1 choices are available
for the next witness. The increasing external event survives unchanged. -/
theorem rare_many (k : ℕ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (each : ∀ i ∈ S, Rare Z (B i) (F i) p)
    (sub : ∀ i ∈ S, B i ⊆ U)
    (sep : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → Disjoint (B j) (B i))
    (fits : (k : ℝ) ≤ m) (cost : S.card * p ≤ (m + 1 - k) * r) :
    Rare Z U (Many S F m) (r^k) := by
  classical
  induction k generalizing m S with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro x y hxy
      exact many_mono fun i hi => ((each i hi).inside.extend (sub i hi)) x y hxy
    · intro G _
      rw [pow_zero, one_mul]
      exact mono fun _ h => h.2
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · intro x y hxy
      exact many_mono fun i hi => ((each i hi).inside.extend (sub i hi)) x y hxy
    intro G hg
    let H := fun i x => F i x ∧ (Many (S.erase i) F (m-1) x ∧ G x)
    have h1 (i : I) (hi : i ∈ S) :
        chance (H i) ≤ p * (r^k * chance G) := by
      have off : Outside Z (B i) (Many (S.erase i) F (m-1)) := by
        intro x y hxy
        apply many_mono
        intro j hj
        obtain ⟨hne, hj'⟩ := mem_erase.mp hj
        exact ((each j hj').inside.away (sep i hi j hj' hne)) x y hxy
      have remove : ∀ j ∈ S.erase i, j ∈ S := fun _ h => (mem_erase.mp h).2
      have low : (k : ℝ) ≤ m-1 := by push_cast at fits; linarith
      have smaller : ((S.erase i).card : ℝ) * p ≤ (m-1 + 1 - k) * r := by
        have hn : ((S.erase i).card : ℝ) ≤ S.card :=
          Nat.cast_le.mpr (card_le_card (erase_subset i S))
        have hu := mul_le_mul_of_nonneg_right hn hp
        push_cast at cost
        linarith
      have follow := ih (S := S.erase i) (m := m-1)
        (fun j hj => each j (remove j hj)) (fun j hj => sub j (remove j hj))
        (fun j hj a ha => sep j (remove j hj) a (remove a ha)) low smaller
      exact ((each i hi).bound _ (off.and (hg.restrict (sub i hi)))).trans
        (mul_le_mul_of_nonneg_left (follow.bound G hg) hp)
    have hm : 0 < m := by push_cast at fits; linarith
    apply le_of_mul_le_mul_left _ hm
    calc
      _ ≤ ∑ i ∈ S, chance (H i) := by
        apply charge
        rintro x ⟨hx, hG⟩
        refine hx.trans (Nat.cast_le.mpr (card_le_card ?_))
        intro i hi
        obtain ⟨hs, he⟩ := mem_filter.mp hi
        simp only [mem_filter]
        exact ⟨hs, he, many_remove i hx, hG⟩
      _ ≤ ∑ _i ∈ S, p * (r^k * chance G) := sum_le_sum h1
      _ = S.card * p * (r^k * chance G) := by rw [sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ m * r * (r^k * chance G) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg hr _) (nonneg G))
        exact cost.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hr)
      _ = _ := by rw [pow_succ]; ring

/-- The fault test only needs the union bound at each step. -/
theorem rare_fault (k : ℕ) (hp : 0 ≤ p)
    (each : ∀ i ∈ S, Rare Z (B i) (F i) p)
    (sub : ∀ i ∈ S, B i ⊆ U)
    (sep : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → Disjoint (B j) (B i)) :
    Rare Z U (Many S F k) ((S.card * p)^k) :=
  rare_many k hp (mul_nonneg (Nat.cast_nonneg _) hp) each sub sep le_rfl (by ring_nf; exact le_rfl)

/-- With an additive margin 2/J, every J² objects buy one bit of exponent. -/
theorem rare_tail {J score : ℕ} (hj : 0 < J) (hp : 0 ≤ p) (ht : p ≤ 1)
    (each : ∀ i ∈ S, Rare Z (B i) (F i) p)
    (sub : ∀ i ∈ S, B i ⊆ U)
    (sep : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → Disjoint (B j) (B i))
    (length : J^2 * score ≤ S.card) :
    Rare Z U (Many S F ((p + 2/J) * S.card)) (risk score) := by
  let r := (1 + (1:ℝ)/J)⁻¹
  have hpJ : 0 < (J : ℝ) := by exact_mod_cast hj
  have hr : 0 ≤ r := by unfold r; positivity
  have hh : (J : ℝ) * score ≤ (S.card : ℝ) / J := by
    rw [le_div_iff₀ hpJ]
    rw [show (J : ℝ) * score * J = (J : ℝ)^2 * score by ring]
    exact_mod_cast length
  have hrisk : r^(J*score) ≤ risk score := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (pow_nonneg hr _) _ _
    unfold r
    rw [inv_pow]
    have h := one_add_mul_le_pow (R := ℝ) (a := 1/(J:ℝ))
      (by linarith [show 0 ≤ 1/(J:ℝ) by positivity]) J
    have e : (J:ℝ) * (1/J) = 1 := by field_simp
    rw [e] at h
    rw [← one_div ((1 + 1 / (J:ℝ))^J)]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine (rare_many (J*score) hp hr each sub sep ?_ ?_).relax hrisk
  · push_cast
    have hpos := mul_nonneg hp (Nat.cast_nonneg (α := ℝ) S.card)
    have h0 : 0 ≤ (S.card : ℝ) / J := by positivity
    linarith [show (2:ℝ)/J*S.card = 2*((S.card:ℝ)/J) by ring]
  · push_cast
    unfold r
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hle : (S.card : ℝ) / J * p ≤ (S.card : ℝ) / J :=
      mul_le_of_le_one_right (by positivity) ht
    calc
      _ = (S.card : ℝ)*p + (S.card:ℝ)/J*p := by ring
      _ ≤ _ := by linarith [show (2:ℝ)/J*S.card = 2*((S.card:ℝ)/J) by ring]

end Counting

end MaximumTransversals.Prob
end
end

-- ProbNumbers
section
/-!
## Numeric interfaces for fixed-size losses
-/

open Finset
open scoped Classical
noncomputable section
namespace MaximumTransversals.Prob

/-- Required binary probability exponent at target height y. -/
def score (y Z : ℕ) := y^2 + 2^(y-Z)

/-- Fresh rate for permanent blocks at the level using scale v. -/
def p (B v : ℕ) : ℝ := risk (100*B*v)

/-- Exterior rate increasing with the step number i. -/
def t (B v₀ i : ℕ) : ℝ := p B v₀ / 8 * (2-risk i)

/-- Sufficient parameters for one descending step. The scores are integer
exponents of 1/2. The old score a becomes b on the larger graph. -/
def Drop (T m N H J ℓ a b : ℕ) : Prop :=
  ∃ h d e s u v : ℕ,
    2*h ≤ H ∧ 0 < J ∧ J^2 * s ≤ ℓ ∧
    T ≤ 2^d ∧ d+e ≤ a ∧ b+1 ≤ e*h*m ∧
    N ≤ 2^u ∧ u+v ≤ s ∧ b+1 ≤ v*h

end MaximumTransversals.Prob
end
end

-- NestFault
section
namespace Nested
open Finset
open scoped Classical

variable {A D C : Type}

noncomputable def subloss [Fintype A] (E : Finset (C × D × A)) (c : C) (d : D) : Finset A :=
  univ.filter (fun a => (c,d,a) ∈ E)

noncomputable def damaged [Fintype C] (bad : C → D → Prop) : Finset C :=
  univ.filter (fun c => ∃ d, bad c d)

def faulty [Fintype A] [Fintype C] (L : ℕ) (bad : Finset A → Prop)
    (E : Finset (C × D × A)) : Prop :=
  L < (damaged (fun c d => bad (subloss E c d))).card

@[simp] theorem mem_subloss [Fintype A] {E : Finset (C × D × A)} {c : C} {d : D} {a : A} :
    a ∈ subloss E c d ↔ (c,d,a) ∈ E := by simp [subloss]

@[simp] theorem mem_damaged [Fintype C] {bad : C → D → Prop} {c : C} :
    c ∈ damaged bad ↔ ∃ d, bad c d := by simp [damaged]

end Nested
end

-- ProbFault
section
/-!
## Faults inside a block

Use the graph construction's actual predicate Nested.faulty. The abstract
property below can be instantiated on an arbitrary subset of physical
coordinates. It handles mixtures of direct subblock erasures and erasures
tested from their constituent ground copies.
-/

open Finset
open scoped Classical
noncomputable section
namespace MaximumTransversals.Prob

open Nested

variable {A C D Ω X : Type}

section Group
variable [Fintype Ω] [Fintype C] [Fintype D]
    {Z : Ω → Finset X} {U : Finset X} {p : ℝ}

/-- The only separation needed here is between different units c.
Objects with a common c can overlap arbitrarily. -/
theorem damaged_rate (L : ℕ) (B : C → Finset X) (E : C → D → Ω → Prop)
    (hp : 0 ≤ p) (each : ∀ c d, Rare Z (B c) (E c d) p)
    (sub : ∀ c, B c ⊆ U) (sep : ∀ i j, j ≠ i → Disjoint (B j) (B i)) :
    Rare Z U (fun x => L < (damaged (fun c d => E c d x)).card)
      ((Fintype.card C * (Fintype.card D * p))^L) := by
  let F := fun c x => ∃ d : D, E c d x
  have hc : ∀ c ∈ (univ : Finset C), Rare Z (B c) (F c) (Fintype.card D * p) := by
    intro c _
    simpa [F] using Rare.join univ (E c) (fun d _ => each c d)
  let r := (Fintype.card C : ℝ) * (Fintype.card D * p)
  have hr : 0 ≤ r := by unfold r; positivity
  have h : Rare Z U (Many univ F (L+1)) (r^L) := by
    apply rare_many L (mul_nonneg (Nat.cast_nonneg _) hp) hr hc
      (fun c _ => sub c) (fun i _ j _ => sep i j)
    · linarith
    · rw [card_univ]
      change r ≤ _
      linarith
  apply h.equiv
  intro x
  simp only [Many]
  exact_mod_cast (show L+1 ≤ (damaged (fun c d => E c d x)).card ↔ _ from Iff.rfl)

end Group

/-- A bound for the block's fault test, uniform in the surrounding graph
and stable under increasing events on all coordinates outside this block. -/
def Reliable (bad : Finset A → Prop) (t p : ℝ) : Prop :=
  ∀ {Ω X : Type} [Fintype Ω] (Z : Ω → Finset X) (U : Finset X)
    (B : A → Finset X) (E : Ω → Finset A),
    (∀ a, Rare Z (B a) (fun x => a ∈ E x) t) →
    (∀ a, B a ⊆ U) →
    (∀ a b, b ≠ a → Disjoint (B b) (B a)) →
    Rare Z U (fun x => bad (E x)) p

section Reliable
variable {bad : Finset A → Prop} {p t p' t' : ℝ}

lemma Reliable.relax (h : Reliable bad t p) (ht : t' ≤ t) (hp : p ≤ p') :
    Reliable bad t' p' := by
  intro Ω X _ Z U B E each sub sep
  exact (h Z U B E (fun a => (each a).relax ht) sub sep).relax hp

/-- A seed block consists of two ground copies. -/
theorem seed_reliable (h : 2*t ≤ p) :
    Reliable (fun E : Finset Bool => E.Nonempty) t p := by
  intro Ω X _ Z U B E each sub _
  have step := Rare.join univ (fun a x => a ∈ E x)
    (fun a _ => (each a).extend (sub a))
  rw [card_univ, Fintype.card_bool, Nat.cast_ofNat] at step
  apply (step.relax h).equiv
  intro x
  simp [Finset.Nonempty]

/-- The fault recurrence under any compatible conditioning. -/
theorem Reliable.step [Fintype A] [Fintype C] [Fintype D]
    (h : Reliable bad t p) (L : ℕ) (hp : 0 ≤ p)
    (budget : (Fintype.card C * (Fintype.card D * p))^L ≤ p') :
    Reliable (faulty (C := C) (D := D) L bad) t p' := by
  intro Ω X _ Z U B E each sub sep
  let V := fun c => (univ : Finset (D × A)).biUnion fun z => B (c,z)
  have incl (c : C) (d : D) (a : A) : B (c,d,a) ⊆ V c :=
    subset_biUnion_of_mem (fun z => B (c,z)) (mem_univ (d,a))
  have inU (c : C) : V c ⊆ U := by
    intro x hx
    obtain ⟨z,_, hz⟩ := mem_biUnion.mp hx
    exact sub _ hz
  have apart (c b : C) (ne : b ≠ c) : Disjoint (V b) (V c) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (sep (c,j) (b,i) (fun e => ne (congrArg Prod.fst e))) hi hj
  let F := fun c d x => bad (subloss (E x) c d)
  have subblock (c : C) (d : D) : Rare Z (V c) (F c d) p := by
    apply h Z _ (fun a => B (c,d,a)) (fun x => subloss (E x) c d)
      (fun a => (each (c,d,a)).equiv (fun _ => mem_subloss.symm)) (incl c d)
    exact fun a b ne => sep _ _ (fun e => ne (congrArg (fun z => z.2.2) e))
  exact (damaged_rate L V F hp subblock inU apart).relax budget

end Reliable

/-- Arithmetic for the fault step, including the terminal step. -/
theorem block_risk {c d v B L : ℕ}
    (hc : c ≤ 2^(16*v)) (hd : d ≤ 2^(16*B*v)) (hb : 1 ≤ B) :
    ((c : ℝ) * (d * risk (100*B*v)))^L ≤ risk (v*L) := by
  unfold risk
  rw [pow_mul _ v L]
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_assoc, ← Nat.cast_mul]
  apply risk_cost (d := 16*v+16*B*v)
  · rw [pow_add]
    exact Nat.mul_le_mul hc hd
  · have := Nat.mul_le_mul_right v hb
    linarith

theorem block_margin {v u B L : ℕ} (hv : 1 ≤ v) (hu : u ≤ v^2)
    (hl : 100*B*v + 4 ≤ L) : risk (v*L) ≤ risk (100*B*u + 4) := by
  apply risk_mono
  have h := Nat.mul_le_mul_left v hl
  have := Nat.mul_le_mul_left (100*B) hu
  linarith

end MaximumTransversals.Prob
end
end

-- ProbScales
section
/-!
## Exact integer exponents for one recursive call

The recursion needs a quadratic reserve to pay for naming units even
when the exponential part of the current score is small. A single
transition pays separately for spoils and for all records failing.
-/

open Finset
open scoped Classical
noncomputable section
namespace MaximumTransversals.Prob

variable {v v' y y' u τ Z Z' μ B v₀ i : ℕ}

private theorem big_pow {n : ℕ} (h : 256 ≤ n) : n^20 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    have step := Nat.pow_le_pow_left (show 64*(n+1) ≤ 65*n by omega) 20
    rw [mul_pow, mul_pow] at step
    have le : (n+1)^20 ≤ 2*n^20 := by omega
    rw [pow_succ (2:ℕ) n]
    omega

private theorem reserve {n : ℕ} (hn : 256 ≤ n) (hy : y ≤ 2*n) : y^2 ≤ 2^n := by
  calc
    _ ≤ (2*n)^2 := Nat.pow_le_pow_left hy _
    _ = 4*n^2 := by ring
    _ ≤ n^2*n^2 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = n^4 := by ring
    _ ≤ n^20 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := big_pow hn

theorem terminal_numeric (hv : 256 ≤ v) (hy : y ≤ v^10) (hz : y ≤ Z) :
    y+2+score y Z ≤ v * 2^(8*v-2) := by
  have large : y^2 ≤ 2^v := by
    refine (Nat.pow_le_pow_left hy 2).trans ?_
    rw [← pow_mul]
    exact big_pow hv
  have lo : y ≤ y^2 := by nlinarith
  have top : 4 ≤ 2^v := (by decide : 4 ≤ 2^2).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  unfold score
  rw [Nat.sub_eq_zero_of_le hz, pow_zero]
  have h : 2^v ≤ 2^(8*v-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.mul_le_mul (show 4 ≤ v by omega) h
  omega

private theorem long (hv : 256 ≤ v) (hy : v^8 ≤ y) : 100000 * v^2 ≤ y := by
  have h : 100000 ≤ v^6 :=
    (by decide : 100000 ≤ 256^6).trans (Nat.pow_le_pow_left hv 6)
  exact (Nat.mul_le_mul_right _ h).trans (by rw [show v^6*v^2 = v^8 by ring]; exact hy)

private theorem retry_room (hv : 256 ≤ v) (hy : v^8 ≤ y) (hy' : y-τ ≤ y')
    (low : 2000*v^2 ≤ τ) (hi : τ ≤ y/10) (hu : u ≤ v^2)
    (jump : Z'+2000*v^2 ≤ Z+μ) :
    score y Z + 1 ≤ (y'^2-τ + 2^(y'-Z')) * 2^(τ-3*u-1000*v^2-1) * 2^μ := by
  let n := τ-3*u-1000*v^2-1
  have v2 : 256 ≤ v^2 := by nlinarith
  have ylarge := long hv hy
  have nlow : 4 ≤ n := by unfold n; omega
  have m : 16 ≤ 2^n * 2^μ := by
    rw [← pow_add]
    exact (by decide : 16 ≤ 2^4).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have small : y^2 + 1 ≤ (y'^2-τ) * (2^n * 2^μ) := by
    have grow := Nat.pow_le_pow_left (show y ≤ 2*y' by omega) 2
    rw [mul_pow] at grow
    have pos : 1 ≤ y' := by omega
    have sq : y' ≤ y'^2 := by nlinarith
    have := Nat.mul_le_mul_left (y'^2-τ) m
    omega
  have large : 2^(y-Z) ≤ 2^(y'-Z') * (2^n * 2^μ) := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold n; omega)
  rw [mul_assoc, add_mul]
  unfold score
  change _ ≤ (y'^2-τ) * (2^n * 2^μ) + 2^(y'-Z') * (2^n * 2^μ)
  omega

private theorem spill_room (hv : 256 ≤ v) (hy : v^8 ≤ y) (hy' : y-τ ≤ y')
    (hi : τ ≤ y/10) (hu : u ≤ v^2) (hz : 4000*v^2 ≤ Z) :
    score y Z + 1 ≤ 2^(y'-5*v^2-1) * 2^(τ-3*u-1000*v^2-1) := by
  let n := y-1010*v^2-2
  have v2 : 256 ≤ v^2 := by nlinarith
  have ylarge := long hv hy
  have hn : 256 ≤ n := by unfold n; omega
  have a : y^2 ≤ 2^n := reserve hn (by unfold n; omega)
  have b : 2^(y-Z) ≤ 2^n := Nat.pow_le_pow_right (by decide) (by unfold n; omega)
  have c : 1 ≤ 2^n := Nat.one_le_pow _ _ (by decide)
  rw [← pow_add]
  calc
    _ ≤ 4 * 2^n := by unfold score; omega
    _ = 2^(n+2) := by rw [pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold n; omega)

/-- The probability transition, using only a lower bound on y' and
no assumption on how the number of schedules is obtained. -/
theorem drop_numeric {N : ℕ} (hv : 256 ≤ v) (hy : v^8 ≤ y) (hy' : y-τ ≤ y')
    (low : 2000*v^2 ≤ τ) (hi : τ ≤ y/10) (hu : u ≤ v^2)
    (hz : 4000*v^2 ≤ Z) (jump : Z'+2000*v^2 ≤ Z+μ)
    (positions : N ≤ 2^(3*τ)) :
    Drop (2^τ) (2^μ) N (2^(τ-3*u-1000*v^2)) (2^(v^2))
      (2^(y'-v^2)) (score y' Z') (score y Z) := by
  refine ⟨2^(τ-3*u-1000*v^2-1), τ, y'^2-τ + 2^(y'-Z'),
    2^(y'-5*v^2), 3*τ, 2^(y'-5*v^2-1), ?_, by positivity, ?_, le_rfl, ?_,
    retry_room hv hy hy' low hi hu jump, positions, ?_, spill_room hv hy hy' hi hu hz⟩
  · have v2 : 256 ≤ v^2 := by nlinarith
    rw [← pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    omega
  · have large := long hv hy
    rw [← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  · unfold score
    have h : y' ≤ y'^2 := by nlinarith
    omega
  · have v2 : 256 ≤ v^2 := by nlinarith
    have large := long hv hy
    have h : 3*τ ≤ y'-5*v^2-1 := by omega
    have fit := h.trans (Nat.lt_two_pow_self (n := y'-5*v^2-1)).le
    have eq : 2^(y'-5*v^2) = 2^(y'-5*v^2-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega

/-- The fault test has slack for the next physical erasure rate. -/
theorem fault_margin (hv : 256 ≤ v) (hb : B ≤ v) (grow : v' ≤ v^2) :
    risk (v * 2^(8*v-2)) ≤ risk (100*B*v' + 4) := by
  apply block_margin (by omega) grow
  calc
    _ ≤ 104 * v^2 := by nlinarith
    _ ≤ v^2 * v^2 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = v^4 := by ring
    _ ≤ v^20 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ 2^v := big_pow hv
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem advance {A C D : Type} [Fintype A] [Fintype C] [Fintype D]
    {bad : Finset A → Prop} {s : ℝ} (law : Reliable bad s (p B v))
    (hv : 256 ≤ v) (hb : 1 ≤ B) (small : B ≤ v) (grow : v' ≤ v^2)
    (units : Fintype.card C ≤ 2^(16*v)) (copies : Fintype.card D ≤ 2^(16*B*v)) :
    Reliable (Nested.faulty (C := C) (D := D) (2^(8*v-2)) bad) s (p B v') :=
  law.step _ (risk_pos _).le
    ((block_risk units copies hb).trans ((fault_margin hv small grow).trans
      (risk_mono (Nat.le_add_right _ _))))

theorem seed (B v₀ : ℕ) :
    Reliable (fun E : Finset Bool => E.Nonempty) (p B v₀/4) (p B v₀) := by
  apply seed_reliable
  have hp : 0 < p B v₀ := risk_pos _
  linarith

lemma risk_top (e : ℕ) : risk e ≤ 1 := by
  simpa only [risk, pow_zero] using risk_mono (Nat.zero_le e)

theorem t_range (B v₀ i : ℕ) :
    0 ≤ t B v₀ i ∧ t B v₀ i ≤ p B v₀/4 ∧ t B v₀ i ≤ 1 := by
  have h : 0 ≤ p B v₀ := (risk_pos _).le
  have h' : p B v₀ ≤ 1 := risk_top _
  have low := mul_nonneg h (risk_pos i).le
  have top := mul_le_of_le_one_right h (risk_top i)
  unfold t
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma gap_aux {m n : ℕ} (h : m+2 ≤ n) : 3 / ((2^n : ℕ) : ℝ) ≤ risk m := by
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have hu : risk m * (2:ℝ)^(m+2) = 4 := by
    rw [pow_add, ← mul_assoc, show risk m * (2:ℝ)^m = 1 by
      unfold risk; rw [← mul_pow]; norm_num]
    norm_num
  have he := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) (risk_pos m).le
  linarith

theorem rate_gap (hv : 256 ≤ v) (start : v₀ ≤ v) (grow : v ≤ v') (index : i ≤ v)
    (wide : 1000*B*v' ≤ v^2) :
    risk (100*B*v'+4) + 3 / ((2^(v^2) : ℕ) : ℝ) ≤ p B v' ∧
    t B v₀ i + 3 / ((2^(v^2) : ℕ) : ℝ) ≤ t B v₀ (i+1) := by
  have h : 10*(100*B*v') ≤ v^2 := by linarith
  have h' : 100*B*v₀ ≤ 100*B*v' := Nat.mul_le_mul_left _ (start.trans grow)
  have size : 10*v + 100 ≤ v^2 := by nlinarith
  constructor
  · have margin := gap_aux (m := 100*B*v'+4) (n := v^2) (by omega)
    have factor : risk (100*B*v'+4) = p B v' * ((1:ℝ)/2)^4 := pow_add _ _ _
    have pos : 0 < p B v' := risk_pos _
    linarith
  · have margin := gap_aux (m := 100*B*v₀ + i + 4) (n := v^2) (by omega)
    have factor : t B v₀ (i+1) - t B v₀ i = risk (100*B*v₀ + i + 4) := by
      unfold t p risk
      rw [pow_succ _ i, pow_add _ (100*B*v₀ + i), pow_add _ (100*B*v₀)]
      ring
    linarith

/-- Height constant at level zero. The parameter v is the initial v₀. -/
def ratio (B v : ℕ) := risk (4000*v^2 + 4 + (100*B*v + 4))

lemma ratio_pos (B v : ℕ) : 0 < ratio B v := risk_pos _

lemma zero_rates (B v : ℕ) :
    2 * risk (100*B*v+4) ≤ p B v ∧ p B v ≤ 1 ∧
    2 * risk (100*B*v+4) ≤ t B v 0 ∧ t B v 0 ≤ 1 := by
  have he : risk (100*B*v+4) = p B v * ((1:ℝ)/2)^4 := pow_add _ _ _
  have eq : t B v 0 = p B v / 8 := by norm_num [t,risk]
  have hp : 0 < p B v := risk_pos _
  exact ⟨by linarith, risk_top _, by linarith, (t_range B v 0).2.2⟩

theorem zero_numeric {n : ℕ} (B : ℕ) (size : n ≤ 2^(y+2)) (base : Z ≤ 4000*v^2) :
    ratio B v * n ≤ risk (100*B*v+4) * ((2^(y-v^2) : ℕ) : ℝ) ∧
    ((100*B*v+4 : ℕ) : ℝ) * (ratio B v * n) ≤ score y Z := by
  let r := 100*B*v+4
  let m := 4000*v^2+4
  let k := y-4000*v^2
  have fit : n ≤ 2^m * 2^k := by
    rw [← pow_add]
    exact size.trans (Nat.pow_le_pow_right (by decide) (by unfold m k; omega))
  have small : ratio B v * n ≤ risk r * (2:ℝ)^k := by
    apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr fit) (ratio_pos B v).le).trans
    push_cast
    change risk (m+r) * _ ≤ _
    unfold risk
    rw [pow_add, mul_mul_mul_comm, ← mul_pow]
    norm_num
  constructor
  · apply small.trans
    apply mul_le_mul_of_nonneg_left _ (risk_pos _).le
    exact_mod_cast Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide)
      (show k ≤ y-v^2 by unfold k; omega)
  · have mul : (r:ℝ) * risk r ≤ 1 := by
      simpa only [risk, pow_zero] using risk_cost (a := r) (d := r) (e := 0)
        (Nat.lt_two_pow_self (n := r)).le le_rfl
    apply (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg r)).trans
    rw [← mul_assoc]
    refine (mul_le_of_le_one_left (by positivity) mul).trans ?_
    have h : 2^k ≤ score y Z :=
      (Nat.pow_le_pow_right (by decide) (show k ≤ y-Z by unfold k; omega)).trans
        (Nat.le_add_left _ _)
    exact_mod_cast h

end MaximumTransversals.Prob
end
end

-- ProbHits
section
/-!
## Exact attainable size and transversals from fixed-list erasures

At the last level pin the entire object containing each prescribed vertex.
An object may be an unopened block, including all its copies, or a single
exterior copy. One does not need additional erasures inside unopened blocks.
-/

open Finset
open scoped Classical
noncomputable section
namespace MaximumTransversals.Prob

open Shuffles

variable {V A J : Type} [Fintype A] [DecidableEq A] [DecidableEq J]
    {name : A → J} {q : J → ℝ} {e r : ℕ} {h : ℝ} {fail : Finset A → Prop}

/-- If all lists have room, every small set is contained in the losses
of at least one successful outcome. -/
theorem survive (law : chance (fun π => fail (sample name q π)) ≤ risk e)
    (rates : ∀ j, 2 * risk r ≤ q j ∧ q j ≤ 1)
    (W : Finset A) (room : ∀ j, (W.card : ℝ) ≤ risk r * (fibre name j).card)
    (budget : r * W.card < e) :
    ∃ D, W ⊆ D ∧ ¬fail D := by
  by_contra! h
  have bound : risk r ^ W.card ≤ chance (fun π => W ⊆ sample name q π) := by
    refine contains name q (fun j => (rates j).2) W (risk_pos r).le ?_
    intro j
    have hq := mul_le_mul_of_nonneg_right (rates j).1
      (Nat.cast_nonneg (α := ℝ) (fibre name j).card)
    linarith [room j]
  have low := (bound.trans (mono (fun π => h (sample name q π)))).trans law
  have strict : risk e < risk r ^ W.card := by
    apply lt_of_le_of_lt (risk_mono (Nat.succ_le_of_lt budget))
    unfold risk
    rw [pow_succ, ← pow_mul]
    exact mul_lt_of_lt_one_right (by positivity) (by norm_num)
  exact strict.not_ge low

/-- All small sets of pinned vertices are avoided by some independent
set of the prescribed size. -/
theorem avoid_pins [Fintype V] {G : SimpleGraph V} {target : ℕ}
    (atomOf : V → A)
    (law : chance (fun π => fail (sample name q π)) ≤ risk e)
    (rates : ∀ j, 2 * risk r ≤ q j ∧ q j ≤ 1)
    (height : ∀ j, h ≤ risk r * (fibre name j).card)
    (score : r * h ≤ e) (hr : 0 < r)
    (lift : ∀ D, ¬fail D → ∃ I : Finset V, G.IsIndepSet (↑I : Set V) ∧ I.card = target ∧
      ∀ v ∈ I, atomOf v ∉ D)
    (pins : Finset V) (small : (pins.card : ℝ) < h) :
    Realizes G target pins := by
  let W := pins.image atomOf
  have hw : (W.card : ℝ) < h :=
    lt_of_le_of_lt (Nat.cast_le.mpr card_image_le) small
  have budget : r * W.card < e := by
    have hlt := (mul_lt_mul_of_pos_left hw
      (show 0 < (r : ℝ) by exact_mod_cast hr)).trans_le score
    exact_mod_cast hlt
  obtain ⟨D, cover, ok⟩ := survive law rates W (fun j => hw.le.trans (height j)) budget
  obtain ⟨I, hi, hs, clean⟩ := lift D ok
  exact ⟨I, hi, hs, disjoint_left.mpr fun v hv hpin =>
    clean v hv (cover (mem_image_of_mem atomOf hpin))⟩

/-- The vertex-to-object map need not be injective. -/
theorem hits [Fintype V] {G : SimpleGraph V} {target : ℕ}
    (atomOf : V → A)
    (law : chance (fun π => fail (sample name q π)) ≤ risk e)
    (rates : ∀ j, 2 * risk r ≤ q j ∧ q j ≤ 1)
    (height : ∀ j, h ≤ risk r * (fibre name j).card)
    (score : r * h ≤ e) (hr : 0 < r) (hh : 0 < h)
    (lift : ∀ D, ¬fail D → ∃ I : Finset V, G.IsIndepSet (↑I : Set V) ∧ I.card = target ∧
      ∀ v ∈ I, atomOf v ∉ D)
    (cap : G.indepNum ≤ target) :
    G.indepNum = target ∧ ∀ pins, HitsMax G pins → h ≤ pins.card := by
  have avoid := avoid_pins atomOf law rates height score hr lift
  obtain ⟨I, hi, hs, _⟩ := avoid ∅ (by simpa using hh)
  have he : G.indepNum = target := cap.antisymm (hs ▸ hi.card_le_indepNum)
  refine ⟨he, ?_⟩
  intro P hp
  by_contra! small
  obtain ⟨I, hi, hs, hd⟩ := avoid P small
  exact hp I hi (hs.trans he.symm) hd

end MaximumTransversals.Prob
end
end

-- ProbSpoil
section
/-!
## Simultaneous spoils on disjoint lists

Composing the conditional bounds twice gives the joint tail even when
the new lists cut across all the old lists. No independence assumption
on the spoiled-list indicators is needed.
-/

open Finset
open scoped Classical
noncomputable section
namespace MaximumTransversals.Prob

open Shuffles

variable {O N Ω X : Type} [Fintype O] [DecidableEq N]

def spoiled (name : O → N) (p : N → ℝ) (J : ℕ) (F : O → Ω → Prop) (j : N) :=
  Many (fibre name j) F ((p j + 2/J) * (fibre name j).card)

def excess [Fintype N] (name : O → N) (p : N → ℝ) (J : ℕ) (F : O → Ω → Prop)
    (h : ℕ) := Many univ (spoiled name p J F) h

/-- At least h lists spoiled. The list count costs d bits per named
list, leaving e bits per named list from the initial score. -/
theorem spoil_tail [Fintype X] [Fintype Ω] [Nonempty Ω] [Fintype N]
    (Z : Ω → Finset X) (name : O → N) (p : N → ℝ) (F : O → Ω → Prop)
    (B : O → Finset X) {J score h d e b : ℕ}
    (hj : 0 < J) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (each : ∀ o, Rare Z (B o) (F o) (p (name o)))
    (apart : ∀ o o', o' ≠ o → Disjoint (B o') (B o))
    (length : ∀ j, J^2 * score ≤ (fibre name j).card)
    (lists : Fintype.card N ≤ 2^d) (slack : d+e ≤ score)
    (cost : b ≤ e*h) :
    chance (excess name p J F h) ≤ risk b := by
  classical
  let V := fun j => (fibre name j).biUnion B
  have one (j : N) : Rare Z (V j) (spoiled name p J F j) (risk score) := by
    refine rare_tail hj (hp j).1 (hp j).2 (B := B) ?_ ?_ ?_ (length j)
    · intro o ho
      have hn := (mem_filter.mp ho).2
      rw [← hn]
      exact each o
    · exact fun o ho => subset_biUnion_of_mem B ho
    · exact fun o _ o' _ => apart o o'
  have sep (i j : N) (ne : j ≠ i) : Disjoint (V j) (V i) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨o, ho, he⟩ := mem_biUnion.mp hx
    obtain ⟨o', ho', he'⟩ := mem_biUnion.mp hy
    have hu : o ≠ o' := by
      intro eq
      subst o'
      exact ne ((mem_filter.mp ho).2.symm.trans (mem_filter.mp ho').2)
    exact disjoint_left.mp (apart o' o hu) he he'
  have hcount := rare_fault (S := univ) (U := univ) h (risk_pos score).le (fun j _ => one j)
    (fun j _ => subset_univ _) (fun i _ j _ => sep i j)
  apply hcount.upper.trans
  rw [card_univ]
  apply le_trans _ (risk_mono cost)
  unfold risk
  rw [pow_mul _ e h]
  exact pow_le_pow_left₀ (by positivity) (risk_cost lists slack) _

/-- Any event with fewer than h spoiled lists turns into at most h
prescribed omissions under any single schedule's holder map. -/
theorem force_spoils [Fintype N] {C : Type} [DecidableEq C]
    (name : O → N) (p : N → ℝ) (F : O → Ω → Prop) {J h : ℕ}
    (holder : N → C) (x : Ω) (ok : ¬excess name p J F h x) :
    ∃ E : Finset C, E.card ≤ h ∧ ∀ j, holder j ∉ E →
      (( (fibre name j).filter (fun o => F o x)).card : ℝ) ≤
        (p j + 2/J) * (fibre name j).card := by
  let L := univ.filter (fun j => spoiled name p J F j x)
  have hc : L.card < h := by
    have hl : (L.card : ℝ) < h := lt_of_not_ge ok
    exact_mod_cast hl
  refine ⟨L.image holder, card_image_le.trans hc.le, ?_⟩
  intro j hj
  exact le_of_not_ge (fun h => hj (mem_image_of_mem holder
    (show j ∈ L from mem_filter.mpr ⟨mem_univ _, h⟩)))

end MaximumTransversals.Prob
end
end

-- SharpProduct
section
/-!
## Simultaneous tests on independent coordinates

Each unit draws one random permutation, which must work for all
permitted patterns at once. Count sets of h failing units directly.
-/

open MaximumTransversals.Prob MaximumTransversals.Shuffles Finset
open scoped Classical
noncomputable section
namespace Slots.Together

variable {Ω Γ S C W A J : Type}

section Failures
variable [Fintype C] [DecidableEq C] [Fintype Γ]

/-- At least h units have some failing pattern. -/
def badUnits (F : C → Γ → Prop) (h : ℕ) (g : C → Γ) : Prop :=
  h ≤ (univ.filter fun c => F c (g c)).card

theorem badUnits_bound (F : C → Γ → Prop) (h : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (low : ∀ c, chance (F c) ≤ p) :
    chance (badUnits F h) ≤ (Fintype.card C * p)^h := by
  let choices := (univ : Finset C).powersetCard h
  let event := fun (I : Finset C) (g : C → Γ) => ∀ c ∈ I, F c (g c)
  have incl (g : C → Γ) (fail : badUnits F h g) : ∃ I ∈ choices, event I g := by
    obtain ⟨I,sub,size⟩ := exists_subset_card_eq fail
    exact ⟨I,mem_powersetCard.mpr ⟨subset_univ _,size⟩,fun c hc => (mem_filter.mp (sub hc)).2⟩
  have one (I : Finset C) (hi : I ∈ choices) : chance (event I) ≤ p^h := by
    let B (c : C) (π : Γ) := c ∈ I → F c π
    change chance (fun g : C → Γ => ∀ c, B c (g c)) ≤ _
    rw [all_coordinates B]
    calc
      _ ≤ ∏ c : C, if c ∈ I then p else 1 := by
        apply prod_le_prod₀ (fun _ _ => nonneg _)
        intro c _
        by_cases hit : c ∈ I
        · rw [ite_eq_left hit]
          exact (mono (fun g hg => hg hit)).trans (low c)
        · rw [ite_eq_right hit]
          exact top _
      _ = p^h := by
        rw [← prod_filter]
        have eq : univ.filter (fun c => c ∈ I) = I := by ext; simp
        rw [eq,prod_const,(mem_powersetCard.mp hi).2]
  apply (mono incl).trans
  apply (join_bound choices event one).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
  have size : choices.card ≤ (Fintype.card C)^h := by
    unfold choices
    rw [card_powersetCard,card_univ]
    exact Nat.choose_le_pow _ _
  exact_mod_cast size

end Failures

section Placement

variable [Fintype Ω] [Nonempty Ω] [Fintype Γ] [Nonempty Γ]

/-- Average over a random placement. One placement works against the
whole law of subsequent erasures. -/
private theorem average (problem : Γ → Ω → Prop) (spoil : Ω → Prop) {p q : ℝ}
    (tail : chance spoil ≤ p) (hq : 0 ≤ q)
    (attempt : ∀ x, ¬spoil x → chance (fun π => problem π x) ≤ q) :
    ∃ π, chance (problem π) ≤ p + q := by
  apply fix
  rw [← perm (Equiv.prodComm Ω Γ)]
  change chance (fun x : Ω × Γ => problem x.2 x.1) ≤ _
  rw [slices (fun x π => problem π x)]
  have hn : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ (∑ x, (flag (spoil x) + q)) / Fintype.card Ω := by
      apply div_le_div_of_nonneg_right _ hn.le
      apply sum_le_sum
      intro x _
      by_cases h : spoil x
      · simp only [flag, ite_eq_left h]
        exact (top _).trans (le_add_of_nonneg_right hq)
      · simpa [flag, h] using attempt x h
    _ = chance spoil + q := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, add_div,
        mul_div_cancel_left₀ _ hn.ne']
      rfl
    _ ≤ _ := add_le_add_left tail _

end Placement

section Selection

variable [Fintype Ω] [Nonempty Ω] [Fintype C] [DecidableEq C]
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [DecidableEq J]

/-- Every fitting loss mask is tested on the same permutation. If any
pattern fails, its unit is classified as bad before choosing a record. -/
theorem pick {name : A → J} {q : J → ℝ} {a b d e h m : ℕ}
    (schedule : W → S) (keep : W → Finset C) (fit : W → Prop)
    (M : Ω → W → C → Finset A)
    (menus : ∀ x s c, ∃ U : Finset (Finset A), U.card ≤ 2^m ∧
      ∀ w, fit w → schedule w = s → c ∈ keep w → M x w c ∈ U)
    (fail : C → Finset A → Prop) (inc : ∀ c D E, D ⊆ E → fail c D → fail c E)
    (law : ∀ c, chance (fun π => fail c (sample name q π)) ≤ risk a)
    (problem : (S → C → group name) → Ω → Prop) (spoil : Ω → Prop)
    (tail : chance spoil ≤ risk (b+1))
    (respond : ∀ x, ¬spoil x → ∀ s, ∀ I : Finset C, I.card < h →
      ∃ w, fit w ∧ schedule w = s ∧ Disjoint I (keep w) ∧
        ∀ c ∈ keep w, Fits name q (M x w c))
    (lift : ∀ π x, problem π x → ∀ w, fit w → ∃ c ∈ keep w,
      fail c (discard name (M x w c) (π (schedule w) c)))
    (units : Fintype.card C ≤ 2^d) (slack : m+(d+e) ≤ a)
    (amp : b+1 ≤ e*h*Fintype.card S) :
    ∃ π, chance (problem π) ≤ risk b := by
  suffices hh : ∃ π, chance (problem π) ≤ risk (b+1) + risk (b+1) by
    obtain ⟨π, hπ⟩ := hh
    exact ⟨π, hπ.trans (risk_add le_rfl le_rfl)⟩
  apply average problem spoil tail (risk_pos _).le
  intro x ok
  choose U few cover using menus x
  let V := fun s c => (U s c).filter (Fits name q)
  let bad (s : S) (c : C) (π : group name) :=
    ∃ M ∈ V s c, fail c (discard name M π)
  have rates (s : S) (c : C) : chance (bad s c) ≤ risk (d+e) := by
    let B := fun D (π : group name) => fail c (discard name D π)
    have one (D : Finset A) (hD : D ∈ V s c) : chance (B D) ≤ risk a :=
      ((mem_filter.mp hD).2.compare _ (inc c)).trans (law c)
    exact (join_bound (V s c) B one).trans
      (risk_cost ((card_filter_le _ _).trans (few s c)) slack)
  have one (s : S) : chance (badUnits (bad s) h) ≤ risk (e*h) := by
    apply (badUnits_bound _ _ (risk_pos _).le (rates s)).trans
    unfold risk
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (risk_cost units le_rfl) _
  have sub : ∀ π, problem π x → ∀ s, badUnits (bad s) h (π s) := by
    intro π blocked s
    by_contra few
    let I := univ.filter (fun c => bad s c (π s c))
    have small : I.card < h := by
      apply Nat.lt_of_not_ge
      unfold badUnits at few
      convert few using 4
    obtain ⟨w, hw, hs, hd, fits⟩ := respond x ok s I small
    obtain ⟨c, hc, hb⟩ := lift π x blocked w hw
    rw [hs] at hb
    exact disjoint_left.mp hd (mem_filter.mpr ⟨mem_univ _,M x w c,
      mem_filter.mpr ⟨cover s c w hw hs hc,fits c hc⟩,hb⟩) hc
  apply (mono sub).trans
  rw [all_coordinates (fun s => badUnits (bad s) h)]
  calc
    _ ≤ ∏ _s : S, risk (e*h) := prod_le_prod₀ (fun _ _ => nonneg _) (fun s _ => one s)
    _ = risk (e*h*Fintype.card S) := by rw [prod_const,card_univ]; exact (pow_mul _ _ _).symm
    _ ≤ _ := risk_mono amp

end Selection

end Slots.Together
end
end
