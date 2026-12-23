module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-! # A finite counting form of the general Lovász local lemma

`exists_avoiding` is the general (asymmetric) local lemma for the uniform measure on a finite type.
`card_inter_mul_card` supplies the independence hypothesis for uniformly random functions. -/

open Finset

namespace DomaticStars

section LLL
variable {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq I]

/-- Outcomes that avoid every event indexed by `S`. -/
def avoid (A : I → Finset Ω) (S : Finset I) : Finset Ω := univ.filter fun ω => ∀ j ∈ S, ω ∉ A j

omit [DecidableEq I] in
lemma mem_avoid {A : I → Finset Ω} {S : Finset I} {ω : Ω} :
    ω ∈ avoid A S ↔ ∀ j ∈ S, ω ∉ A j := by simp [avoid]

omit [DecidableEq I] in
lemma avoid_anti (A : I → Finset Ω) {S T : Finset I} (h : S ⊆ T) : avoid A T ⊆ avoid A S :=
  fun _ hω => mem_avoid.2 fun j hj => mem_avoid.1 hω j (h hj)

lemma card_avoid_insert (A : I → Finset Ω) (S : Finset I) (a : I) :
    ((avoid A (insert a S)).card : ℝ) = (avoid A S).card - (A a ∩ avoid A S).card := by
  have h1 : avoid A (insert a S) = avoid A S \ A a := by
    ext ω; simp only [mem_sdiff, mem_avoid, mem_insert, forall_eq_or_imp]; tauto
  have h2 := card_sdiff_add_card_inter (avoid A S) (A a)
  rw [h1, inter_comm]
  have : (((avoid A S \ A a).card + (avoid A S ∩ A a).card : ℕ) : ℝ) = (avoid A S).card := by
    exact_mod_cast h2
  push_cast at this; linarith

/-- Chain rule: adding the events of `T` one at a time costs at most `∏ (1 - x)`. -/
lemma prod_mul_avoid_le (A : I → Finset Ω) (x : I → ℝ) (hx1 : ∀ i, x i < 1) (S T : Finset I)
    (h : ∀ a ∈ T, ∀ U, S ⊆ U → U ⊆ S ∪ T → a ∉ U →
      ((A a ∩ avoid A U).card : ℝ) ≤ x a * (avoid A U).card) (hST : Disjoint S T) :
    (∏ j ∈ T, (1 - x j)) * (avoid A S).card ≤ ((avoid A (S ∪ T)).card : ℝ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [disjoint_insert_right] at hST
    have ih' := ih (fun b hb U h1 h2 h3 => h b (mem_insert_of_mem hb) U h1
      (h2.trans (union_subset_union_right (subset_insert _ _))) h3) hST.2
    have ha' := h a (mem_insert_self _ _) (S ∪ T) subset_union_left
      (union_subset_union_right (subset_insert _ _)) (by simp [ha, hST.1])
    rw [prod_insert ha, union_insert, card_avoid_insert]
    have := mul_le_mul_of_nonneg_left ih' (sub_nonneg.2 (hx1 a).le)
    nlinarith

/-- **General Lovász local lemma**, counting form. `Γ i` contains the events on which `A i` may
depend. -/
theorem exists_avoiding [Nonempty Ω] [Fintype I] (A : I → Finset Ω) (Γ : I → Finset I) (x : I → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hind : ∀ i (S : Finset I), Disjoint S (Γ i) → i ∉ S →
      (A i ∩ avoid A S).card * Fintype.card Ω = (A i).card * (avoid A S).card)
    (hp : ∀ i, ((A i).card : ℝ) ≤ x i * (∏ j ∈ Γ i, (1 - x j)) * Fintype.card Ω) :
    ∃ ω, ∀ i, ω ∉ A i := by
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ j, 0 ≤ 1 - x j := fun j => sub_nonneg.2 (hx1 j).le
  have key : ∀ S : Finset I, ∀ i ∉ S, ((A i ∩ avoid A S).card : ℝ) ≤ x i * (avoid A S).card := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro i hi
      have hS : (S \ Γ i) ∪ (S ∩ Γ i) = S := sdiff_union_inter S (Γ i)
      have chain := prod_mul_avoid_le A x hx1 (S \ Γ i) (S ∩ Γ i)
        (fun a ha U _ h2 h3 => by
          rw [hS] at h2
          exact ih U (Finset.ssubset_iff_subset_ne.2 ⟨h2, fun h => h3 (h ▸ (mem_inter.1 ha).1)⟩) a h3)
        (disjoint_sdiff_inter S (Γ i))
      rw [hS] at chain
      have e := hind i (S \ Γ i) sdiff_disjoint (fun h => hi (mem_sdiff.1 h).1)
      have e' : ((A i ∩ avoid A (S \ Γ i)).card : ℝ) * Fintype.card Ω
          = (A i).card * (avoid A (S \ Γ i)).card := by exact_mod_cast e
      have m : ((A i ∩ avoid A S).card : ℝ) ≤ (A i ∩ avoid A (S \ Γ i)).card := by
        exact_mod_cast card_le_card (inter_subset_inter_left (avoid_anti A sdiff_subset))
      have p : ∏ j ∈ Γ i, (1 - x j) ≤ ∏ j ∈ S ∩ Γ i, (1 - x j) :=
        prod_le_prod_of_subset_of_le_one₀ inter_subset_right (fun j _ => h1 j)
          (fun j _ _ => by linarith [hx0 j])
      have q : ((A i ∩ avoid A (S \ Γ i)).card : ℝ) ≤
          x i * (∏ j ∈ Γ i, (1 - x j)) * (avoid A (S \ Γ i)).card := by
        have := mul_le_mul_of_nonneg_right (hp i) (Nat.cast_nonneg (α := ℝ) (avoid A (S \ Γ i)).card)
        rw [← e'] at this
        refine le_of_mul_le_mul_right (a := (Fintype.card Ω : ℝ)) ?_ hΩ
        linarith
      calc _ ≤ _ := m
        _ ≤ _ := q
        _ ≤ x i * ((∏ j ∈ S ∩ Γ i, (1 - x j)) * (avoid A (S \ Γ i)).card) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p (Nat.cast_nonneg _)) (hx0 i)
        _ ≤ _ := mul_le_mul_of_nonneg_left chain (hx0 i)
  have fin := prod_mul_avoid_le A x hx1 ∅ univ (fun a _ U _ _ h3 => key U a h3) (by simp)
  have e0 : avoid A ∅ = univ := by ext; simp [mem_avoid]
  have pos : (0 : ℝ) < (avoid A (∅ ∪ univ)).card := by
    refine lt_of_lt_of_le (mul_pos (prod_pos fun j _ => sub_pos.2 (hx1 j)) ?_) fin
    rw [e0, card_univ]; exact hΩ
  obtain ⟨ω, hω⟩ := card_pos.1 (by exact_mod_cast pos : 0 < (avoid A (∅ ∪ univ)).card)
  exact ⟨ω, fun i => mem_avoid.1 hω i (by simp)⟩

end LLL

section Functions
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- `A` depends only on the coordinates in `S`. -/
def DependsOnly (A : Finset (V → C)) (S : Set V) : Prop :=
  ∀ f g : V → C, (∀ v ∈ S, f v = g v) → (f ∈ A ↔ g ∈ A)

/-- Events determined by disjoint sets of coordinates are independent. -/
theorem card_inter_mul_card (A B : Finset (V → C)) (S : Set V)
    (hA : DependsOnly A S) (hB : DependsOnly B Sᶜ) :
    (A ∩ B).card * Fintype.card (V → C) = A.card * B.card := by
  classical
  rw [← card_univ, ← card_product, ← card_product]
  let sw : (V → C) × (V → C) → (V → C) × (V → C) := fun p =>
    (fun v => if v ∈ S then p.1 v else p.2 v, fun v => if v ∈ S then p.2 v else p.1 v)
  have hsw : ∀ p, sw (sw p) = p := by
    rintro ⟨f, g⟩
    ext v <;> by_cases h : v ∈ S <;> simp [sw, h]
  have a1 : ∀ p, (sw p).1 ∈ A ↔ p.1 ∈ A := fun p => hA _ _ fun v hv => by simp [sw, hv]
  have b1 : ∀ p, (sw p).2 ∈ B ↔ p.1 ∈ B := fun p =>
    hB _ _ fun v hv => by
      have hv' : v ∉ S := hv
      simp [sw, hv']
  refine card_bij' (fun p _ => sw p) (fun p _ => sw p) ?_ ?_ (fun p _ => hsw p) (fun p _ => hsw p)
  · intro p hp
    simp only [mem_product, mem_inter, mem_univ, and_true] at hp ⊢
    exact ⟨(a1 p).2 hp.1, (b1 p).2 hp.2⟩
  · intro p hp
    simp only [mem_product, mem_inter, mem_univ, and_true] at hp ⊢
    exact ⟨(a1 p).2 hp.1, by have := b1 (sw p); rw [hsw] at this; exact this.1 hp.2⟩

/-- Functions that miss some value on `M`. -/
def missing (M : Finset V) : Finset (V → C) := univ.filter fun f => ∃ c, ∀ v ∈ M, f v ≠ c

lemma missing_dependsOnly (M : Finset V) : DependsOnly (missing (C := C) M) (M : Set V) := by
  intro f g h
  simp only [missing, mem_filter, mem_univ, true_and]
  exact exists_congr fun c => forall₂_congr fun v hv => by rw [h v hv]

/-- Union bound for the event that `M` misses some colour. -/
lemma card_missing_le [Nonempty C] (M : Finset V) :
    ((missing (C := C) M).card : ℝ) ≤
      Fintype.card C * (1 - 1 / (Fintype.card C : ℝ)) ^ M.card * Fintype.card (V → C) := by
  have hk : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hk1 : 1 ≤ Fintype.card C := Fintype.card_pos
  have h1 : missing (C := C) M ⊆ univ.biUnion fun c : C =>
      Fintype.piFinset fun v => if v ∈ M then univ.erase c else univ := by
    intro f hf
    obtain ⟨c, hc⟩ := (mem_filter.1 hf).2
    refine mem_biUnion.2 ⟨c, mem_univ _, Fintype.mem_piFinset.2 fun v => ?_⟩
    by_cases hv : v ∈ M <;> simp [hv, hc]
  have h2 : ∀ c : C, ((Fintype.piFinset fun v : V => if v ∈ M then univ.erase c else univ).card : ℝ)
      = (1 - 1 / (Fintype.card C : ℝ)) ^ M.card * Fintype.card (V → C) := by
    intro c
    rw [Fintype.card_piFinset, Fintype.card_fun]
    have : ∀ v : V, (((if v ∈ M then univ.erase c else univ : Finset C).card : ℕ) : ℝ)
        = (if v ∈ M then (1 - 1 / (Fintype.card C : ℝ)) else 1) * Fintype.card C := by
      intro v; by_cases hv : v ∈ M
      · simp only [hv, ite_true, card_erase_of_mem (mem_univ c), card_univ]
        push_cast [Nat.cast_sub hk1]; field_simp
      · simp [hv]
    push_cast
    rw [prod_congr rfl fun v _ => this v, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const,
      prod_const, card_univ]
  have h3 : ((missing (C := C) M).card : ℝ) ≤ ∑ c : C, ((Fintype.piFinset fun v : V =>
      if v ∈ M then univ.erase c else univ).card : ℝ) := by
    exact_mod_cast (card_le_card h1).trans card_biUnion_le
  rw [sum_congr rfl fun c _ => h2 c, sum_const, card_univ, nsmul_eq_mul] at h3
  linarith

end Functions
end DomaticStars
