module

public import YAK.Statement
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Weights, isolated vertices and blow-ups

`extend` adds isolated vertices (adapted from our earlier work for large `k`).
For loopless `D`, `blow q D` replaces each vertex by `q` independent ones. For a prime `q ≥ |V|` the
maps `v ↦ (v, a ι(v) + t)` give `q²` copies of `D` in it without a common pair of different
vertices, so `τ_k` grows at least by the factor `q²`. -/

namespace YusterAllK

open Finset
open scoped Classical

lemma exists_cover {V : Type*} [Fintype V] (k : ℕ) (hk : 0 < k) (D : Digraph V) :
    ∃ U, IsCover k D U ∧ #U = tau k D :=
  Nat.sInf_mem (s := {n | ∃ U, IsCover k D U ∧ #U = n})
    ⟨_, univ, fun _ _ => ⟨⟨0, hk⟩, mem_univ _⟩, rfl⟩

/-- Every directed `k`-cycle has weight at least `c`, so `c ν_k` is at most the total weight. -/
lemma nu_le_of_weight {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {D : Digraph V}
    (w : V × V → ℕ) (c : ℕ)
    (hw : ∀ x : Fin k → V, IsDirCycle D x → c ≤ ∑ i, w (x i, x (finRotate k i))) :
    c * nu k D ≤ ∑ e, w e := by
  obtain ⟨P, hP, hc⟩ : ∃ P, IsPacking k D P ∧ nu k D = #P := by
    have hne : ((univ : Finset (Finset (Finset (V × V)))).filter (IsPacking k D)).Nonempty :=
      ⟨∅, mem_filter.2 ⟨mem_univ _, by simp, by simp⟩⟩
    obtain ⟨P, hP, h⟩ := exists_mem_eq_sup _ hne card
    exact ⟨P, (mem_filter.1 hP).2, h⟩
  rw [hc]
  calc c * #P = ∑ C ∈ P, c := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ C ∈ P, ∑ e ∈ C, w e := sum_le_sum fun C hC => by
        obtain ⟨x, hx, rfl⟩ := hP.1 C hC
        rw [cycleArcs, sum_image fun i _ j _ h => hx.1 (Prod.mk.inj h).1]
        exact hw x hx
    _ = ∑ e ∈ P.biUnion id, w e := (sum_biUnion hP.2).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

/-! ## Isolated vertices -/

/-- `D` on a larger vertex set. -/
def extend {V V' : Type*} (f : V ↪ V') (D : Digraph V) : Digraph V' where
  Adj a b := ∃ u v, D.Adj u v ∧ f u = a ∧ f v = b

section
variable {V V' : Type*} [Fintype V] [Fintype V'] (f : V ↪ V') (D : Digraph V) (k : ℕ)

lemma tau_le_extend (hk : 0 < k) : tau k D ≤ tau k (extend f D) := by
  obtain ⟨U, hU, hc⟩ := exists_cover k hk (extend f D)
  rw [← hc]
  have h1 : IsCover k D (univ.filter fun e : V × V => (f e.1, f e.2) ∈ U) := by
    intro x hx
    obtain ⟨i, hi⟩ := hU (fun i => f (x i))
      ⟨f.injective.comp hx.1, fun i => ⟨_, _, hx.2 i, rfl, rfl⟩⟩
    exact ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  refine le_trans (Nat.sInf_le ⟨_, h1, rfl⟩) ?_
  refine card_le_card_of_injOn (fun e : V × V => (f e.1, f e.2))
    (fun e he => (mem_filter.1 he).2) ?_
  intro e _ e' _ h
  exact Prod.ext (f.injective (Prod.mk.inj h).1) (f.injective (Prod.mk.inj h).2)

lemma extend_nu_le [DecidableEq V] [DecidableEq V'] : nu k (extend f D) ≤ nu k D := by
  unfold nu
  refine Finset.sup_le fun P' hP' => ?_
  obtain ⟨h1, h2⟩ := (mem_filter.1 hP').2
  let g : V × V → V' × V' := fun e => (f e.1, f e.2)
  let pull : Finset (V' × V') → Finset (V × V) := fun C => univ.filter fun e => g e ∈ C
  have hcyc : ∀ C ∈ P', ∃ x : Fin k → V, IsDirCycle D x ∧ pull C = cycleArcs x ∧
      C = (cycleArcs x).image g := by
    intro C hC
    obtain ⟨y, hy, rfl⟩ := h1 C hC
    choose u v huv hu hv using hy.2
    have hv' : ∀ i, v i = u (finRotate k i) := fun i =>
      f.injective ((hv i).trans (hu _).symm)
    have himg : cycleArcs y = (cycleArcs u).image g := by
      ext e
      simp only [cycleArcs, mem_image, mem_univ, true_and, exists_exists_eq_and, g, hu]
    refine ⟨u, ⟨fun i j h => hy.1 ?_, fun i => hv' i ▸ huv i⟩, ?_, himg⟩
    · rw [← hu i, ← hu j, h]
    · ext e
      rw [himg]
      simp only [pull, mem_filter, mem_univ, true_and, mem_image]
      refine ⟨?_, fun h => ⟨e, h, rfl⟩⟩
      rintro ⟨e', he', h⟩
      have : e' = e := Prod.ext (f.injective (Prod.mk.inj h).1) (f.injective (Prod.mk.inj h).2)
      exact this ▸ he'
  have hinj : Set.InjOn pull P' := by
    intro C hC C' hC' h
    obtain ⟨x, _, a1, a2⟩ := hcyc C hC
    obtain ⟨x', _, b1, b2⟩ := hcyc C' hC'
    rw [a2, b2, ← a1, ← b1, h]
  rw [← card_image_of_injOn hinj]
  refine le_sup (f := card) (mem_filter.2 ⟨mem_univ _, fun C hC => ?_, ?_⟩)
  · obtain ⟨C', hC', rfl⟩ := mem_image.1 hC
    obtain ⟨x, hx, a1, _⟩ := hcyc C' hC'
    exact ⟨x, hx, a1⟩
  · intro C hC C' hC' hne
    obtain ⟨E, hE, rfl⟩ := mem_image.1 (mem_coe.1 hC)
    obtain ⟨E', hE', rfl⟩ := mem_image.1 (mem_coe.1 hC')
    have hd := h2 hE hE' fun h => hne (by rw [h])
    refine disjoint_left.2 fun e he he' => ?_
    exact disjoint_left.1 hd (mem_filter.1 he).2 (mem_filter.1 he').2

end

/-! ## Blow-ups -/

/-- Pull back adjacency along the first projection. For loopless `D` each fibre is independent. -/
def blow {V : Type*} (q : ℕ) (D : Digraph V) : Digraph (V × ZMod q) where
  Adj a b := D.Adj a.1 b.1

section
variable {V : Type*} [Fintype V] {k q : ℕ} [Fact q.Prime] {D : Digraph V}

lemma blow_nu_le (w : V × V → ℕ) (c : ℕ) (hw : ∀ x : Fin k → V,
    (∀ i, D.Adj (x i) (x (finRotate k i))) → c ≤ ∑ i, w (x i, x (finRotate k i))) :
    c * nu k (blow q D) ≤ q ^ 2 * ∑ e, w e := by
  refine (nu_le_of_weight (fun e : (V × ZMod q) × (V × ZMod q) => w (e.1.1, e.2.1)) c
    fun x hx => hw (fun i => (x i).1) hx.2).trans (le_of_eq ?_)
  simp only [Fintype.sum_prod_type, sum_const, card_univ, ZMod.card, smul_eq_mul, ← mul_sum]
  ring

lemma tau_le_blow (hk : 0 < k) (hD : ∀ v, ¬ D.Adj v v) (hq : Fintype.card V ≤ q) :
    q ^ 2 * tau k D ≤ tau k (blow q D) := by
  obtain ⟨U, hU, hc⟩ := exists_cover k hk (blow q D)
  obtain ⟨f⟩ : Nonempty (V ↪ ZMod q) :=
    Function.Embedding.nonempty_of_card_le (by rwa [ZMod.card])
  let g : ZMod q × ZMod q → V → V × ZMod q := fun z v => (v, z.1 * f v + z.2)
  let C : ZMod q × ZMod q → Finset (V × V) := fun z =>
    univ.filter fun e => e.1 ≠ e.2 ∧ (g z e.1, g z e.2) ∈ U
  have h1 : ∀ z, tau k D ≤ #(C z) := by
    intro z
    refine Nat.sInf_le ⟨C z, fun x hx => ?_, rfl⟩
    obtain ⟨i, hi⟩ := hU (fun i => g z (x i))
      ⟨fun i j h => hx.1 (Prod.mk.inj h).1, fun i => hx.2 i⟩
    have hne : x i ≠ x (finRotate k i) := by
      intro h
      have h2 := hx.2 i
      rw [← h] at h2
      exact hD _ h2
    exact ⟨i, mem_filter.2 ⟨mem_univ _, hne, hi⟩⟩
  have h2 : ∑ z, #(C z) ≤ #U := by
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun y => (g y.1 y.2.1, g y.1 y.2.2)) (fun y hy => ?_) ?_
    · exact (mem_filter.1 (mem_sigma.1 hy).2).2.2
    · rintro ⟨⟨a, t⟩, u, v⟩ hy ⟨⟨a', t'⟩, u', v'⟩ _ h
      have hne : u ≠ v := (mem_filter.1 (mem_sigma.1 hy).2).2.1
      simp only [g, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, h3⟩, rfl, h4⟩ := h
      have h5 : (a - a') * (f u - f v) = 0 := by linear_combination h3 - h4
      have h6 : a = a' := sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right
        (sub_ne_zero.2 (f.injective.ne hne)))
      subst h6
      obtain rfl := add_left_cancel h3
      rfl
  rw [← hc]
  refine le_trans ?_ h2
  calc q ^ 2 * tau k D = ∑ _z : ZMod q × ZMod q, tau k D := by
        rw [sum_const, card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul, sq]
    _ ≤ _ := sum_le_sum fun z _ => h1 z

end

end YusterAllK
