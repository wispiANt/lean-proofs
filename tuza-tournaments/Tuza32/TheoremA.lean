module

public import Mathlib

@[expose] public section

/-!
# Tuza's Problem 32 for tournaments: Theorem A (averaging over relabelings)

Paper source: research/opg-minimum-number-of-transitive-subtournaments-of-order-3-in-a-tournament/
tuza32/tuza32-w2-opus-proof/RESULT.md, "Theorem A".

Let `T` be a tournament on `Fin n` and let `B i` (`i : ι`) be vertex sets ("blocks") on the labels
`Fin n` that pairwise share at most one vertex (so the cliques they span are edge-disjoint).
Blocks indexed by `Tri` are triangles (3 vertices); every other block `i` carries a proved lower
bound `m i` on the TT3-packing number of every tournament on `(B i).card` vertices (`NuLB`).
Then some relabeling `σ` gives an arc-disjoint TT3 packing of size at least `⌈E⌉`, where
`E = ∑_{i ∉ Tri} m i + #Tri * t(T) / C(n,3)`, and `t(T) = ∑_v C(d⁺(v), 2)`.

## Relation to the fractional package (`palomar-tt3frac`, namespace `FracTT3`)
* `TT` below is verbatim `FracTT3.TT`: the ordered triple `(a, b, c)` with `a → b → c`, `a → c`.
* `IsTournament adj` bundles exactly the package's hypotheses `hirr` and `htour`.
* `IsPacking adj P`: every element of `P` is a `TT` triple, and distinct elements share no
  (unordered) pair of vertices, i.e. no arc. Its indicator function is a 0/1 point of the
  package's fractional-packing polytope (each arc lies in at most one triple of `P`).
* `ttCount adj` is the number of `TT` ordered triples = number of copies of TT3
  (each TT3 has exactly one such ordering, `TT.unique`).
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32

variable {n : ℕ}

/-- The ordered triple `(a, b, c)` spans a transitive triple: `a → b`, `b → c`, `a → c`.
Identical to `FracTT3.TT`. -/
def TT (adj : Fin n → Fin n → Prop) (t : Fin n × Fin n × Fin n) : Prop :=
  adj t.1 t.2.1 ∧ adj t.2.1 t.2.2 ∧ adj t.1 t.2.2

/-- A tournament on `Fin n`: the hypotheses `hirr`, `htour` of `FracTT3.fractional_tt3_packing`. -/
structure IsTournament (adj : Fin n → Fin n → Prop) : Prop where
  irrefl : ∀ u, ¬ adj u u
  tour : ∀ u v, u ≠ v → (adj u v ↔ ¬ adj v u)

/-- Vertex set of a triple. -/
def verts (t : Fin n × Fin n × Fin n) : Finset (Fin n) := {t.1, t.2.1, t.2.2}

/-- The three (unordered) arcs of a triple. -/
def arcs (t : Fin n × Fin n × Fin n) : Finset (Sym2 (Fin n)) :=
  {s(t.1, t.2.1), s(t.2.1, t.2.2), s(t.1, t.2.2)}

/-- An arc-disjoint packing of transitive triples. -/
def IsPacking (adj : Fin n → Fin n → Prop) (P : Finset (Fin n × Fin n × Fin n)) : Prop :=
  (∀ t ∈ P, TT adj t) ∧
    (P : Set (Fin n × Fin n × Fin n)).Pairwise fun t u => Disjoint (arcs t) (arcs u)

/-- `ν(T) ≥ m` for every tournament `T` on `s` vertices. -/
def NuLB (s m : ℕ) : Prop :=
  ∀ adj : Fin s → Fin s → Prop, IsTournament adj →
    ∃ P : Finset (Fin s × Fin s × Fin s), IsPacking adj P ∧ m ≤ P.card

/-- `t(T)`: the number of transitive triples (copies of TT3). -/
def ttCount (adj : Fin n → Fin n → Prop) : ℕ := (univ.filter fun t => TT adj t).card

/-- Out-degree. -/
def outdeg (adj : Fin n → Fin n → Prop) (v : Fin n) : ℕ := (univ.filter fun w => adj v w).card

/-- The vertex sets of the transitive triples. -/
def transSets (adj : Fin n → Fin n → Prop) : Finset (Finset (Fin n)) :=
  (univ.filter fun t => TT adj t).image verts

variable {adj : Fin n → Fin n → Prop}

lemma IsTournament.asymm (hT : IsTournament adj) {u v : Fin n} (h : adj u v) : ¬ adj v u := by
  by_cases huv : u = v
  · subst huv; exact absurd h (hT.irrefl u)
  · exact (hT.tour u v huv).1 h

lemma TT.ne (hT : IsTournament adj) {t : Fin n × Fin n × Fin n} (h : TT adj t) :
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> intro e
  · rw [e] at h1; exact hT.irrefl _ h1
  · rw [e] at h2; exact hT.irrefl _ h2
  · rw [e] at h3; exact hT.irrefl _ h3

lemma card_verts (hT : IsTournament adj) {t : Fin n × Fin n × Fin n} (h : TT adj t) :
    (verts t).card = 3 := by
  obtain ⟨h1, h2, h3⟩ := TT.ne hT h
  exact card_eq_three.2 ⟨_, _, _, h1, h3, h2, rfl⟩

/-- A 3-set carries at most one transitive ordering. -/
lemma TT.unique (hT : IsTournament adj) {t u : Fin n × Fin n × Fin n} (ht : TT adj t)
    (hu : TT adj u) (h : verts t = verts u) : t = u := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨a', b', c'⟩ := u
  obtain ⟨n1, n2, n3⟩ := TT.ne hT hu
  have ha : a' ∈ verts (a, b, c) := by rw [h]; simp [verts]
  have hb : b' ∈ verts (a, b, c) := by rw [h]; simp [verts]
  have hc : c' ∈ verts (a, b, c) := by rw [h]; simp [verts]
  simp only [verts, mem_insert, mem_singleton] at ha hb hc
  obtain ⟨h1, h2, h3⟩ := ht
  obtain ⟨h1', h2', h3'⟩ := hu
  simp only at n1 n2 n3 h1 h2 h3 h1' h2' h3'
  have A : ∀ x y, adj x y → adj y x → False := fun x y hxy hyx => hT.asymm hxy hyx
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso; solve_by_elim)

lemma card_transSets (hT : IsTournament adj) : (transSets adj).card = ttCount adj :=
  card_image_of_injOn fun _ ht _ hu h =>
    TT.unique hT (mem_filter.1 (mem_coe.1 ht)).2 (mem_filter.1 (mem_coe.1 hu)).2 h

/-- `t(T) = ∑_v C(d⁺(v), 2)`. -/
theorem ttCount_eq (hT : IsTournament adj) : ttCount adj = ∑ v, (outdeg adj v).choose 2 := by
  unfold ttCount
  rw [card_eq_sum_card_fiberwise (f := fun t : Fin n × Fin n × Fin n => t.1) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun a _ => ?_
  set O := univ.filter fun w => adj a w with hO
  have hX : ((univ.filter fun t => TT adj t).filter fun t => t.1 = a).card =
      (O.offDiag.filter fun p => adj p.1 p.2).card := by
    refine card_bij' (fun t _ => t.2) (fun p _ => (a, p)) ?_ ?_ ?_ ?_
    · rintro ⟨a', b, c⟩ ht
      simp only [mem_filter, mem_univ, true_and] at ht
      obtain ⟨⟨h1, h2, h3⟩, rfl⟩ := ht
      simp only [mem_filter, mem_offDiag, O, mem_univ, true_and]
      refine ⟨⟨h1, h3, ?_⟩, h2⟩
      intro e; subst e; exact hT.irrefl _ h2
    · rintro ⟨b, c⟩ hp
      simp only [mem_filter, mem_offDiag, O, mem_univ, true_and] at hp
      obtain ⟨⟨h1, h3, -⟩, h2⟩ := hp
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨⟨h1, h2, h3⟩, trivial⟩
    · rintro ⟨a', b, c⟩ ht
      simp only [mem_filter, mem_univ, true_and] at ht
      simp [ht.2]
    · intro p _; rfl
  have hswap : (O.offDiag.filter fun p => ¬ adj p.1 p.2).card =
      (O.offDiag.filter fun p => adj p.1 p.2).card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ h
      simp only [mem_filter, mem_offDiag, Prod.fst_swap, Prod.snd_swap] at h ⊢
      obtain ⟨⟨hx, hy, hxy⟩, hn⟩ := h
      exact ⟨⟨hy, hx, Ne.symm hxy⟩, (hT.tour y x (Ne.symm hxy)).2 hn⟩
    · rintro ⟨x, y⟩ h
      simp only [mem_filter, mem_offDiag, Prod.fst_swap, Prod.snd_swap] at h ⊢
      obtain ⟨⟨hx, hy, hxy⟩, h'⟩ := h
      exact ⟨⟨hy, hx, Ne.symm hxy⟩, hT.asymm h'⟩
    · intro p _; simp
    · intro p _; simp
  have hsplit := card_filter_add_card_filter_not (s := O.offDiag)
    (fun p : Fin n × Fin n => adj p.1 p.2)
  rw [hswap, offDiag_card] at hsplit
  have hd : outdeg adj a = O.card := rfl
  rw [hX, hd, Nat.choose_two_right, Nat.mul_sub_one]
  generalize (O.offDiag.filter fun p => adj p.1 p.2).card = X at hsplit ⊢
  generalize O.card * O.card - O.card = Y at hsplit ⊢
  omega

/-- Permutations act transitively on sets of a given size. -/
lemma exists_perm_image (B S : Finset (Fin n)) (h : B.card = S.card) :
    ∃ ρ : Equiv.Perm (Fin n), B.image ρ = S := by
  let e : {x // x ∈ B} ≃ {x // x ∈ S} := Finset.equivOfCardEq h
  refine ⟨e.extendSubtype, ?_⟩
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact Equiv.extendSubtype_mem e x hx
  · rw [card_image_of_injective _ (Equiv.injective _), h]

lemma card_fiber_eq (B S : Finset (Fin n)) (h : B.card = S.card) :
    (univ.filter fun σ : Equiv.Perm (Fin n) => B.image σ = S).card =
      (univ.filter fun σ : Equiv.Perm (Fin n) => B.image σ = B).card := by
  obtain ⟨ρ, hρ⟩ := exists_perm_image B S h
  refine card_bij' (fun σ _ => ρ⁻¹ * σ) (fun σ _ => ρ * σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    rw [Equiv.Perm.coe_mul, ← image_image, hσ, ← hρ, image_image]
    ext x; simp
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    rw [Equiv.Perm.coe_mul, ← image_image, hσ, hρ]
  · intro σ _; simp
  · intro σ _; simp

/-- Each `k`-set is the image of `B` under the same number `c` of permutations, and
`c * C(n, k) = n!` (here `n! = |Perm (Fin n)|`). -/
lemma fiber_mul_choose (B : Finset (Fin n)) :
    (univ.filter fun σ : Equiv.Perm (Fin n) => B.image σ = B).card * n.choose B.card =
      Fintype.card (Equiv.Perm (Fin n)) := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm (Fin n))))
    (f := fun σ : Equiv.Perm (Fin n) => B.image σ) (t := powersetCard B.card univ)
    (by intro σ _; simp [mem_powersetCard, card_image_of_injective _ σ.injective])
  rw [← card_univ, h, sum_congr rfl fun S hS => card_fiber_eq B S ((mem_powersetCard.1 hS).2.symm),
    sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

lemma card_perm_trans (hT : IsTournament adj) (B : Finset (Fin n)) (hB : B.card = 3) :
    (univ.filter fun σ : Equiv.Perm (Fin n) => B.image σ ∈ transSets adj).card =
      (transSets adj).card *
        (univ.filter fun σ : Equiv.Perm (Fin n) => B.image σ = B).card := by
  have h := card_eq_sum_card_fiberwise
    (s := univ.filter fun σ : Equiv.Perm (Fin n) => B.image σ ∈ transSets adj)
    (f := fun σ : Equiv.Perm (Fin n) => B.image σ) (t := transSets adj)
    (fun σ hσ => (mem_filter.1 hσ).2)
  rw [h, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun S hS => ?_
  have h3 : S.card = 3 := by
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hS
    exact card_verts hT (mem_filter.1 ht).2
  rw [← card_fiber_eq B S (by rw [hB, h3]), filter_filter]
  congr 1
  ext σ
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  intro e; rw [e]; exact hS

/-- Blocks sharing at most one vertex, each with a local packing inside it: the union is a
packing, and its size is the sum. -/
lemma glue (hT : IsTournament adj) {ι : Type*} [Fintype ι] (S : ι → Finset (Fin n))
    (hS : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1)
    (Q : ι → Finset (Fin n × Fin n × Fin n)) (hQ : ∀ i, IsPacking adj (Q i))
    (hQS : ∀ i, ∀ t ∈ Q i, verts t ⊆ S i) :
    IsPacking adj (univ.biUnion Q) ∧ (univ.biUnion Q).card = ∑ i, (Q i).card := by
  have arcs_mem : ∀ {t : Fin n × Fin n × Fin n}, TT adj t → ∀ {e}, e ∈ arcs t →
      ∃ x y, x ≠ y ∧ x ∈ verts t ∧ y ∈ verts t ∧ e = s(x, y) := by
    intro t ht e he
    obtain ⟨n1, n2, n3⟩ := TT.ne hT ht
    simp only [arcs, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨_, _, n1, by simp [verts], by simp [verts], rfl⟩
    · exact ⟨_, _, n2, by simp [verts], by simp [verts], rfl⟩
    · exact ⟨_, _, n3, by simp [verts], by simp [verts], rfl⟩
  have key : ∀ i j, i ≠ j → ∀ t ∈ Q i, ∀ u ∈ Q j, Disjoint (arcs t) (arcs u) := by
    intro i j hij t ht u hu
    rw [disjoint_left]
    intro e he he'
    obtain ⟨x, y, hxy, hx, hy, rfl⟩ := arcs_mem ((hQ i).1 t ht) he
    obtain ⟨x', y', -, hx', hy', he2⟩ := arcs_mem ((hQ j).1 u hu) he'
    have hxu : x ∈ verts u ∧ y ∈ verts u := by
      rcases Sym2.eq_iff.1 he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hx', hy'⟩
      · exact ⟨hy', hx'⟩
    have h1 : 1 < (S i ∩ S j).card :=
      one_lt_card.2 ⟨x, mem_inter.2 ⟨hQS i t ht hx, hQS j u hu hxu.1⟩,
        y, mem_inter.2 ⟨hQS i t ht hy, hQS j u hu hxu.2⟩, hxy⟩
    have h2 := hS i j hij
    omega
  have hdisj : ((univ : Finset ι) : Set ι).PairwiseDisjoint Q := by
    intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro t ht ht'
    have h3 := card_verts hT ((hQ i).1 t ht)
    have h4 := card_le_card (subset_inter (hQS i t ht) (hQS j t ht'))
    have h5 := hS i j hij
    omega
  refine ⟨⟨?_, ?_⟩, card_biUnion hdisj⟩
  · intro t ht
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 ht
    exact (hQ i).1 t hi
  · intro t ht u hu htu
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 (mem_coe.1 ht)
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 (mem_coe.1 hu)
    by_cases hij : i = j
    · subst hij; exact (hQ i).2 (mem_coe.2 hi) (mem_coe.2 hj) htu
    · exact key i j hij t hi u hj

/-- A lower bound for all tournaments on `s` vertices transfers to every `s`-subset of `T`. -/
lemma transport (hT : IsTournament adj) {s m : ℕ} (hm : NuLB s m) (S : Finset (Fin n))
    (hS : S.card = s) :
    ∃ Q : Finset (Fin n × Fin n × Fin n), IsPacking adj Q ∧ (∀ t ∈ Q, verts t ⊆ S) ∧
      m ≤ Q.card := by
  let f : Fin s → Fin n := S.orderEmbOfFin hS
  have hf : Function.Injective f := (S.orderEmbOfFin hS).injective
  have hfS : ∀ i, f i ∈ S := fun i => S.orderEmbOfFin_mem hS i
  obtain ⟨P, hP, hm'⟩ := hm (fun i j => adj (f i) (f j))
    ⟨fun u => hT.irrefl _, fun u v huv => hT.tour _ _ (hf.ne huv)⟩
  let g : Fin s × Fin s × Fin s → Fin n × Fin n × Fin n := fun t => (f t.1, f t.2.1, f t.2.2)
  have hg : Function.Injective g := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [hf h1, hf h2, hf h3]
  have harcs : ∀ t, arcs (g t) = (arcs t).image (Sym2.map f) := by
    intro t; simp [arcs, g, image_insert, Sym2.map_mk]
  refine ⟨P.image g, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ht
    exact hP.1 u hu
  · intro t ht u hu htu
    obtain ⟨t', ht', rfl⟩ := mem_image.1 (mem_coe.1 ht)
    obtain ⟨u', hu', rfl⟩ := mem_image.1 (mem_coe.1 hu)
    have hne : t' ≠ u' := fun e => htu (e ▸ rfl)
    show Disjoint (arcs (g t')) (arcs (g u'))
    rw [harcs, harcs, disjoint_image (Sym2.map.injective hf)]
    exact hP.2 (mem_coe.2 ht') (mem_coe.2 hu') hne
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ht
    intro x hx
    simp only [verts, g, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact hfS _
  · rwa [card_image_of_injective _ hg]

/-- **Theorem A, fixed relabeling.** For every relabeling `σ`, `T` has an arc-disjoint TT3 packing
inside the blocks `σ(B i)` of size `∑_{cliques} m i + #{triangles i : σ(B i) transitive}`.
(Use this form when averaging over a subgroup of relabelings, e.g. the ALIGN lemmas.) -/
theorem packing_of_perm (hT : IsTournament adj) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → Finset (Fin n)) (hB : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (Tri : Finset ι) (m : ι → ℕ) (hm : ∀ i ∉ Tri, NuLB (B i).card (m i))
    (σ : Equiv.Perm (Fin n)) :
    ∃ P, IsPacking adj P ∧ (∀ t ∈ P, ∃ i, verts t ⊆ (B i).image σ) ∧
      ∑ i ∈ Triᶜ, m i + (Tri.filter fun i => (B i).image σ ∈ transSets adj).card ≤ P.card := by
  let S : ι → Finset (Fin n) := fun i => (B i).image σ
  have hS : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1 := by
    intro i j hij
    simp only [S, ← image_inter _ _ σ.injective]
    exact card_image_le.trans (hB i j hij)
  have key : ∀ i, ∃ Q : Finset (Fin n × Fin n × Fin n), IsPacking adj Q ∧
      (∀ t ∈ Q, verts t ⊆ S i) ∧
      (if i ∈ Tri then (if S i ∈ transSets adj then 1 else 0) else m i) ≤ Q.card := by
    intro i
    by_cases hi : i ∈ Tri
    · simp only [hi, ↓reduceIte]
      by_cases hs : S i ∈ transSets adj
      · simp only [hs, ↓reduceIte]
        obtain ⟨t, ht, hts⟩ := mem_image.1 hs
        refine ⟨{t}, ⟨?_, ?_⟩, ?_, by simp⟩
        · intro u hu; rw [mem_singleton.1 hu]; exact (mem_filter.1 ht).2
        · intro u hu v hv huv
          exact absurd ((mem_singleton.1 hu).trans (mem_singleton.1 hv).symm) huv
        · intro u hu; rw [mem_singleton.1 hu, hts]
      · simp only [hs, ↓reduceIte]
        exact ⟨∅, ⟨by simp, by simp⟩, by simp, by simp⟩
    · simp only [hi, ↓reduceIte]
      exact transport hT (hm i hi) (S i) (card_image_of_injective _ σ.injective)
  choose Q hQ hQS hQc using key
  obtain ⟨hP, hcard⟩ := glue hT S hS Q hQ hQS
  refine ⟨univ.biUnion Q, hP, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 ht
    exact ⟨i, hQS i t hi⟩
  · rw [hcard]
    have e1 : (univ.filter fun i => i ∈ Tri) = Tri := by ext; simp
    have e2 : (univ.filter fun i => ¬ i ∈ Tri) = Triᶜ := by ext; simp
    calc ∑ i ∈ Triᶜ, m i + (Tri.filter fun i => (B i).image σ ∈ transSets adj).card
        = ∑ i, (if i ∈ Tri then (if S i ∈ transSets adj then 1 else 0) else m i) := by
          rw [sum_ite, e1, e2, card_filter, add_comm]
      _ ≤ ∑ i, (Q i).card := sum_le_sum fun i _ => hQc i

/-- **Theorem A.** Blocks `B i` on the labels `Fin n` pairwise share at most one vertex
(edge-disjoint cliques). Blocks in `Tri` are triangles; every other block `i` carries a lower
bound `m i` on the TT3-packing number of all tournaments of its size. Then the tournament has an
arc-disjoint TT3 packing of size at least `⌈∑_{i ∉ Tri} m i + #Tri * t(T) / C(n,3)⌉`
(attained inside the blocks `σ(B i)` for some relabeling `σ`). -/
theorem theoremA (hT : IsTournament adj) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → Finset (Fin n)) (hB : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (Tri : Finset ι) (hTri : ∀ i ∈ Tri, (B i).card = 3)
    (m : ι → ℕ) (hm : ∀ i ∉ Tri, NuLB (B i).card (m i)) :
    ∃ σ : Equiv.Perm (Fin n), ∃ P, IsPacking adj P ∧
      (∀ t ∈ P, ∃ i, verts t ⊆ (B i).image σ) ∧
      ⌈(∑ i ∈ Triᶜ, (m i : ℚ)) + Tri.card * (ttCount adj : ℚ) / n.choose 3⌉ ≤ (P.card : ℤ) := by
  let f : Equiv.Perm (Fin n) → ℕ := fun σ =>
    (Tri.filter fun i => (B i).image σ ∈ transSets adj).card
  have hsum : ∑ σ, f σ * n.choose 3 = ∑ _σ : Equiv.Perm (Fin n), Tri.card * ttCount adj := by
    have h1 : ∑ σ, f σ = ∑ i ∈ Tri,
        (univ.filter fun σ : Equiv.Perm (Fin n) => (B i).image σ ∈ transSets adj).card := by
      simp only [f, card_filter]
      exact sum_comm
    have h2 : ∀ i ∈ Tri,
        (univ.filter fun σ : Equiv.Perm (Fin n) => (B i).image σ ∈ transSets adj).card *
          n.choose 3 = ttCount adj * Fintype.card (Equiv.Perm (Fin n)) := by
      intro i hi
      rw [card_perm_trans hT (B i) (hTri i hi), mul_assoc, ← hTri i hi, fiber_mul_choose,
        card_transSets hT]
    rw [← sum_mul, h1, sum_mul, sum_congr rfl h2, sum_const, sum_const, card_univ,
      smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨σ, -, hσ⟩ := exists_le_of_sum_le (univ_nonempty (α := Equiv.Perm (Fin n)))
    (le_of_eq hsum.symm)
  obtain ⟨P, hP, hPB, hPc⟩ := packing_of_perm hT B hB Tri m hm σ
  refine ⟨σ, P, hP, hPB, Int.ceil_le.2 ?_⟩
  have hfq : (Tri.card : ℚ) * ttCount adj / n.choose 3 ≤ f σ := by
    rcases Nat.eq_zero_or_pos (n.choose 3) with h0 | hpos
    · rw [h0]; simp
    · rw [div_le_iff₀ (by exact_mod_cast hpos)]
      exact_mod_cast hσ
  have hc : (∑ i ∈ Triᶜ, (m i : ℚ)) + f σ ≤ P.card := by exact_mod_cast hPc
  push_cast
  linarith

end Tuza32

end
