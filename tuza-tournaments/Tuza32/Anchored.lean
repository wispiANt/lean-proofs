module

public import Tuza32.Small

@[expose] public section

/-!
# Tuza's Problem 32 for tournaments: anchored (partition-respecting) averaging

Paper sources: tuza32/tuza32-w10-opus-small/RESULT.md (n = 10, 11; read: tuza32-w11-sol-read/REVIEW.md)
and the restricted averaging of Lemma D (tuza32-w5-opus-redesign/RESULT.md, tuza32-w6-sol-read/REVIEW.md).

* `theoremP`: Theorem A, averaged only over relabelings `σ` with `col (σ v) = lab v` for all `v`
  (labels in class `k` go to vertices in class `k`). An anchor `x` is a one-vertex class; a side
  partition or a cluster structure is a finer class map. Each triangle block `B` then contributes
  `typeFrac`: the fraction of transitive 3-sets among all 3-sets of the same class profile as `B`.
* `sum_cycAt`: `∑_x c_x = 3c`; `card_cycSets`: `c + t = C(n,3)`.
* Arc reversal (`rev`) preserves tournaments, transitive 3-sets, cyclic 3-sets and packings.
* `AnchoredSmall.lean` uses this for `NuLB 10 10` and `NuLB 11 13` (the 13 designs of w10).
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32

/-! ## Permutations respecting class maps -/

/-- If two class maps have equally large classes, some permutation carries one to the other. -/
theorem exists_perm_fibers {α κ : Type*} [Fintype α] [DecidableEq α] [DecidableEq κ] (lab col : α → κ)
    (h : ∀ k, (univ.filter fun v => lab v = k).card = (univ.filter fun v => col v = k).card) :
    ∃ σ : Equiv.Perm α, ∀ v, col (σ v) = lab v := by
  have e : ∀ k, {v // lab v = k} ≃ {v // col v = k} := fun k =>
    Fintype.equivOfCardEq (by simp only [Fintype.card_subtype]; exact h k)
  refine ⟨((Equiv.sigmaFiberEquiv lab).symm.trans (Equiv.sigmaCongrRight e)).trans
    (Equiv.sigmaFiberEquiv col), fun v => ?_⟩
  exact (e (lab v) ⟨v, rfl⟩).2

/-- Two sets with the same class profile are related by a class-preserving permutation. -/
theorem exists_perm_profile {α κ : Type*} [Fintype α] [DecidableEq α] [DecidableEq κ] (col : α → κ) (S S' : Finset α)
    (h : ∀ k, (S.filter fun v => col v = k).card = (S'.filter fun v => col v = k).card) :
    ∃ ρ : Equiv.Perm α, (∀ v, col (ρ v) = col v) ∧ S.image ρ = S' := by
  obtain ⟨ρ, hρ⟩ := exists_perm_fibers (fun v => (col v, decide (v ∈ S)))
    (fun v => (col v, decide (v ∈ S'))) (by
      rintro ⟨k, b⟩
      have key : ∀ T : Finset α,
          (univ.filter fun v => (col v, decide (v ∈ T)) = (k, b)).card =
            if b then (T.filter fun v => col v = k).card
            else (univ.filter fun v => col v = k).card - (T.filter fun v => col v = k).card := by
        intro T
        have e1 : (univ.filter fun v => col v = k).filter (fun v => v ∈ T) =
            T.filter fun v => col v = k := by
          ext v; simp [and_comm]
        have e2 : (T.filter fun v => col v = k).card +
            ((univ.filter fun v => col v = k).filter fun v => ¬ v ∈ T).card =
              (univ.filter fun v => col v = k).card := by
          rw [← e1]; exact card_filter_add_card_filter_not _
        cases b
        · have e3 : (univ.filter fun v => (col v, decide (v ∈ T)) = (k, false)) =
              (univ.filter fun v => col v = k).filter (fun v => ¬ v ∈ T) := by
            ext v; simp [Prod.ext_iff]
          rw [e3]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · have e3 : (univ.filter fun v => (col v, decide (v ∈ T)) = (k, true)) =
              T.filter fun v => col v = k := by
            ext v; simp [Prod.ext_iff, and_comm]
          rw [e3]; simp
      rw [key S, key S', h k])
  have hm : ∀ v, ρ v ∈ S' ↔ v ∈ S := fun v => by
    simpa using (Prod.ext_iff.1 (hρ v)).2
  refine ⟨ρ, fun v => (Prod.ext_iff.1 (hρ v)).1, ?_⟩
  ext w
  simp only [mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact (hm v).2 hv
  · intro hw; exact ⟨ρ.symm w, (hm _).1 (by simpa using hw), by simp⟩

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

/-- `σ` sends every label of class `k` (under `lab`) to a vertex of class `k` (under `col`). -/
def Resp {κ : Type*} (col lab : Fin n → κ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ v, col (σ v) = lab v

/-- The vertex set `S` has, under `col`, the class profile that the label set `B` has under `lab`. -/
def SameProfile {κ : Type*} [DecidableEq κ] (col lab : Fin n → κ) (S B : Finset (Fin n)) : Prop :=
  ∀ k, (S.filter fun v => col v = k).card = (B.filter fun v => lab v = k).card

/-- All vertex sets of the type (class profile) of the label set `B`. -/
def typeSets {κ : Type*} [DecidableEq κ] (col lab : Fin n → κ) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  univ.filter fun S => SameProfile col lab S B

/-- The transitive fraction of the type of `B`: transitive 3-sets of that type over all sets of
that type. -/
def typeFrac {κ : Type*} [DecidableEq κ] (adj : Fin n → Fin n → Prop) (col lab : Fin n → κ)
    (B : Finset (Fin n)) : ℚ :=
  (((typeSets col lab B).filter fun S => S ∈ transSets adj).card : ℚ) / (typeSets col lab B).card

lemma sameProfile_image {κ : Type*} [DecidableEq κ] {col lab : Fin n → κ} {σ : Equiv.Perm (Fin n)}
    (hσ : Resp col lab σ) (B : Finset (Fin n)) : SameProfile col lab (B.image σ) B := by
  intro k
  rw [filter_image, card_image_of_injective _ σ.injective]
  congr 1
  ext v
  simp [hσ v]

/-- The class-respecting relabelings. -/
def respSet {κ : Type*} (col lab : Fin n → κ) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun σ => Resp col lab σ

lemma card_fib_eq {κ : Type*} [DecidableEq κ] {col lab : Fin n → κ} (B S S' : Finset (Fin n))
    (h : ∀ k, (S.filter fun v => col v = k).card = (S'.filter fun v => col v = k).card) :
    ((respSet col lab).filter fun σ : Equiv.Perm (Fin n) => B.image σ = S).card =
      ((respSet col lab).filter fun σ : Equiv.Perm (Fin n) => B.image σ = S').card := by
  obtain ⟨ρ, hρc, hρS⟩ := exists_perm_profile col S S' h
  have hρc' : ∀ v, col (ρ⁻¹ v) = col v := fun v => by
    simpa using (hρc (ρ⁻¹ v)).symm
  have hρS' : S'.image (⇑(ρ⁻¹)) = S := by
    rw [← hρS, image_image]
    ext v
    simp
  refine card_bij' (fun σ _ => ρ * σ) (fun σ _ => ρ⁻¹ * σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [respSet, mem_filter, mem_univ, true_and] at hσ ⊢
    refine ⟨fun v => ?_, ?_⟩
    · rw [Equiv.Perm.coe_mul, Function.comp_apply, hρc]; exact hσ.1 v
    · rw [Equiv.Perm.coe_mul, ← image_image, hσ.2, hρS]
  · intro σ hσ
    simp only [respSet, mem_filter, mem_univ, true_and] at hσ ⊢
    refine ⟨fun v => ?_, ?_⟩
    · rw [Equiv.Perm.coe_mul, Function.comp_apply, hρc']; exact hσ.1 v
    · rw [Equiv.Perm.coe_mul, ← image_image, hσ.2, hρS']
  · intro σ _; simp
  · intro σ _; simp

/-- For a uniform class-respecting relabeling, the image of `B` is transitive with probability
`typeFrac`. -/
lemma avg_block {κ : Type*} [DecidableEq κ] (col lab : Fin n → κ) (σ0 : Equiv.Perm (Fin n))
    (hσ0 : Resp col lab σ0) (B : Finset (Fin n)) :
    (((respSet col lab).filter fun σ : Equiv.Perm (Fin n) => B.image σ ∈ transSets adj).card : ℚ) =
      (respSet col lab).card * typeFrac adj col lab B := by
  obtain ⟨c0, hc0⟩ : ∃ c, ((respSet col lab).filter fun σ : Equiv.Perm (Fin n) => B.image σ = B.image σ0).card = c :=
    ⟨_, rfl⟩
  have hσ0G : σ0 ∈ respSet col lab := mem_filter.2 ⟨mem_univ _, hσ0⟩
  have hmemTS : ∀ σ : Equiv.Perm (Fin n), σ ∈ respSet col lab → B.image σ ∈ typeSets col lab B :=
    fun σ hσ =>
    mem_filter.2 ⟨mem_univ _, sameProfile_image (mem_filter.1 hσ).2 B⟩
  have hfib : ∀ S ∈ typeSets col lab B,
      ((respSet col lab).filter fun σ : Equiv.Perm (Fin n) => B.image σ = S).card = c0 := by
    intro S hS
    rw [← hc0]
    apply card_fib_eq
    intro k
    rw [(mem_filter.1 hS).2 k, sameProfile_image hσ0 B k]
  have hG : (respSet col lab).card = (typeSets col lab B).card * c0 := calc
    (respSet col lab).card =
        ∑ S ∈ typeSets col lab B, ((respSet col lab).filter fun σ : Equiv.Perm (Fin n) => B.image σ = S).card :=
      card_eq_sum_card_fiberwise hmemTS
    _ = ∑ _S ∈ typeSets col lab B, c0 := sum_congr rfl hfib
    _ = (typeSets col lab B).card * c0 := by rw [sum_const, smul_eq_mul]
  have hGT : ((respSet col lab).filter fun σ : Equiv.Perm (Fin n) => B.image σ ∈ transSets adj).card =
      ((typeSets col lab B).filter fun S => S ∈ transSets adj).card * c0 := calc
    ((respSet col lab).filter fun σ : Equiv.Perm (Fin n) => B.image σ ∈ transSets adj).card =
        ∑ S ∈ (typeSets col lab B).filter fun S => S ∈ transSets adj,
          (((respSet col lab).filter fun σ : Equiv.Perm (Fin n) => B.image σ ∈ transSets adj).filter
            fun σ : Equiv.Perm (Fin n) => B.image σ = S).card :=
      card_eq_sum_card_fiberwise (fun σ hσ => by
        obtain ⟨hσG, hσT⟩ := mem_filter.1 hσ
        exact mem_filter.2 ⟨hmemTS σ hσG, hσT⟩)
    _ = ∑ _S ∈ (typeSets col lab B).filter fun S => S ∈ transSets adj, c0 := by
      refine sum_congr rfl fun S hS => ?_
      obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
      rw [← hfib S hS1]
      congr 1
      ext σ
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hS2⟩, h2⟩
    _ = ((typeSets col lab B).filter fun S => S ∈ transSets adj).card * c0 := by
      rw [sum_const, smul_eq_mul]
  have hTS : 0 < (typeSets col lab B).card := card_pos.2 ⟨_, hmemTS σ0 hσ0G⟩
  have : ((typeSets col lab B).card : ℚ) ≠ 0 := by exact_mod_cast hTS.ne'
  rw [hGT, hG, typeFrac]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

/-- **Theorem A, averaged over class-respecting relabelings.** Blocks `B i` (on labels) pairwise
share at most one label; every block `i ∉ Tri` carries a lower bound `m i` on the packing number of
all tournaments of its size. Let `lab` (on labels) and `col` (on vertices) be class maps with some
class-respecting relabeling. Then for some class-respecting `σ` the tournament has an arc-disjoint
TT3 packing inside the blocks `σ(B i)` of size at least
`⌈∑_{i ∉ Tri} m i + ∑_{i ∈ Tri} typeFrac (B i)⌉`.
With `Tri` the triangle blocks, `typeFrac (B i)` is the transitive fraction `f` of the type of
`B i`, so the bound is `⌈m + ∑_types w_type f_type⌉`. -/
theorem theoremP (hT : IsTournament adj) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → Finset (Fin n)) (hB : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (Tri : Finset ι) (m : ι → ℕ) (hm : ∀ i ∉ Tri, NuLB (B i).card (m i))
    {κ : Type*} [DecidableEq κ] (col lab : Fin n → κ)
    (hσ0 : ∃ σ0 : Equiv.Perm (Fin n), Resp col lab σ0) :
    ∃ σ : Equiv.Perm (Fin n), Resp col lab σ ∧ ∃ P, IsPacking adj P ∧
      (∀ t ∈ P, ∃ i, verts t ⊆ (B i).image σ) ∧
      ⌈(∑ i ∈ Triᶜ, (m i : ℚ)) + ∑ i ∈ Tri, typeFrac adj col lab (B i)⌉ ≤ (P.card : ℤ) := by
  obtain ⟨σ0, hσ0⟩ := hσ0
  have hGne : (respSet col lab).Nonempty := ⟨σ0, mem_filter.2 ⟨mem_univ _, hσ0⟩⟩
  have h1 : ∑ σ ∈ respSet col lab, (Tri.filter fun i => (B i).image (σ : Equiv.Perm (Fin n)) ∈ transSets adj).card =
      ∑ i ∈ Tri, ((respSet col lab).filter fun σ : Equiv.Perm (Fin n) => (B i).image σ ∈ transSets adj).card := by
    simp only [card_filter]
    exact sum_comm
  have hsum : ∑ _σ ∈ respSet col lab, (∑ i ∈ Tri, typeFrac adj col lab (B i)) ≤
      ∑ σ ∈ respSet col lab, ((Tri.filter fun i => (B i).image (σ : Equiv.Perm (Fin n)) ∈ transSets adj).card : ℚ) := by
    apply le_of_eq
    rw [← Nat.cast_sum, h1, Nat.cast_sum, sum_const, nsmul_eq_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [avg_block col lab σ0 hσ0 (B i)]
  obtain ⟨σ, hσG, hσ⟩ := exists_le_of_sum_le hGne hsum
  obtain ⟨P, hP, hPB, hPc⟩ := packing_of_perm hT B hB Tri m hm σ
  refine ⟨σ, (mem_filter.1 hσG).2, P, hP, hPB, Int.ceil_le.2 ?_⟩
  have hc : (∑ i ∈ Triᶜ, (m i : ℚ)) +
      ((Tri.filter fun i => (B i).image (σ : Equiv.Perm (Fin n)) ∈ transSets adj).card : ℚ) ≤ P.card := by
    exact_mod_cast hPc
  push_cast
  linarith

/-! ## Cyclic triples: the double count -/

/-- The cyclic (non-transitive) 3-sets. -/
def cycSets (adj : Fin n → Fin n → Prop) : Finset (Finset (Fin n)) :=
  (powersetCard 3 univ).filter fun S => S ∉ transSets adj

/-- `c_x`: the cyclic 3-sets through `x`. -/
def cycAt (adj : Fin n → Fin n → Prop) (x : Fin n) : Finset (Finset (Fin n)) :=
  (cycSets adj).filter fun S => x ∈ S

/-- `∑_x c_x = 3c`. -/
theorem sum_cycAt : ∑ x, (cycAt adj x).card = 3 * (cycSets adj).card := by
  simp only [cycAt, card_filter]
  rw [sum_comm]
  have : ∀ S ∈ cycSets adj, ∑ x : Fin n, (if x ∈ S then 1 else 0) = 3 := by
    intro S hS
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
    exact (mem_powersetCard.1 (mem_filter.1 hS).1).2
  rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]

lemma transSets_subset (hT : IsTournament adj) : transSets adj ⊆ powersetCard 3 univ := by
  intro S hS
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hS
  exact mem_powersetCard.2 ⟨subset_univ _, card_verts hT (mem_filter.1 ht).2⟩

/-- `c + t = C(n,3)`. -/
theorem card_cycSets (hT : IsTournament adj) :
    (cycSets adj).card + ttCount adj = n.choose 3 := by
  have e : ((powersetCard 3 (univ : Finset (Fin n))).filter fun S => S ∈ transSets adj).card +
      ((powersetCard 3 (univ : Finset (Fin n))).filter fun S => S ∉ transSets adj).card =
        (powersetCard 3 (univ : Finset (Fin n))).card := card_filter_add_card_filter_not _
  have e2 : (powersetCard 3 (univ : Finset (Fin n))).filter (fun S => S ∈ transSets adj) =
      transSets adj := by
    ext S; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => transSets_subset hT h
  rw [e2, card_transSets hT, card_powersetCard, card_univ, Fintype.card_fin] at e
  rw [cycSets]; omega

/-- A vertex with the most cyclic triples has `n c_x ≥ 3c`. -/
theorem three_mul_le_of_max {x : Fin n} (hx : ∀ z, (cycAt adj z).card ≤ (cycAt adj x).card) :
    3 * (cycSets adj).card ≤ n * (cycAt adj x).card := by
  rw [← sum_cycAt]
  calc ∑ z, (cycAt adj z).card ≤ ∑ _z : Fin n, (cycAt adj x).card := sum_le_sum fun z _ => hx z
    _ = n * (cycAt adj x).card := by simp

/-! ## Arc reversal -/

/-- The tournament with every arc reversed. -/
def rev (adj : Fin n → Fin n → Prop) : Fin n → Fin n → Prop := fun u v => adj v u

/-- Reverse an ordered triple. -/
def flip3 (t : Fin n × Fin n × Fin n) : Fin n × Fin n × Fin n := (t.2.2, t.2.1, t.1)

lemma IsTournament.rev (hT : IsTournament adj) : IsTournament (rev adj) :=
  ⟨fun u => hT.irrefl u, fun u v huv => hT.tour v u (Ne.symm huv)⟩

@[simp] lemma flip3_flip3 (t : Fin n × Fin n × Fin n) : flip3 (flip3 t) = t := rfl

lemma TT_rev (t : Fin n × Fin n × Fin n) : TT (rev adj) t ↔ TT adj (flip3 t) := by
  obtain ⟨a, b, c⟩ := t
  simp only [TT, rev, flip3]
  tauto

lemma verts_flip3 (t : Fin n × Fin n × Fin n) : verts (flip3 t) = verts t := by
  obtain ⟨a, b, c⟩ := t
  ext v; simp only [verts, flip3, mem_insert, mem_singleton]; tauto

lemma arcs_flip3 (t : Fin n × Fin n × Fin n) : arcs (flip3 t) = arcs t := by
  obtain ⟨a, b, c⟩ := t
  ext e
  simp only [arcs, flip3, mem_insert, mem_singleton]
  rw [Sym2.eq_swap (a := c) (b := b), Sym2.eq_swap (a := b) (b := a),
    Sym2.eq_swap (a := c) (b := a)]
  tauto

lemma transSets_rev : transSets (rev adj) = transSets adj := by
  ext S
  simp only [transSets, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨flip3 t, (TT_rev t).1 ht, verts_flip3 t⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨flip3 t, (TT_rev (flip3 t)).2 (by simpa using ht), verts_flip3 t⟩

lemma ttCount_rev (hT : IsTournament adj) : ttCount (rev adj) = ttCount adj := by
  rw [← card_transSets hT, ← card_transSets hT.rev, transSets_rev]

lemma cycSets_rev : cycSets (rev adj) = cycSets adj := by
  simp only [cycSets, transSets_rev]

lemma cycAt_rev (x : Fin n) : cycAt (rev adj) x = cycAt adj x := by
  simp only [cycAt, cycSets_rev]

lemma outdeg_rev (hT : IsTournament adj) (x : Fin n) :
    outdeg (rev adj) x + outdeg adj x + 1 = n := by
  have e : (((univ : Finset (Fin n)).erase x).filter fun w => adj x w).card +
      (((univ : Finset (Fin n)).erase x).filter fun w => ¬ adj x w).card =
        ((univ : Finset (Fin n)).erase x).card := card_filter_add_card_filter_not _
  have e1 : ((univ : Finset (Fin n)).erase x).filter (fun w => adj x w) =
      univ.filter fun w => adj x w := by
    ext w
    rw [mem_filter, mem_filter, mem_erase]
    simp only [mem_univ, and_true, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rintro rfl; exact hT.irrefl _ h, h⟩
  have e2 : ((univ : Finset (Fin n)).erase x).filter (fun w => ¬ adj x w) =
      univ.filter fun w => rev adj x w := by
    ext w
    rw [mem_filter, mem_filter, mem_erase]
    simp only [mem_univ, and_true, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact (hT.tour w x h1).2 h2
    · intro h; exact ⟨by rintro rfl; exact hT.irrefl _ h, hT.asymm h⟩
  rw [e1, e2, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at e
  have : 0 < n := Fin.pos x
  simp only [outdeg]; omega

/-- A packing of the reversed tournament gives one of the same size in the original. -/
lemma packing_of_rev {P : Finset (Fin n × Fin n × Fin n)} (hP : IsPacking (rev adj) P) :
    IsPacking adj (P.image flip3) ∧ (P.image flip3).card = P.card := by
  have hinj : Function.Injective (flip3 (n := n)) := fun s t h => by
    simpa using congrArg flip3 h
  refine ⟨⟨?_, ?_⟩, card_image_of_injective _ hinj⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ht
    exact (TT_rev u).1 (hP.1 u hu)
  · intro t ht u hu htu
    obtain ⟨t', ht', rfl⟩ := mem_image.1 (mem_coe.1 ht)
    obtain ⟨u', hu', rfl⟩ := mem_image.1 (mem_coe.1 hu)
    have hne : t' ≠ u' := fun e => htu (e ▸ rfl)
    show Disjoint (arcs (flip3 t')) (arcs (flip3 u'))
    rw [arcs_flip3, arcs_flip3]
    exact hP.2 (mem_coe.2 ht') (mem_coe.2 hu') hne

end Tuza32

end
