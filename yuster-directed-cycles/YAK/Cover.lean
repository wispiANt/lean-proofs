module

public import YAK.Layer
public import YAK.Cluster
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! # Covers are large

Fix a cover `U` of the digraph. A vertex is live if a path with `k - 3` arcs outside `U` starts there
in its cluster. For `k ≥ 4` and `R ≥ 6`, a surviving forward path ending at a live vertex forces
its closing arc into `U` if it has three steps or has two steps including a type `H` step.
The clique lemma handles the clusters and `layer_bound` the layers. -/

namespace YusterAllK

open Finset
open scoped Classical

/-- A closed sequence of `k` distinct vertices whose arcs, except for the last one, avoid a cover. -/
lemma cover_walk {V : Type*} {D : Digraph V} {U : Finset (V × V)} {k : ℕ} (hk : 1 ≤ k)
    (hU : IsCover k D U) (f : ℕ → V) (hf : ∀ i < k, ∀ j < k, f i = f j → i = j)
    (hadj : ∀ i, i + 1 < k → D.Adj (f i) (f (i + 1))) (hlast : D.Adj (f (k - 1)) (f 0))
    (hn : ∀ i, i + 1 < k → (f i, f (i + 1)) ∉ U) : (f (k - 1), f 0) ∈ U := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hrot : ∀ i : Fin (m + 1), (i.val < m ∧ (finRotate (m + 1) i).val = i.val + 1) ∨
      (i.val = m ∧ (finRotate (m + 1) i).val = 0) := by
    intro i
    by_cases h : i = Fin.last m
    · right; subst h; simp
    · exact Or.inl ⟨Fin.val_lt_last h, coe_finRotate_of_ne_last h⟩
  obtain ⟨i, hi⟩ := hU (fun i => f i.val) ⟨fun i j h => Fin.ext (hf _ i.2 _ j.2 h), fun i => by
    rcases hrot i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · show D.Adj (f i.val) (f (finRotate (m + 1) i).val)
      rw [h2]; exact hadj _ (by omega)
    · show D.Adj (f i.val) (f (finRotate (m + 1) i).val)
      rw [h1, h2]; exact hlast⟩
  have hi' : (f i.val, f (finRotate (m + 1) i).val) ∈ U := hi
  rcases hrot i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2] at hi'; exact absurd hi' (hn _ (by omega))
  · rw [h1, h2] at hi'; exact hi'

lemma sum_card_le {ι α β : Type*} [Fintype ι] (T : Finset β) (g : β → ι) (A : ι → Finset α)
    (φ : ι → α → β) (h : ∀ i, ∀ a ∈ A i, φ i a ∈ T ∧ g (φ i a) = i)
    (hinj : ∀ i, Set.InjOn (φ i) (A i)) : ∑ i, #(A i) ≤ #T := by
  rw [card_eq_sum_card_fiberwise (f := g) (t := univ) fun _ _ => mem_univ _]
  exact sum_le_sum fun i _ => card_le_card_of_injOn (φ i)
    (fun a ha => mem_filter.2 (h i a ha)) (hinj i)

namespace Host

variable {R : ℕ} {ε : ℝ} {H : Host R ε} {s k : ℕ}

/-- Arcs outside `U` in the cluster of `x`. -/
def Rel (U : Finset ((H.X × Fin s) × (H.X × Fin s))) (x : H.X) (i j : Fin s) : Prop :=
  i ≠ j ∧ ((x, i), (x, j)) ∉ U

/-- Host arcs in layer `j`, outside `U`, between live vertices. -/
noncomputable def liveArcs (U : Finset ((H.X × Fin s) × (H.X × Fin s))) (k : ℕ) (j : Fin s) :
    Finset (H.X × H.X) :=
  univ.filter fun e => H.Step (e.2 - e.1) ∧ ((e.1, j), (e.2, j)) ∉ U ∧
    Live (Rel U e.1) (k - 3) j ∧ Live (Rel U e.2) (k - 3) j

/-- A fixed path outside `U` in the cluster of `x`, for every live vertex. -/
noncomputable def pth (U : Finset ((H.X × Fin s) × (H.X × Fin s))) (k : ℕ) (x : H.X) (j : Fin s) :
    ℕ → Fin s :=
  if h : Live (Rel U x) (k - 3) j then h.choose else fun _ => j

lemma pth_spec {U : Finset ((H.X × Fin s) × (H.X × Fin s))} {x : H.X} {j : Fin s}
    (h : Live (Rel U x) (k - 3) j) : PathFrom (Rel U x) (k - 3) j (pth U k x j) := by
  rw [pth, dite_eq_left h]
  exact h.choose_spec

variable {U : Finset ((H.X × Fin s) × (H.X × Fin s))}

/-- A path outside `U` that goes on inside a cluster has its closing arc in `U`. -/
lemma closing (hU : IsCover k (H.digraph s) U) {i : ℕ} (hi : i + 1 ≤ k)
    (hi2 : 2 ≤ i) (b : ℕ → H.X) (j : Fin s) (hb : ∀ a ≤ i, ∀ a' ≤ i, b a = b a' → a = a')
    (hstep : ∀ a < i, H.Step (b (a + 1) - b a) ∧ ((b a, j), (b (a + 1), j)) ∉ U)
    (hz : H.Sum2 (b i - b 0) ∨ H.Sum3 (b i - b 0)) (hlive : Live (Rel U (b i)) (k - 3) j) :
    ((b i, pth U k (b i) j (k - 1 - i)), (b 0, j)) ∈ U := by
  obtain ⟨p0, p1, p2⟩ := pth_spec hlive
  generalize pth U k (b i) j = p at *
  let f : ℕ → H.X × Fin s := fun a => if a ≤ i then (b a, j) else (b i, p (a - i))
  have fl : ∀ a ≤ i, f a = (b a, j) := fun a h => by simp only [f, h, ite_true]
  have fr : ∀ a, i ≤ a → f a = (b i, p (a - i)) := fun a h => by
    rcases h.eq_or_lt with rfl | h
    · rw [fl _ le_rfl, Nat.sub_self, p0]
    · simp only [f, not_le.2 h, ite_false]
  have h := cover_walk (by omega : 1 ≤ k) hU f ?_ ?_ ?_ ?_
  · rwa [fr (k - 1) (by omega), fl 0 (by omega)] at h
  · intro a ha a' ha' h
    rcases le_total a i with q | q <;> rcases le_total a' i with q' | q'
    · rw [fl a q, fl a' q'] at h
      exact hb a q a' q' (Prod.mk.inj h).1
    · rw [fl a q, fr a' q'] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have := hb a q i le_rfl h1
      rw [← p0] at h2
      have := p1 0 (by omega) (a' - i) (by omega) h2
      omega
    · rw [fr a q, fl a' q'] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have := hb i le_rfl a' q' h1
      rw [← p0] at h2
      have := p1 (a - i) (by omega) 0 (by omega) h2
      omega
    · rw [fr a q, fr a' q'] at h
      have := p1 (a - i) (by omega) (a' - i) (by omega) (Prod.mk.inj h).2
      omega
  · intro a ha
    rcases lt_or_ge a i with q | q
    · rw [fl a q.le, fl (a + 1) q]
      exact Or.inr (Or.inl ⟨rfl, (hstep a q).1⟩)
    · rw [fr a q, fr (a + 1) (by omega), show a + 1 - i = a - i + 1 by omega]
      exact Or.inl ⟨rfl, (p2 (a - i) (by omega)).1⟩
  · rw [fr (k - 1) (by omega), fl 0 (by omega)]
    exact Or.inr (Or.inr hz)
  · intro a ha
    rcases lt_or_ge a i with q | q
    · rw [fl a q.le, fl (a + 1) q]
      exact (hstep a q).2
    · rw [fr a q, fr (a + 1) (by omega), show a + 1 - i = a - i + 1 by omega]
      exact (p2 (a - i) (by omega)).2

lemma mem_liveArcs {j : Fin s} {a b : H.X} (h : (a, b) ∈ liveArcs U k j) :
    H.Step (b - a) ∧ ((a, j), (b, j)) ∉ U ∧ Live (Rel U b) (k - 3) j := by
  obtain ⟨h1, h2, _, h3⟩ := (mem_filter.1 h).2
  exact ⟨h1, h2, h3⟩

lemma closing3 (hR : 6 ≤ R) (hk : 4 ≤ k) (hU : IsCover k (H.digraph s) U) {j : Fin s}
    {p : H.X × H.X} (hp : p ∈ H.ends3 (liveArcs U k j)) :
    ((p.2, pth U k p.2 j (k - 4)), (p.1, j)) ∈ U ∧ H.Sum3 (p.2 - p.1) := by
  obtain ⟨a, b, h1, h2, h3⟩ := (mem_filter.1 hp).2
  obtain ⟨x, y⟩ := p
  obtain ⟨s1, u1, -⟩ := mem_liveArcs h1
  obtain ⟨s2, u2, -⟩ := mem_liveArcs h2
  obtain ⟨s3, u3, l3⟩ := mem_liveArcs h3
  simp only at s1 s2 s3 u1 u2 u3 l3 ⊢
  have hz : H.Sum3 (y - x) := ⟨_, _, _, s1, s2, s3, by abel⟩
  refine ⟨?_, hz⟩
  have n1 : a ≠ x := sub_ne_zero.1 (step_ne hR s1)
  have n2 : b ≠ a := sub_ne_zero.1 (step_ne hR s2)
  have n3 : y ≠ b := sub_ne_zero.1 (step_ne hR s3)
  have n4 : b ≠ x := sub_ne_zero.1 (by have := step2_ne hR s1 s2; rwa [sub_add_sub_cancel'] at this)
  have n5 : y ≠ a := sub_ne_zero.1 (by have := step2_ne hR s2 s3; rwa [sub_add_sub_cancel'] at this)
  have n6 : y ≠ x := sub_ne_zero.1 (sum3_ne hR hz)
  let f : ℕ → H.X := fun i => if i = 0 then x else if i = 1 then a else if i = 2 then b else y
  have := closing (i := 3) hU (by omega) (by omega) f j ?_ ?_ (Or.inr (by simpa [f] using hz))
    (by simpa [f] using l3)
  · rw [show k - 1 - 3 = k - 4 by omega] at this
    simpa [f] using this
  · intro i hi i' hi' h
    interval_cases i <;> interval_cases i' <;>
      simp [f, n1, n2, n3, n4, n5, n6, n1.symm, n2.symm, n3.symm, n4.symm, n5.symm, n6.symm] at h ⊢
  · intro i hi
    interval_cases i
    · simpa [f] using ⟨s1, u1⟩
    · simpa [f] using ⟨s2, u2⟩
    · simpa [f] using ⟨s3, u3⟩

lemma closing2 (hR : 6 ≤ R) (hk : 4 ≤ k) (hU : IsCover k (H.digraph s) U) {j : Fin s}
    {p : H.X × H.X} (hp : p ∈ H.ends2 (liveArcs U k j)) :
    ((p.2, pth U k p.2 j (k - 3)), (p.1, j)) ∈ U ∧ H.Sum2 (p.2 - p.1) := by
  obtain ⟨a, h1, h2, h3⟩ := (mem_filter.1 hp).2
  obtain ⟨x, y⟩ := p
  obtain ⟨s1, u1, -⟩ := mem_liveArcs h1
  obtain ⟨s2, u2, l2⟩ := mem_liveArcs h2
  simp only at s1 s2 u1 u2 l2 h3 ⊢
  have hz : H.Sum2 (y - x) := ⟨_, _, s1, s2, h3, by abel⟩
  refine ⟨?_, hz⟩
  have n1 : a ≠ x := sub_ne_zero.1 (step_ne hR s1)
  have n2 : y ≠ a := sub_ne_zero.1 (step_ne hR s2)
  have n3 : y ≠ x := sub_ne_zero.1 (sum2_ne hR hz)
  let f : ℕ → H.X := fun i => if i = 0 then x else if i = 1 then a else y
  have := closing (i := 2) hU (by omega) (by omega) f j ?_ ?_ (Or.inl (by simpa [f] using hz))
    (by simpa [f] using l2)
  · rw [show k - 1 - 2 = k - 3 by omega] at this
    simpa [f] using this
  · intro i hi i' hi' h
    interval_cases i <;> interval_cases i' <;>
      simp [f, n1, n2, n3, n1.symm, n2.symm, n3.symm] at h ⊢
  · intro i hi
    interval_cases i
    · simpa [f] using ⟨s1, u1⟩
    · simpa [f] using ⟨s2, u2⟩

/-- No directed `k`-cycle outside `U` in a cluster. -/
lemma noCycle (hk : 1 ≤ k) (hU : IsCover k (H.digraph s) U) (x : H.X) : NoCycle (Rel U x) k := by
  intro f h1 h2 h3
  refine h3.2 (cover_walk hk hU (fun i => (x, f i)) (fun i hi j hj h => h1 i hi j hj
    (Prod.mk.inj h).2) (fun i hi => Or.inl ⟨rfl, (h2 i hi).1⟩) (Or.inl ⟨rfl, h3.1⟩)
    fun i hi => (h2 i hi).2)

/-! ## Counting -/

variable (H) in
/-- All generators. -/
noncomputable def gens' : Finset H.X := univ.filter H.Step

lemma card_gens' (hR : 6 ≤ R) : #(H.gens') = 3 * H.d := by
  have h : H.gens' = H.Gen 0 ∪ H.Gen 1 := by
    ext g; simp [gens', Step]
  have hd : Disjoint (H.Gen 0) (H.Gen 1) := disjoint_left.2 fun g h0 h1 => by
    have := H.balanced {(0, g)} {(1, g)} (by simpa using h0) (by simpa using h1)
      (by simp only [Multiset.card_singleton]; omega) (by simp)
    simp at this
  rw [h, card_union_of_disjoint hd, H.card_gen, H.card_gen]
  simp only [Fin.val_zero, Fin.val_one]
  ring

lemma card_arcs (hR : 6 ≤ R) : #(univ.filter fun e : H.X × H.X => H.Step (e.2 - e.1)) =
    Fintype.card H.X * (3 * H.d) := by
  rw [← card_gens' hR, ← card_univ, ← card_product]
  refine card_bij' (fun e _ => (e.1, e.2 - e.1)) (fun z _ => (z.1, z.1 + z.2)) ?_ ?_ ?_ ?_
  · intro e he
    exact mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2⟩⟩
  · intro z hz
    exact mem_filter.2 ⟨mem_univ _, by simpa using (mem_filter.1 (mem_product.1 hz).2).2⟩
  · intro e _; simp
  · intro z _; simp

lemma card_arcs_from (hR : 6 ≤ R) (P : Finset H.X) :
    #(univ.filter fun e : H.X × H.X => H.Step (e.2 - e.1) ∧ e.1 ∈ P) ≤ #P * (3 * H.d) := by
  rw [← card_gens' hR, ← card_product]
  refine card_le_card_of_injOn (fun e => (e.1, e.2 - e.1)) (fun e he => ?_) ?_
  · obtain ⟨_, h1, h2⟩ := mem_filter.1 he
    exact mem_product.2 ⟨h2, mem_filter.2 ⟨mem_univ _, h1⟩⟩
  · intro e _ e' _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h1] at h2
    exact Prod.ext h1 (sub_left_injective h2)

lemma card_arcs_to (hR : 6 ≤ R) (P : Finset H.X) :
    #(univ.filter fun e : H.X × H.X => H.Step (e.2 - e.1) ∧ e.2 ∈ P) ≤ #P * (3 * H.d) := by
  rw [← card_gens' hR, ← card_product]
  refine card_le_card_of_injOn (fun e => (e.2, e.2 - e.1)) (fun e he => ?_) ?_
  · obtain ⟨_, h1, h2⟩ := mem_filter.1 he
    exact mem_product.2 ⟨h2, mem_filter.2 ⟨mem_univ _, h1⟩⟩
  · intro e _ e' _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h1] at h2
    exact Prod.ext (sub_right_injective h2) h1

/-- One layer: all host arcs. -/
lemma layer_count (hR : 6 ≤ R) (j : Fin s) : Fintype.card H.X * (3 * H.d) ≤
    #(univ.filter fun e : H.X × H.X => H.Step (e.2 - e.1) ∧ ((e.1, j), (e.2, j)) ∈ U) +
      #(liveArcs U k j) + 6 * H.d * #(univ.filter fun x => ¬ Live (Rel U x) (k - 3) j) := by
  set P := univ.filter fun x => ¬ Live (Rel U x) (k - 3) j with hP
  have hsub : (univ.filter fun e : H.X × H.X => H.Step (e.2 - e.1)) ⊆
      ((univ.filter fun e : H.X × H.X => H.Step (e.2 - e.1) ∧ ((e.1, j), (e.2, j)) ∈ U) ∪
        liveArcs U k j) ∪ ((univ.filter fun e : H.X × H.X => H.Step (e.2 - e.1) ∧ e.1 ∈ P) ∪
          univ.filter fun e : H.X × H.X => H.Step (e.2 - e.1) ∧ e.2 ∈ P) := by
    intro e he
    have h1 := (mem_filter.1 he).2
    simp only [mem_union, mem_filter, mem_univ, true_and, h1, liveArcs, hP]
    tauto
  rw [← card_arcs hR]
  have h1 := card_le_card hsub
  have h2 := card_union_le ((univ.filter fun e : H.X × H.X => H.Step (e.2 - e.1) ∧
    ((e.1, j), (e.2, j)) ∈ U) ∪ liveArcs U k j) ((univ.filter fun e : H.X × H.X =>
      H.Step (e.2 - e.1) ∧ e.1 ∈ P) ∪ univ.filter fun e : H.X × H.X => H.Step (e.2 - e.1) ∧ e.2 ∈ P)
  have h3 := card_union_le (univ.filter fun e : H.X × H.X => H.Step (e.2 - e.1) ∧
    ((e.1, j), (e.2, j)) ∈ U) (liveArcs U k j)
  have h4 := card_union_le (univ.filter fun e : H.X × H.X => H.Step (e.2 - e.1) ∧ e.1 ∈ P)
    (univ.filter fun e : H.X × H.X => H.Step (e.2 - e.1) ∧ e.2 ∈ P)
  have h5 := card_arcs_from hR P
  have h6 := card_arcs_to hR P
  have h7 : 6 * H.d * #P = #P * (3 * H.d) + #P * (3 * H.d) := by ring
  omega

/-- One cluster: all arcs. -/
lemma cluster_count (x : H.X) : s * (s - 1) ≤
    #(univ.filter fun e : Fin s × Fin s => e.1 ≠ e.2 ∧ ((x, e.1), (x, e.2)) ∈ U) +
      #(univ.filter fun e : Fin s × Fin s => Rel U x e.1 e.2) := by
  have h : #((univ : Finset (Fin s)).offDiag) = s * (s - 1) := by
    rw [offDiag_card, card_univ, Fintype.card_fin, Nat.mul_sub, mul_one]
  rw [← h]
  refine (card_le_card fun e he => ?_).trans (card_union_le _ _)
  have h1 := (mem_offDiag.1 he).2.2
  by_cases h2 : ((x, e.1), (x, e.2)) ∈ U
  · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, h2⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1, h2⟩)

/-- Arcs of different kinds in the cover are different. -/
lemma cover_split (hR : 6 ≤ R) (hk : 4 ≤ k) (hU : IsCover k (H.digraph s) U) :
    ∑ x : H.X, #(univ.filter fun e : Fin s × Fin s => e.1 ≠ e.2 ∧ ((x, e.1), (x, e.2)) ∈ U) +
      ∑ j : Fin s, #(univ.filter fun e : H.X × H.X => H.Step (e.2 - e.1) ∧
        ((e.1, j), (e.2, j)) ∈ U) +
      ∑ j : Fin s, #(H.ends2 (liveArcs U k j)) + ∑ j : Fin s, #(H.ends3 (liveArcs U k j)) ≤ #U := by
  let UL := U.filter fun e => e.1.1 = e.2.1
  let UM := U.filter fun e => H.Step (e.2.1 - e.1.1)
  let U2 := U.filter fun e => H.Sum2 (e.1.1 - e.2.1)
  let U3 := U.filter fun e => H.Sum3 (e.1.1 - e.2.1)
  have h1 : ∑ x : H.X, #(univ.filter fun e : Fin s × Fin s => e.1 ≠ e.2 ∧
      ((x, e.1), (x, e.2)) ∈ U) ≤ #UL := by
    refine sum_card_le UL (fun e => e.1.1) _ (fun x e => ((x, e.1), (x, e.2))) ?_ ?_
    · intro x e he
      exact ⟨mem_filter.2 ⟨(mem_filter.1 he).2.2, rfl⟩, rfl⟩
    · intro x e _ e' _ h
      simp only [Prod.mk.injEq, true_and] at h
      exact Prod.ext h.1 h.2
  have h2 : ∑ j : Fin s, #(univ.filter fun e : H.X × H.X => H.Step (e.2 - e.1) ∧
      ((e.1, j), (e.2, j)) ∈ U) ≤ #UM := by
    refine sum_card_le UM (fun e => e.1.2) _ (fun j e => ((e.1, j), (e.2, j))) ?_ ?_
    · intro x e he
      exact ⟨mem_filter.2 ⟨(mem_filter.1 he).2.2, (mem_filter.1 he).2.1⟩, rfl⟩
    · intro x e _ e' _ h
      simp only [Prod.mk.injEq, and_true] at h
      exact Prod.ext h.1 h.2
  have h3 : ∑ j : Fin s, #(H.ends2 (liveArcs U k j)) ≤ #U2 := by
    refine sum_card_le U2 (fun e => e.2.2) _
      (fun j p => ((p.2, pth U k p.2 j (k - 3)), (p.1, j))) ?_ ?_
    · intro x e he
      exact ⟨mem_filter.2 (closing2 hR hk hU he), rfl⟩
    · intro x e _ e' _ h
      simp only [Prod.mk.injEq, and_true] at h
      exact Prod.ext h.2 h.1.1
  have h4 : ∑ j : Fin s, #(H.ends3 (liveArcs U k j)) ≤ #U3 := by
    refine sum_card_le U3 (fun e => e.2.2) _
      (fun j p => ((p.2, pth U k p.2 j (k - 4)), (p.1, j))) ?_ ?_
    · intro x e he
      exact ⟨mem_filter.2 (closing3 hR hk hU he), rfl⟩
    · intro x e _ e' _ h
      simp only [Prod.mk.injEq, and_true] at h
      exact Prod.ext h.2 h.1.1
  have d1 : Disjoint UL UM := disjoint_left.2 fun e a b =>
    step_ne hR (mem_filter.1 b).2 (sub_eq_zero.2 (mem_filter.1 a).2.symm)
  have d2 : Disjoint (UL ∪ UM) U2 := disjoint_left.2 fun e a b => by
    have b := (mem_filter.1 b).2
    rcases mem_union.1 a with a | a
    · exact sum2_ne hR b (sub_eq_zero.2 (mem_filter.1 a).2)
    · exact step_sum2 hR (mem_filter.1 a).2 (by rwa [neg_sub])
  have d3 : Disjoint (UL ∪ UM ∪ U2) U3 := disjoint_left.2 fun e a b => by
    have b := (mem_filter.1 b).2
    rcases mem_union.1 a with a | a
    · rcases mem_union.1 a with a | a
      · exact sum3_ne hR b (sub_eq_zero.2 (mem_filter.1 a).2)
      · exact step_sum3 hR (mem_filter.1 a).2 (by rwa [neg_sub])
    · exact sum2_sum3 hR (mem_filter.1 a).2 b
  have h5 : #(UL ∪ UM ∪ U2 ∪ U3) ≤ #U := card_le_card (union_subset (union_subset (union_subset
    (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)) (filter_subset _ _))
  rw [card_union_of_disjoint d3, card_union_of_disjoint d2, card_union_of_disjoint d1] at h5
  omega

/-- The cover bound. -/
theorem cover_bound (hR : 6 ≤ R) (hk : 4 ≤ k) (hU : IsCover k (H.digraph s) U) :
    (Fintype.card H.X : ℝ) * (s * (s - 1) - s ^ 2 / 2 - k * s - 18 * k * H.d ^ 2) +
      s * (Fintype.card H.X * (3 * H.d - H.K - 4 / 5 * H.d - 4 * ε * H.d)) ≤ #U := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let db : H.X → Fin s → ℕ := fun x j => if ¬ Live (Rel U x) (k - 3) j then 1 else 0
  have hx : ∀ x : H.X, (s * (s - 1) - s ^ 2 / 2 - k * s - 18 * k * H.d ^ 2 : ℝ) +
      6 * H.d * ∑ j, (db x j : ℝ) ≤
      #(univ.filter fun e : Fin s × Fin s => e.1 ≠ e.2 ∧ ((x, e.1), (x, e.2)) ∈ U) := by
    intro x
    have a1 := cluster_count (U := U) x
    have a2 := cluster_bound hk (fun v (h : Rel U x v v) => h.1 rfl) (noCycle (by omega) hU x)
    have a3 : #(univ.filter fun j => ¬ Live (Rel U x) (k - 3) j) = ∑ j, db x j := card_filter _ _
    rw [a3, Fintype.card_fin] at a2
    have b1 : ((s * (s - 1) : ℕ) : ℝ) = s * (s - 1) := by
      rcases s.eq_zero_or_pos with rfl | h
      · simp
      · rw [Nat.cast_mul, Nat.cast_sub h, Nat.cast_one]
    have b2 : (s * (s - 1) : ℝ) ≤
        #(univ.filter fun e : Fin s × Fin s => e.1 ≠ e.2 ∧ ((x, e.1), (x, e.2)) ∈ U) +
        #(univ.filter fun e : Fin s × Fin s => Rel U x e.1 e.2) := by
      rw [← b1]; exact_mod_cast a1
    have b3 : 2 * (k : ℝ) * #(univ.filter fun e : Fin s × Fin s => Rel U x e.1 e.2) +
        (∑ j, (db x j : ℝ)) ^ 2 ≤ k * s ^ 2 + 2 * k ^ 2 * s := by exact_mod_cast a2
    generalize (#(univ.filter fun e : Fin s × Fin s => Rel U x e.1 e.2) : ℝ) = r at *
    generalize ∑ j, (db x j : ℝ) = b at *
    have b4 : r ≤ s ^ 2 / 2 + k * s + 18 * k * H.d ^ 2 - 6 * H.d * b := by
      refine le_of_mul_le_mul_left ?_ (mul_pos two_pos hk0)
      nlinarith [sq_nonneg (b - 6 * H.d * k)]
    linarith
  have hj : ∀ j : Fin s, (Fintype.card H.X * (3 * H.d - H.K - 4 / 5 * H.d - 4 * ε * H.d) : ℝ) ≤
      #(univ.filter fun e : H.X × H.X => H.Step (e.2 - e.1) ∧ ((e.1, j), (e.2, j)) ∈ U) +
        #(H.ends2 (liveArcs U k j)) + #(H.ends3 (liveArcs U k j)) +
        6 * H.d * ∑ x, (db x j : ℝ) := by
    intro j
    have a1 := layer_count (U := U) (k := k) hR j
    have a2 := layer_bound (H := H) (E := liveArcs U k j) fun e he => (mem_filter.1 he).2.1
    have a3 : #(univ.filter fun x => ¬ Live (Rel U x) (k - 3) j) = ∑ x, db x j := card_filter _ _
    rw [a3] at a1
    have b1 : (Fintype.card H.X * (3 * H.d) : ℝ) ≤
        #(univ.filter fun e : H.X × H.X => H.Step (e.2 - e.1) ∧ ((e.1, j), (e.2, j)) ∈ U) +
        #(liveArcs U k j) + 6 * H.d * ∑ x, (db x j : ℝ) := by exact_mod_cast a1
    linarith
  have s1 := sum_le_sum fun x (_ : x ∈ univ) => hx x
  have s2 := sum_le_sum fun j (_ : j ∈ univ) => hj j
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at s1
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, ← mul_sum, sum_comm] at s2
  have h := cover_split hR hk hU
  have h' : (∑ x : H.X, (#(univ.filter fun e : Fin s × Fin s => e.1 ≠ e.2 ∧
      ((x, e.1), (x, e.2)) ∈ U) : ℝ)) +
      ∑ j : Fin s, (#(univ.filter fun e : H.X × H.X => H.Step (e.2 - e.1) ∧
        ((e.1, j), (e.2, j)) ∈ U) : ℝ) +
      ∑ j : Fin s, (#(H.ends2 (liveArcs U k j)) : ℝ) +
      ∑ j : Fin s, (#(H.ends3 (liveArcs U k j)) : ℝ) ≤ #U := by exact_mod_cast h
  linarith

end Host

end YusterAllK
