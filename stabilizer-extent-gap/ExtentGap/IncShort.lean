module
public import ExtentGap.IncLabels

noncomputable section
@[expose] public section
open Classical Finset Module
namespace ExtentGap.Inc
variable {ι : Type} {p : ℕ}

private theorem insert_pair (e : (Fin p ⊕ Fin p) ↪ ι) (R : ι → ι → Prop)
    (he : ∀ k, R (e (.inl k)) (e (.inr k)))
    {i j : ι} (hne : i ≠ j) (hij : R i j)
    (hi : ∀ t, i ≠ e t) (hj : ∀ t, j ≠ e t) :
    ∃ g : (Fin (p+1) ⊕ Fin (p+1)) ↪ ι, ∀ k, R (g (.inl k)) (g (.inr k)) := by
  let f : Fin (p+1) ⊕ Fin (p+1) → ι :=
    Sum.elim (Fin.cons i (fun k => e (.inl k))) (Fin.cons j (fun k => e (.inr k)))
  have inj : Function.Injective f := by
    rintro (a|a) (b|b) <;> cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp [f,hne,hne.symm,hi,hj,fun t => (hi t).symm,fun t => (hj t).symm]
  refine ⟨⟨f,inj⟩,?_⟩
  intro k
  cases k using Fin.cases
  · exact hij
  · exact he _

variable [Fintype ι]

/-- Outside the endpoints of a maximal disjoint family there are no more pairs. -/
theorem erase_pairs (R : ι → ι → Prop)
    (h : ¬ ∃ e : (Fin p ⊕ Fin p) ↪ ι, ∀ k, R (e (.inl k)) (e (.inr k))) :
    ∃ I : Finset ι, I.card < 2*p ∧ ∀ i ∉ I, ∀ j ∉ I, i ≠ j → ¬ R i j := by
  induction p with
  | zero =>
    exact False.elim (h ⟨⟨Sum.elim Fin.elim0 Fin.elim0,by rintro (i|i) <;> exact i.elim0⟩,fun i => i.elim0⟩)
  | succ p ih =>
    by_cases hp : ∃ e : (Fin p ⊕ Fin p) ↪ ι, ∀ k, R (e (.inl k)) (e (.inr k))
    · obtain ⟨e,he⟩ := hp
      refine ⟨univ.map e,by simp; omega,?_⟩
      intro i hi j hj hne hij
      exact h (insert_pair e R he hne hij
        (fun t ht => hi (mem_map.mpr ⟨t,mem_univ _,ht.symm⟩))
        (fun t ht => hj (mem_map.mpr ⟨t,mem_univ _,ht.symm⟩)))
    · obtain ⟨I,hi,hI⟩ := ih hp
      exact ⟨I,by omega,hI⟩

/-- At most one zero label remains after erasing pairs. -/
theorem good_labels (L : BCode ι)
    (h : ¬ ∃ e : (Fin p ⊕ Fin p) ↪ ι, ∀ k, ∀ l ∈ L, l (e (.inl k)) = l (e (.inr k))) :
    ∃ I : Finset ι, I.card ≤ 2*p ∧ (∀ i ∉ I, ∃ l ∈ L, l i = 1) ∧
      ∀ i ∉ I, ∀ j ∉ I, i ≠ j → ∃ l ∈ L, l i = 0 ∧ l j = 1 := by
  obtain ⟨J,hJ,hd⟩ := erase_pairs (fun i j => ∀ l ∈ L, l i = l j) h
  let Z := univ.filter (fun i => i ∉ J ∧ ∀ l ∈ L, l i = 0)
  have hz : Z.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hzi⟩ := (mem_filter.mp hi).2
    obtain ⟨hj,hzj⟩ := (mem_filter.mp hj).2
    by_contra hne
    exact hd _ hi _ hj hne (fun l hl => (hzi l hl).trans (hzj l hl).symm)
  have hn (i) (hi : i ∉ J ∪ Z) : ∃ l ∈ L, l i = 1 := by
    by_contra! hno
    exact hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
      fun h => hi (mem_union_left _ h), fun l hl => (two_values _).resolve_right (hno l hl)⟩))
  refine ⟨J ∪ Z, (card_union_le J Z).trans (by omega),hn,?_⟩
  intro i hi j hj hne
  exact separate (hn j hj) (hd _ (fun h => hi (mem_union_left _ h))
    _ (fun h => hj (mem_union_left _ h)) hne)

theorem shorten (A L : BCode ι)
    (h : ¬ ∃ e : (Fin p ⊕ Fin p) ↪ ι, ∀ k, ∀ l ∈ L, l (e (.inl k)) = l (e (.inr k))) :
    ∃ B ≤ A, dim A ≤ dim B + 2*p ∧
      (∀ i, (∃ x ∈ B, x i ≠ 0) → ∃ l ∈ L, l i = 1) ∧
      ∀ i j, i ≠ j → (∃ x ∈ B, x i ≠ 0) → (∃ x ∈ B, x j ≠ 0) →
        ∃ l ∈ L, l i = 0 ∧ l j = 1 := by
  obtain ⟨I,hI,hn,hs⟩ := good_labels L h
  let B := A ⊓ (project I).ker
  have hh (i) : (∃ x ∈ B, x i ≠ 0) → i ∉ I := by
    rintro ⟨x,hx,hz⟩ hi
    exact hz (congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,hi⟩)
  exact ⟨B,inf_le_left,(shorten_dim A I).trans (Nat.add_le_add_left hI _),
    fun i hi => hn i (hh i hi),fun i j hne hi hj => hs i (hh i hi) j (hh j hj) hne⟩

end ExtentGap.Inc
