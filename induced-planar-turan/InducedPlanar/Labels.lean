module

public import InducedPlanar.Decode

@[expose] public section

open SimpleGraph List Replay
namespace PlanarTuran

variable {V : Type} {G : SimpleGraph V} {x y : V} {n g v : ℕ} {p : ℕ → V}

/-- Old labels other than v stay fixed. The contracted pair occupies v,n. -/
structure Labels (G : SimpleGraph V) (x y : V) (n g v : ℕ) (p : ℕ → V) : Prop where
  lt : v < n
  at_v : p v = x
  at_n : p n = y
  inj : ∀ i ≤ n, ∀ j ≤ n, p i = p j → i = j
  other : ∀ i < n, i ≠ v → ∀ j < n, j ≠ v →
    (G.Adj (p i) (p j) ↔ (row g i).testBit j = true)
  merged : ∀ i < n, i ≠ v →
    ((row g v).testBit i = true ↔ G.Adj x (p i) ∨ G.Adj y (p i))

theorem labels_exist (e : G.Adj x y) (hr : Represents (G.map (merge e)) n g) :
    ∃ v p, Labels G x y n g v p := by
  classical
  obtain ⟨f,hf⟩ := hr
  let a : {a : V // a ≠ y} := ⟨x,e.ne⟩
  let v := f.symm a
  let p (i : ℕ) := if h : i < n then (f ⟨i,h⟩).val else y
  have pick (i : ℕ) (hi : i < n) : p i = (f ⟨i,hi⟩).val := by simp [p,hi]
  have mv : p v.val = x := by rw [pick _ v.isLt]; exact congrArg Subtype.val (f.apply_symm_apply a)
  have mn : p n = y := by simp [p]
  have ne (i) (hi : i < n) : p i ≠ y := by rw [pick i hi]; exact (f _).property
  have inj (i) (hi : i ≤ n) (j) (hj : j ≤ n) (h : p i = p j) : i = j := by
    rcases hi.eq_or_lt with rfl|hi
    · by_contra hj'
      exact ne j (by omega) (h.symm.trans mn)
    rcases hj.eq_or_lt with rfl|hj
    · exact (ne i hi (h.trans mn)).elim
    rw [pick i hi,pick j hj] at h
    exact congrArg Fin.val (f.injective (Subtype.ext h))
  have im (i) (hi : i < n) : merge e (p i) = f ⟨i,hi⟩ := by
    rw [pick _ hi,merge_val]
  have fibre (i) (hi : i < n) (z) (he : merge e z = f ⟨i,hi⟩) :
      z = p i ∨ (z = y ∧ i = v.val) := by
    by_cases hz : z = y
    · subst z
      have hy : merge e y = a := by simp [merge,a]
      exact .inr ⟨rfl,congrArg Fin.val (f.injective
        ((he.symm.trans hy).trans (f.apply_symm_apply a).symm))⟩
    · left
      rw [pick i hi]
      exact congrArg Subtype.val ((merge_val e ⟨z,hz⟩).symm.trans he)
  refine ⟨v.val,p,v.isLt,mv,mn,inj,?_,?_⟩
  · intro i hi hne j hj jne
    rw [← hf ⟨i,hi⟩ ⟨j,hj⟩,map_adj']
    constructor
    · intro h
      refine ⟨f.injective.ne (fun eq => h.ne (congrArg p (congrArg Fin.val eq))),
        _,_,h,im i hi,im j hj⟩
    · rintro ⟨_,u,w,h,hu,hw⟩
      rw [(fibre _ hi u hu).resolve_right (fun h => hne h.2),
          (fibre _ hj w hw).resolve_right (fun h => jne h.2)] at h
      exact h
  · intro i hi hne
    rw [← hf v ⟨i,hi⟩,map_adj']
    constructor
    · rintro ⟨_,u,w,h,hu,hw⟩
      rw [(fibre _ hi w hw).resolve_right (fun h => hne h.2)] at h
      rcases fibre v.val v.isLt u hu with he|⟨rfl,_⟩
      · rw [he,mv] at h
        exact .inl h
      · exact .inr h
    · intro h
      refine ⟨f.injective.ne (fun eq => hne (congrArg Fin.val eq.symm)),?_⟩
      rcases h with h|h
      · exact ⟨_,_,h,(congrArg (merge e) mv.symm).trans (im _ v.isLt),im i hi⟩
      · exact ⟨_,_,h,(show merge e y = a by simp [merge,a]).trans
          (f.apply_symm_apply a).symm,im i hi⟩

open scoped Classical in
theorem Labels.flip (h : Labels G x y n g v p) :
    Labels G y x n g v (fun i => Equiv.swap x y (p i)) := by
  classical
  have same (i) (hi : i < n) (ne : i ≠ v) : Equiv.swap x y (p i) = p i := by
    apply Equiv.swap_apply_of_ne_of_ne
    · exact fun eq => ne (h.inj _ hi.le _ h.lt.le (eq.trans h.at_v.symm))
    · exact fun eq => hi.ne (h.inj _ hi.le _ le_rfl (eq.trans h.at_n.symm))
  refine ⟨h.lt,by simp [h.at_v],by simp [h.at_n],?_,?_,?_⟩
  · exact fun i hi j hj he => h.inj i hi j hj ((Equiv.swap x y).injective he)
  · intro i hi iv j hj jv
    rw [same i hi iv,same j hj jv,h.other i hi iv j hj jv]
  · intro i hi iv
    rw [same i hi iv,h.merged i hi iv,or_comm]


variable [Finite V]

theorem Labels.bij (h : Labels G x y n g v p) (hn : Nat.card V = n+1) :
    Function.Bijective (fun i : Fin (n+1) => p i.val) := by
  rw [Nat.bijective_iff_injective_and_card]
  exact ⟨fun i j e => Fin.ext (h.inj _ (by omega) _ (by omega) e),by simp [hn]⟩

theorem Labels.realize (h : Labels G x y n g v p) (hn : Nat.card V = n+1)
    (e : G.Adj x y) (ok : Valid n g) (l : List ℕ) (nd : l.Nodup)
    (mem : ∀ i, i ∈ l ↔ i < n ∧ i ≠ v ∧ (G.Adj x (p i) ∨ G.Adj y (p i)))
    {X Y : ℕ → Bool}
    (hx : ∀ i ∈ l, X i = true ↔ G.Adj x (p i))
    (hy : ∀ i ∈ l, Y i = true ↔ G.Adj y (p i)) :
    Represents G (n+1) (split (eraseAt g v) v n (mask (l.filter X)) (mask (l.filter Y))) := by
  have bound (Z : ℕ → Bool) : mask (l.filter Z) < 2^n :=
    mask_bound (nd.filter Z) (fun i hi => ((mem i).mp (mem_filter.mp hi).1).1)
  have mx (i) : (mask (l.filter X)).testBit i = true ↔ i < n ∧ i ≠ v ∧ G.Adj x (p i) := by
    rw [mask_mem (nd.filter X),mem_filter]
    specialize mem i
    specialize hx i
    grind
  have my (i) : (mask (l.filter Y)).testBit i = true ↔ i < n ∧ i ≠ v ∧ G.Adj y (p i) := by
    rw [mask_mem (nd.filter Y),mem_filter]
    specialize mem i
    specialize hy i
    grind
  refine ⟨Equiv.ofBijective _ (h.bij hn),?_⟩
  rintro ⟨i,hi⟩ ⟨j,hj⟩
  change G.Adj (p i) (p j) ↔ (row _ i).testBit j = true
  rw [ok.split_iff h.lt (bound X) (bound Y) i j (by omega) (by omega),mx,mx,my,my]
  have off := h.other
  have hv := h.at_v
  have hy' := h.at_n
  have lt := h.lt
  have symm : ∀ a b, G.Adj a b → G.Adj b a := fun _ _ => Adj.symm
  have loop : ∀ a, ¬ G.Adj a a := G.loopless.irrefl
  clear mx my mem hx hy bound
  have cases (a : ℕ) (ha : a < n+1) : a = v ∨ a = n ∨ (a < n ∧ a ≠ v) := by omega
  rcases cases i hi with h1|h1|h1 <;> rcases cases j hj with h2|h2|h2 <;> grind only

end PlanarTuran
