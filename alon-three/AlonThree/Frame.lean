module

public import AlonThree.Block
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Sum
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section

/-! Frames have an exterior graph and contacts into otherwise empty slots.
The cap controls arbitrary subsets inside slots, even before filling. -/
namespace AlonThree

structure Frame (X P V : Type) where
  exterior : SimpleGraph X
  contact : X → P → V → Prop

namespace Frame
variable {X P V : Type} (F : Frame X P V)

abbrev Site (X P V : Type) := X ⊕ (Σ _ : P, V)

def edge (G : SimpleGraph V) : Site X P V → Site X P V → Prop
  | .inl x, .inl y => F.exterior.Adj x y
  | .inl x, .inr v => F.contact x v.1 v.2
  | .inr v, .inl x => F.contact x v.1 v.2
  | .inr v, .inr w => v.1 = w.1 ∧ G.Adj v.2 w.2

def fill (G : SimpleGraph V) : SimpleGraph (Site X P V) where
  Adj := F.edge G
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · exact F.exterior.symm.symm _ _ h
    · exact h
    · exact h
    · exact ⟨h.1.symm, G.symm.symm _ _ h.2⟩
  loopless := by
    constructor
    intro x h
    cases x
    · exact F.exterior.loopless.irrefl _ h
    · exact G.loopless.irrefl _ h.2

variable [Fintype V] {G : SimpleGraph V} {s L loss k : ℕ}

theorem colorable (B : Block V G s L loss) (c : X → Fin 3)
    (hc : ∀ ⦃x y⦄, F.exterior.Adj x y → c x ≠ c y)
    (ht : ∀ x p v, F.contact x p v → c x ≠ B.color v) : (F.fill G).Colorable 3 := by
  refine ⟨SimpleGraph.Coloring.mk (Sum.elim c fun z => B.color z.2) ?_⟩
  intro x y h
  cases x <;> cases y
  · exact hc h
  · exact ht _ _ _ h
  · exact (ht _ _ _ h).symm
  · exact B.proper h.2

variable [Fintype P]

def pack (I : Finset X) (U : P → Finset V) : Finset (Site X P V) :=
  I.disjSum (Finset.univ.sigma U)

omit [Fintype V] in
theorem pack_card (I : Finset X) (U : P → Finset V) :
    (pack I U).card = I.card + ∑ p, (U p).card := by
  simp [pack, Finset.card_sigma]

omit [Fintype V] in
theorem pack_indep (I : Finset X) (U : P → Finset V) :
    (F.fill G).IsIndepSet (pack I U) ↔
    F.exterior.IsIndepSet I ∧ (∀ p, G.IsIndepSet (U p)) ∧
    ∀ x ∈ I, ∀ p, ∀ v ∈ U p, ¬ F.contact x p v := by
  have left (x : X) : Sum.inl x ∈ pack I U ↔ x ∈ I := by simp [pack]
  have right (p : P) (v : V) : Sum.inr ⟨p, v⟩ ∈ pack I U ↔ v ∈ U p := by simp [pack]
  constructor
  · intro h
    refine ⟨fun x hx y hy ne => h ((left x).mpr hx) ((left y).mpr hy) (by simpa),
      fun p v hv w hw ne adj => ?_, fun x hx p v hv =>
        h ((left x).mpr hx) ((right p v).mpr hv) (by simp)⟩
    exact h ((right p v).mpr hv) ((right p w).mpr hw) (by simp [ne]) ⟨rfl, adj⟩
  · rintro ⟨he, hi, ht⟩ (x|⟨p,v⟩) hx (y|⟨q,w⟩) hy ne adj
    · exact he ((left x).mp hx) ((left y).mp hy) (by intro e; exact ne (congrArg _ e)) adj
    · exact ht x ((left x).mp hx) q w ((right q w).mp hy) adj
    · exact ht y ((left y).mp hy) p v ((right p v).mp hx) adj
    · change p = q ∧ G.Adj v w at adj
      obtain ⟨rfl, ha⟩ := adj
      exact hi p ((right p v).mp hx) ((right p w).mp hy) ha.ne ha

def Cap (s k : ℕ) : Prop :=
  ∀ (I : Finset X) (U : P → Finset V), F.exterior.IsIndepSet I →
    (∀ p, (U p).card ≤ s) → (∀ x ∈ I, ∀ p, ∀ v ∈ U p, ¬ F.contact x p v) →
      I.card + ∑ p, (U p).card ≤ k

variable [Fintype X]

theorem fill_le (B : Block V G s L loss) (h : F.Cap s k) : (F.fill G).indepNum ≤ k := by
  classical
  obtain ⟨J, hj⟩ := (F.fill G).exists_isNIndepSet_indepNum
  let I := Finset.univ.filter fun x : X => Sum.inl x ∈ J
  let U := fun p : P => Finset.univ.filter fun v : V => Sum.inr ⟨p, v⟩ ∈ J
  have eq : J = pack I U := by
    ext z
    rcases z with (x|⟨p,v⟩) <;> simp [pack, I, U]
  have hind := hj.isIndepSet
  rw [eq, F.pack_indep] at hind
  rw [← hj.card_eq, eq, pack_card]
  exact h I U hind.1 (fun p => B.cap _ (hind.2.1 p)) hind.2.2

/-- Success includes a small forbidden set per selected slot. This formulation
also permits a superset of the actual contact sites. -/
def Success (s L k : ℕ) (E : Finset X) (D : Finset P) : Prop :=
  ∃ (I : Finset X) (R : Finset P) (A : P → Finset V),
    F.exterior.IsIndepSet I ∧ Disjoint I E ∧ Disjoint R D ∧ I.card + s * R.card = k ∧
    ∀ p ∈ R, (A p).card ≤ L ∧ ∀ x ∈ I, ∀ v, F.contact x p v → v ∈ A p

/-- Apply a successful frame witness to actual blocks. The selected vertices
avoid all erased exterior vertices and all sites of every erased slot. -/
theorem fill_success (B : Block V G s L loss) (hcap : F.Cap s k)
    (E : Finset X) (D : Finset P) (hs : F.Success s L k E D) :
    (F.fill G).indepNum = k ∧
    ∃ J : Finset (Site X P V), (F.fill G).IsNIndepSet k J ∧
      (∀ x ∈ E, Sum.inl x ∉ J) ∧ ∀ p ∈ D, ∀ v, Sum.inr ⟨p, v⟩ ∉ J := by
  classical
  obtain ⟨I, R, A, hi, he, hd, hsz, ha⟩ := hs
  have choices (p : P) : ∃ U : Finset V, G.IsIndepSet U ∧
      U.card = (if p ∈ R then s else 0) ∧ Disjoint U (A p) := by
    by_cases hp : p ∈ R
    · have hl := (ha p hp).1
      obtain ⟨U, hu, _, hdj, _⟩ := B.select ∅ B.good_empty (A p) (by omega) 0
      exact ⟨U, hu.isIndepSet, by rw [ite_eq_left hp, hu.card_eq], hdj⟩
    · exact ⟨∅, by simp, by simp [hp], by simp⟩
  choose U hu hc hdj using choices
  have outside (p : P) (hp : p ∉ R) : U p = ∅ :=
    Finset.card_eq_zero.mp (by rw [hc, ite_eq_right hp])
  have chosen : (F.fill G).IsNIndepSet k (pack I U) := by
    refine ⟨(F.pack_indep I U).mpr ⟨hi, hu, ?_⟩, ?_⟩
    · intro x hx p v hv h
      have hp : p ∈ R := by
        by_contra hn
        simp [outside p hn] at hv
      exact Finset.disjoint_left.mp (hdj p) hv ((ha p hp).2 x hx v h)
    · rw [pack_card]
      simpa [hc, ← Finset.sum_filter, Nat.mul_comm] using hsz
  have le := chosen.isIndepSet.card_le_indepNum
  rw [chosen.card_eq] at le
  refine ⟨le_antisymm (F.fill_le B hcap) le, pack I U, chosen, ?_, ?_⟩
  · intro x hx hm
    exact Finset.disjoint_left.mp he (Finset.inl_mem_disjSum.mp hm) hx
  · intro p hp v
    have hn : p ∉ R := fun h => Finset.disjoint_left.mp hd h hp
    simp [pack, outside p hn]

end Frame
end AlonThree
