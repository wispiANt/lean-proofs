module
public import TreeSwitch.Multiplicity
public import TreeSwitch.Pivot

@[expose] public section
namespace TreeSwitch
open Finset Module
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def touching (S : ℝ → Finset V) (I : Finset ℝ) (i : ℝ) :=
  (I.erase i).filter fun j => (S i ∩ S j).Nonempty

def PairBound (H : Finset ℝ) (S : ℝ → Finset V) (W : ℝ → ℝ) : Prop :=
  ∀ I ⊆ H, (∑ i ∈ I, (W i ^ 2 + W i * ∑ j ∈ touching S I i, W j)) ≤
    8 * ∑ i ∈ I, W i * (S i).card

noncomputable def reserve (H : Finset ℝ) (S : ℝ → Finset V) (M : ℕ) :=
  (H.filter fun i => (S i).card ≤ M).biUnion S

omit [Fintype V] in
theorem reserve_bound {H D : Finset ℝ} {S : ℝ → Finset V} {W : ℝ → ℝ} (M : ℕ)
    (hw : ∀ i ∈ H, 32 ≤ W i) (hp : PairBound H S W)
    (hd : ∀ i ∈ H, W i < 8 * M + 1 → i ∈ D) :
    (reserve H S M).card ≤ M * D.card := by
  let J := H.filter fun i => (S i).card ≤ M
  have sub : J ⊆ D := by
    intro i hi
    obtain ⟨h,e⟩ := mem_filter.mp hi
    apply hd i h
    have b := hp {i} (singleton_subset_iff.mpr h)
    simp [touching] at b
    have a : (0 : ℝ) < W i := by linarith [hw i h]
    have c : W i ≤ 8 * ((S i).card : ℝ) := by
      apply le_of_mul_le_mul_left _ a
      nlinarith
    linarith [show ((S i).card : ℝ) ≤ M by exact_mod_cast e]
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ J, M := sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (card_le_card sub)

def feasible (A : Matrix V V ℝ) (B : Finset V) (L I : Finset ℝ) : Prop :=
  ∃ s : V → ℤˣ, (∀ l ∈ L, ∃ x ∈ End.eigenspace A.mulVecLin l,
    (∀ v ∈ B, x v = 0) ∧ pairing s x ≠ 0) ∧ ∀ i ∈ I, Hits A s i

/-- Required local cube estimate after deleting one high demand.
No minimality of the low list is needed. -/
def CubeBound (A : Matrix V V ℝ) (H : Finset ℝ) (S : ℝ → Finset V) : Prop :=
  ∀ (B : Finset V) (L I : Finset ℝ), I ⊆ H → ¬ feasible A B L I →
    ∀ i ∈ I, feasible A B L (I.erase i) →
      (S i).card ≤ 2 * ((touching S I i).card + if S i ⊆ B then 0 else L.card)

theorem combine {A : Matrix V V ℝ} {H L : Finset ℝ} {S : ℝ → Finset V}
    {W : ℝ → ℝ} {B : Finset V} {t : ℕ}
    (hw : ∀ i ∈ H, 32 ≤ W i) (hp : PairBound H S W) (hc : CubeBound A H S)
    (hl : L.card ≤ t) (hb : reserve H S (4*t) ⊆ B)
    (hd : ∀ l ∈ L, B.card + L.card ≤ finrank ℝ (End.eigenspace A.mulVecLin l)) :
    feasible A B L H := by
  by_contra h
  let bad := H.powerset.filter fun I => ¬ feasible A B L I
  have hbad (I : Finset ℝ) : I ∈ bad ↔ I ⊆ H ∧ ¬ feasible A B L I := by
    simp [bad]
  obtain ⟨I,hi,hmin⟩ := exists_min_image bad Finset.card ⟨H,(hbad H).mpr ⟨Subset.rfl,h⟩⟩
  obtain ⟨sub,hn⟩ := (hbad I).mp hi
  have ne : I.Nonempty := by
    by_contra! e
    obtain ⟨s,hs⟩ := pivot_signing (fun l => End.eigenspace A.mulVecLin l) L B hd
    exact hn ⟨s,hs,by simp [e]⟩
  refine no_high_obstruction I (touching S I) W (fun i => (S i).card) ne
    (fun i _ => (filter_subset _ _).trans (erase_subset i I))
    (fun i hi => hw i (sub hi)) ?_ (hp I sub)
  intro i hii
  have del : feasible A B L (I.erase i) := by
    by_contra fail
    exact (card_erase_lt_of_mem hii).not_ge (hmin _ ((hbad _).mpr
      ⟨(erase_subset _ _).trans sub,fail⟩))
  refine support_le (t := t) (hc B L I sub hn i hii del) (by split <;> omega) ?_
  intro small
  have inc : S i ⊆ B := fun v hv =>
    hb (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨sub hii,small⟩,hv⟩)
  simp [inc]

/-- Input for a given tree, supplied by of_cube in Reduction.lean. H contains one real representative
per high factor. F and D are uniform root bounds at 32 and 8(4|F|)+1. -/
def Grouped (A : Matrix V V ℝ) (F D : Finset ℝ) : Prop :=
  ∃ (H : Finset ℝ) (S : ℝ → Finset V) (W : ℝ → ℝ),
    (∀ i ∈ H, 32 ≤ W i) ∧ PairBound H S W ∧ CubeBound A H S ∧
    (∀ i ∈ H, W i < 8 * (↑(4 * F.card : ℕ) : ℝ) + 1 → i ∈ D) ∧
    ∀ s, (∀ i ∈ H, Hits A s i) → ∀ l ∈ A.charpoly.roots, l ∉ F → Hits A s l

/-- Assembly from the per-tree grouped input. of_cube in Reduction.lean
discharges that input for every finite tree. -/
theorem of_grouped (F D : Finset ℝ)
    (group : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsTree → Grouped (G.adjMatrix ℝ) F D) :
    BoundedMissedMultiplicity := by
  let M := 4 * F.card
  let R := M * D.card + F.card + 1
  apply of_uniform_hits F R
  intro n G inst ht
  let A := G.adjMatrix ℝ
  obtain ⟨H,S,W,hw,hp,hc,hd,cover⟩ := group G ht
  let B := reserve H S M
  let L := F.filter fun l => R ≤ finrank ℝ (End.eigenspace A.mulVecLin l)
  have b : B.card ≤ M * D.card := reserve_bound M hw hp hd
  have t : L.card ≤ F.card := card_filter_le _ _
  have dim (l : ℝ) (hl : l ∈ L) :
      B.card + L.card ≤ finrank ℝ (End.eigenspace A.mulVecLin l) :=
    (Nat.add_le_add b t).trans ((Nat.le_succ _).trans (mem_filter.mp hl).2)
  obtain ⟨s,low,high⟩ := combine hw hp hc t (Subset.rfl : B ⊆ B) dim
  refine ⟨s,fun l hl h => ?_⟩
  by_cases e : l ∈ F
  · obtain ⟨x,hx,_,hn⟩ := low l (mem_filter.mpr ⟨e,h.resolve_left (not_not.mpr e)⟩)
    exact ⟨x,End.mem_eigenspace_iff.mp hx,hn⟩
  exact cover s high l hl e
end TreeSwitch
