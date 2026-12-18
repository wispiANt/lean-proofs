module
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto
@[expose] public section

open Finset
namespace EK
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

structure Blocks (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) where
  B : Fin r → Finset V
  sep : Pairwise (fun i j => Disjoint (B i) (B j))
  cover : ∀ x, ∃ i, x ∈ B i

variable (P : Blocks V r) (F : Finset (Finset V))

def Large (k : ℕ) := ∀ i, k ≤ (P.B i).card
def count (S : Finset V) (i : Fin r) := (S ∩ P.B i).card

def Matching (k : ℕ) := ∃ f : Fin k → Finset V,
  (∀ i, f i ∈ F) ∧ Pairwise (fun i j => Disjoint (f i) (f j))

def Witness (k : ℕ) (S : Finset V) := ∃ f : Fin k → Finset V,
  (∀ i, f i ∈ F) ∧ Pairwise (fun i j => Disjoint (f i) (f j)) ∧
  ∀ i, Disjoint S (f i)

structure Valid : Prop where
  proper : ∅ ∉ F
  free : ¬ Matching F (r+1)
  sat : ∀ S : Finset V, S.Nonempty → S ∉ F → Witness F r S
  inv : ∀ S T, count P S = count P T → (S ∈ F ↔ T ∈ F)

def Majority := (∀ i, ∃ k : ℕ, (P.B i).card = 2*k+1) ∧
  ∀ S, S ∈ F ↔ ∃ i, (P.B i).card < 2 * count P S i

def Star := ∃ j, (P.B j).card = r ∧ ∀ S, S ∈ F ↔ 0 < count P S j

def scaledMissing (k : ℕ) := 2^k * (univ \ F).card
def EqualSize (k : ℕ) := scaledMissing F k = 2^Fintype.card V

def Classification (k : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (Q : Blocks X k)
    (G : Finset (Finset X)), Large Q k → Valid Q G →
    scaledMissing G k ≤ 2^Fintype.card X ∧
    (EqualSize G k ↔ Majority Q G ∨ Star Q G)

def OnlyMajority (k n : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (Q : Blocks X k)
    (G : Finset (Finset X)), Large Q n → Valid Q G → EqualSize G k → Majority Q G

/-- Exact goal. The single cutoff precedes all choices of ground set and sizes. -/
def Main : Prop := ∃ R : ℕ, 2 ≤ R ∧ ∀ k ≥ R, Classification k ∧
  ∀ n, k ≤ n → (OnlyMajority k n ↔ k + 1 ≤ n)

variable {P F}

omit [Fintype V] [DecidableEq V] in
theorem extend_matching {S : Finset V} (hs : S ∈ F) (hw : Witness F r S) :
    Matching F (r+1) := by
  obtain ⟨f, hf, hd, he⟩ := hw
  refine ⟨Fin.cases S f, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hs
    | succ i => exact hf i
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · exact he _
    · exact (he _).symm
    · exact hd (fun h => hij (congrArg Fin.succ h))

omit [Fintype V] in
/-- Equivalence with saturation formulated by adjoining the missing set. -/
theorem insertion_iff {S : Finset V} (hn : S.Nonempty) (hf : ¬ Matching F (r+1)) :
    Matching (insert S F) (r+1) ↔ Witness F r S := by
  constructor
  · rintro ⟨f,hm,hd⟩
    have h : ∃ i, f i = S := by
      by_contra! he
      exact hf ⟨f, fun i => (mem_insert.mp (hm i)).resolve_left (he i), hd⟩
    obtain ⟨i,rfl⟩ := h
    refine ⟨fun j => f (i.succAbove j), ?_, ?_, fun j => hd (i.ne_succAbove j)⟩
    · intro j
      apply (mem_insert.mp (hm _)).resolve_left
      intro he
      obtain ⟨x,hx⟩ := hn
      exact disjoint_left.mp (hd (i.ne_succAbove j)) hx (he.symm ▸ hx)
    · exact fun _ _ hne => hd (Fin.succAbove_right_injective.ne hne)
  · rintro ⟨f,hm,hd,he⟩
    exact extend_matching (mem_insert_self _ _)
      ⟨f, fun i => mem_insert_of_mem (hm i), hd, he⟩

theorem Valid.missing (h : Valid P F) {S : Finset V} (hs : S.Nonempty) :
    S ∉ F ↔ Witness F r S :=
  ⟨h.sat S hs, fun hw hm => h.free (extend_matching hm hw)⟩

theorem Valid.up (h : Valid P F) {S T : Finset V} (hs : S ∈ F) (hst : S ⊆ T) :
    T ∈ F := by
  by_contra ht
  have hn : S.Nonempty := nonempty_iff_ne_empty.mpr (by rintro rfl; exact h.proper hs)
  obtain ⟨f, hf, hd, he⟩ := h.sat T (hn.mono hst) ht
  exact h.free (extend_matching hs ⟨f, hf, hd, fun i => (he i).mono_left hst⟩)

omit [Fintype V] [DecidableEq V] in
private theorem no_matching {I : Type*} [Fintype I] (hc : Fintype.card I = r)
    (p : Finset V → I → Prop) (hm : ∀ S ∈ F, ∃ i, p S i)
    (hd : ∀ S T i, Disjoint S T → p S i → p T i → False) :
    ¬ Matching F (r+1) := by
  rintro ⟨f, hf, hdis⟩
  choose g hg using fun i => hm (f i) (hf i)
  have hin : Function.Injective g := by
    intro a b hab
    by_contra hn
    exact hd _ _ _ (hdis hn) (hg a) (hab.symm ▸ hg b)
  have := Fintype.card_le_of_injective g hin
  rw [Fintype.card_fin, hc] at this
  omega

theorem Star.valid (h : Star P F) : Valid P F := by
  obtain ⟨j, hj, hm⟩ := h
  have hc : Fintype.card ↥(P.B j) = r := by simpa using hj
  refine ⟨by simp [hm, count], ?_, ?_, ?_⟩
  · apply no_matching hc (fun S x => x.val ∈ S)
    · intro S hS
      obtain ⟨x, hx⟩ := card_pos.mp ((hm S).mp hS)
      exact ⟨⟨x, (mem_inter.mp hx).2⟩, (mem_inter.mp hx).1⟩
    · intro S T i hd hs ht
      exact disjoint_left.mp hd hs ht
  · intro S _ hs
    let e := (Fintype.equivFinOfCardEq hc).symm
    refine ⟨fun i => {(e i).val}, ?_, ?_, ?_⟩
    · intro i
      exact (hm _).mpr (card_pos.mpr ⟨_, mem_inter.mpr ⟨mem_singleton_self _, (e i).property⟩⟩)
    · intro a b hn
      simp only [disjoint_singleton_left, mem_singleton]
      exact fun he => hn (e.injective (Subtype.ext he))
    · intro i
      rw [disjoint_singleton_right]
      exact fun hx => hs ((hm _).mpr (card_pos.mpr ⟨_, mem_inter.mpr ⟨hx, (e i).property⟩⟩))
  · intro S T he
    rw [hm, hm, he]

omit [Fintype V] in
private theorem remaining (S B : Finset V) :
    (B \ S).card + (S ∩ B).card = B.card := by
  have h : B \ S = B \ (S ∩ B) := by ext; simp
  rw [h, card_sdiff_add_card_eq_card inter_subset_right]

/-- Total demand on one block from a tuple of sets. -/
def demand (P : Blocks V r) (i : Fin r) : (k : ℕ) → (Fin k → Finset V) → ℕ
  | 0, _ => 0
  | k+1, f => count P (f 0) i + demand P i k (fun j => f j.succ)

theorem count_union {A B : Finset V} (hd : Disjoint A B) (i : Fin r) :
    count P (A ∪ B) i = count P A i + count P B i := by
  unfold count
  rw [union_inter_distrib_right, card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]

theorem realize (S T : Finset V)
    (h : ∀ i, count P S i + count P T i ≤ (P.B i).card) :
    ∃ U, Disjoint S U ∧ count P U = count P T := by
  have hav (i : Fin r) : count P T i ≤ (P.B i \ S).card := by
    have hi := h i
    have hc := remaining S (P.B i)
    unfold count at *
    omega
  choose A ha hc using fun i => exists_subset_card_eq (hav i)
  refine ⟨univ.biUnion A, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro x hx hu
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
    exact (mem_sdiff.mp (ha i hi)).2 hx
  · funext i
    have he : univ.biUnion A ∩ P.B i = A i := by
      ext x
      constructor
      · intro hm
        obtain ⟨hu,hx⟩ := mem_inter.mp hm
        obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
        by_cases he : j = i
        · exact he ▸ hj
        · exact (disjoint_left.mp (P.sep he) (mem_sdiff.mp (ha j hj)).1 hx).elim
      · intro hx
        exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,hx⟩, (mem_sdiff.mp (ha i hx)).1⟩
    unfold count
    rw [he]
    exact hc i

theorem witness_iff_demand (hv : Valid P F) (S : Finset V) (k : ℕ) :
    Witness F k S ↔ ∃ f : Fin k → Finset V, (∀ a, f a ∈ F) ∧
      ∀ i, count P S i + demand P i k f ≤ (P.B i).card := by
  induction k generalizing S with
  | zero =>
    constructor
    · rintro ⟨f,hf,_⟩
      exact ⟨f,hf,fun _ => by rw [demand, Nat.add_zero]; exact card_le_card inter_subset_right⟩
    · rintro ⟨f,hf,_⟩
      exact ⟨f,hf,fun a => Fin.elim0 a,fun a => Fin.elim0 a⟩
  | succ k ih =>
    constructor
    · rintro ⟨f,hf,hd,hs⟩
      have hw : Witness F k (S ∪ f 0) := by
        refine ⟨fun a => f a.succ, fun _ => hf _, fun _ _ h => hd (Fin.succ_injective _ |>.ne h), ?_⟩
        exact fun a => disjoint_union_left.mpr ⟨hs _, hd (Fin.succ_ne_zero a).symm⟩
      obtain ⟨g,hg,hc⟩ := (ih _).mp hw
      refine ⟨Fin.cases (f 0) g, ?_, ?_⟩
      · intro a
        cases a using Fin.cases
        · exact hf 0
        · exact hg _
      · intro i
        specialize hc i
        rw [count_union (hs 0), Nat.add_assoc] at hc
        rw [demand]
        exact hc
    · rintro ⟨f,hf,hc⟩
      obtain ⟨U,hu,he⟩ := realize (P := P) S (f 0) (by
        intro i
        specialize hc i
        rw [demand] at hc
        omega)
      have hw : Witness F k (S ∪ U) := by
        apply (ih _).mpr
        refine ⟨fun a => f a.succ, fun _ => hf _, ?_⟩
        intro i
        rw [count_union hu, he, Nat.add_assoc]
        exact hc i
      obtain ⟨g,hg,hd,hs⟩ := hw
      refine ⟨Fin.cases U g, ?_, ?_, ?_⟩
      · intro a
        cases a using Fin.cases
        · exact (hv.inv _ _ he).mpr (hf 0)
        · exact hg _
      · intro a b hab
        cases a using Fin.cases <;> cases b using Fin.cases
        · exact (hab rfl).elim
        · exact (disjoint_union_left.mp (hs _)).2
        · exact (disjoint_union_left.mp (hs _)).2.symm
        · exact hd (fun h => hab (congrArg Fin.succ h))
      · intro a
        cases a using Fin.cases
        · exact hu
        · exact (disjoint_union_left.mp (hs _)).1

theorem Majority.valid (h : Majority P F) : Valid P F := by
  obtain ⟨ho, hm⟩ := h
  refine ⟨by simp [hm, count], ?_, ?_, ?_⟩
  · apply no_matching (Fintype.card_fin r) (fun S i => (P.B i).card < 2 * count P S i)
    · exact fun S hs => (hm S).mp hs
    · intro S T i hd hs ht
      have hu : (S ∩ P.B i) ∪ (T ∩ P.B i) ⊆ P.B i :=
        union_subset inter_subset_right inter_subset_right
      have hc := card_le_card hu
      rw [card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)] at hc
      unfold count at hs ht
      omega
  · intro S _ hs
    refine ⟨fun i => P.B i \ S, ?_, ?_, ?_⟩
    · intro i
      apply (hm _).mpr
      refine ⟨i, ?_⟩
      have hn : ¬ (P.B i).card < 2 * count P S i := fun hh => hs ((hm S).mpr ⟨i, hh⟩)
      unfold count at hn ⊢
      rw [inter_eq_left.mpr sdiff_subset]
      obtain ⟨k, hk⟩ := ho i
      have := remaining S (P.B i)
      omega
    · exact fun _ _ hij => (P.sep hij).mono sdiff_subset sdiff_subset
    · intro i
      exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  · intro S T he
    rw [hm, hm, he]

theorem Star.equal (h : Star P F) : EqualSize F r := by
  obtain ⟨j, hj, hm⟩ := h
  have he : univ \ F = ((univ : Finset V) \ P.B j).powerset := by
    ext S
    simp only [mem_sdiff, mem_univ, true_and, hm, count, mem_powerset]
    constructor
    · intro hn x hx
      exact mem_sdiff.mpr ⟨mem_univ _, fun hb =>
        hn (card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, hb⟩⟩)⟩
    · intro hs hp
      obtain ⟨x, hx⟩ := card_pos.mp hp
      exact (mem_sdiff.mp (hs (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
  unfold EqualSize scaledMissing
  have hc := card_sdiff_add_card_eq_card (subset_univ (P.B j))
  rw [hj, card_univ] at hc
  rw [he, card_powerset, ← pow_add, add_comm, hc]

private def flipBlock (B S : Finset V) := (S \ B) ∪ (B \ S)

omit [Fintype V] in
private theorem flip_twice (B S : Finset V) : flipBlock B (flipBlock B S) = S := by
  ext
  simp only [flipBlock, mem_union, mem_sdiff]
  tauto

private theorem flip_count (i : Fin r) (S : Finset V) :
    count P (flipBlock (P.B i) S) i + count P S i = (P.B i).card := by
  have he : flipBlock (P.B i) S ∩ P.B i = P.B i \ S := by
    ext
    simp only [flipBlock, mem_inter, mem_union, mem_sdiff]
    tauto
  unfold count
  rw [he, remaining]

private def low (P : Blocks V r) (I : Finset (Fin r)) : Finset (Finset V) :=
  univ.filter fun S => ∀ i ∈ I, 2 * count P S i ≤ (P.B i).card

private theorem flip_low {I : Finset (Fin r)} {i : Fin r} (hi : i ∉ I) (S : Finset V) :
    flipBlock (P.B i) S ∈ low P I ↔ S ∈ low P I := by
  have he (j) (hj : j ∈ I) : count P (flipBlock (P.B i) S) j = count P S j := by
    have hd := P.sep (show i ≠ j from fun e => hi (e.symm ▸ hj))
    unfold count
    congr 1
    ext x
    have hn : x ∈ P.B i → x ∈ P.B j → False := fun hx => disjoint_left.mp hd hx
    simp only [flipBlock, mem_union, mem_sdiff, mem_inter]
    tauto
  simp only [low, mem_filter, mem_univ, true_and]
  exact forall_congr' fun j => forall_congr' fun hj => by rw [he j hj]

private theorem low_card (ho : ∀ i, ∃ k : ℕ, (P.B i).card = 2*k+1)
    (I : Finset (Fin r)) : 2^I.card * (low P I).card = 2^Fintype.card V := by
  induction I using Finset.induction_on with
  | empty => simp [low]
  | @insert i I hi ih =>
    let p := fun S => 2 * count P S i ≤ (P.B i).card
    have he : low P (insert i I) = (low P I).filter p := by
      ext S
      simp [low, p, and_comm]
    have hb : ((low P I).filter p).card =
        ((low P I).filter (fun S => ¬ p S)).card := by
      apply card_bijective (flipBlock (P.B i)) (Function.Involutive.bijective (flip_twice _))
      intro S
      simp only [mem_filter, flip_low hi]
      apply and_congr_right
      intro _
      obtain ⟨k, hk⟩ := ho i
      have := flip_count (P := P) i S
      unfold p
      omega
    have hc := card_filter_add_card_filter_not (s := low P I) p
    rw [← hb, ← Nat.two_mul] at hc
    rw [card_insert_of_notMem hi, pow_succ, Nat.mul_assoc, he, hc, ih]

theorem Majority.equal (h : Majority P F) : EqualSize F r := by
  have he : univ \ F = low P univ := by
    ext S
    simp [low, h.2]
  unfold EqualSize scaledMissing
  rw [he]
  simpa using low_card h.1 univ

/-- A zero lower slice means no member has all its counts at most half. -/
def ZeroLower (P : Blocks V r) (F : Finset (Finset V)) : Prop :=
  ∀ S ∈ F, ∃ i, (P.B i).card < 2 * count P S i

private theorem capacity {S T : Finset V} (hd : Disjoint S T) (i : Fin r) :
    count P S i + count P T i ≤ (P.B i).card := by
  unfold count
  rw [← card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

theorem ZeroLower.strict (hz : ZeroLower P F) (hv : Valid P F)
    {S : Finset V} (hs : S.Nonempty) (hm : S ∉ F) (i : Fin r) :
    2 * count P S i < (P.B i).card := by
  obtain ⟨f, hf, hd, he⟩ := hv.sat S hs hm
  choose g hg using fun a => hz (f a) (hf a)
  have hin : Function.Injective g := by
    intro a b hab
    by_contra hn
    have ha := hg a
    rw [hab] at ha
    have hb := hg b
    have := capacity (P := P) (hd hn) (g b)
    omega
  obtain ⟨a, rfl⟩ := Finite.surjective_of_injective hin i
  have := capacity (P := P) (he a) (g a)
  have ha := hg a
  omega

theorem ZeroLower.majority (hz : ZeroLower P F) (hv : Valid P F)
    (hp : ∀ i, 0 < (P.B i).card) : Majority P F := by
  constructor
  · intro i
    refine ⟨(P.B i).card / 2, ?_⟩
    by_contra hn
    have hi := hp i
    obtain ⟨S, hs, hc⟩ := exists_subset_card_eq (Nat.div_le_self (P.B i).card 2)
    have hne : S.Nonempty := card_pos.mp (by omega)
    have he : count P S i = (P.B i).card / 2 := by
      unfold count
      rw [inter_eq_left.mpr hs, hc]
    have hm : S ∉ F := by
      intro hS
      obtain ⟨j,hj⟩ := hz S hS
      by_cases hij : i = j
      · subst j
        omega
      · have hd : Disjoint S (P.B j) := (P.sep hij).mono_left hs
        simp [count, disjoint_iff_inter_eq_empty.mp hd] at hj
    have := hz.strict hv hne hm i
    omega
  · intro S
    refine ⟨hz S, ?_⟩
    rintro ⟨i, hi⟩
    by_contra hm
    have hne : S.Nonempty := nonempty_iff_ne_empty.mpr (by
      rintro rfl
      simp [count] at hi)
    have := hz.strict hv hne hm i
    omega

theorem Valid.star_of_singleton (hv : Valid P F) (hl : Large P r)
    {x : V} (hx : {x} ∈ F) : Star P F := by
  obtain ⟨j,hj⟩ := P.cover x
  have hall (y : V) (hy : y ∈ P.B j) : {y} ∈ F := by
    apply (hv.inv {x} {y} ?_).mp hx
    funext i
    by_cases h : j = i
    · subst i
      simp [count, hj, hy]
    · have hx' := disjoint_left.mp (P.sep h) hj
      have hy' := disjoint_left.mp (P.sep h) hy
      simp [count, hx', hy']
  obtain ⟨A,hA,hc⟩ := exists_subset_card_eq (hl j)
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥A = r by simpa using hc)).symm
  have hit (S : Finset V) (hs : S ∈ F) : (S ∩ A).Nonempty := by
    by_contra hn
    apply hv.free
    apply extend_matching hs
    refine ⟨fun i => {(e i).val}, fun i => hall _ (hA (e i).property), ?_, ?_⟩
    · intro a b hab
      simp only [disjoint_singleton_left, mem_singleton]
      exact fun he => hab (e.injective (Subtype.ext he))
    · intro a
      rw [disjoint_singleton_right]
      exact fun ha => hn ⟨_, mem_inter.mpr ⟨ha, (e a).property⟩⟩
  have he : P.B j = A := by
    apply Subset.antisymm _ hA
    intro y hy
    obtain ⟨z,hz⟩ := hit {y} (hall y hy)
    obtain ⟨hz1,hz2⟩ := mem_inter.mp hz
    rwa [mem_singleton.mp hz1] at hz2
  refine ⟨j, he ▸ hc, ?_⟩
  intro S
  constructor
  · intro hs
    unfold count
    rw [he]
    exact card_pos.mpr (hit S hs)
  · intro hs
    obtain ⟨y,hy⟩ := card_pos.mp hs
    exact hv.up (hall y (mem_inter.mp hy).2) (singleton_subset_iff.mpr (mem_inter.mp hy).1)

theorem Star.not_majority (h : Star P F) (hr : 2 ≤ r) (hl : Large P r) :
    ¬ Majority P F := by
  obtain ⟨j, hj, hm⟩ := h
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (P.B j).card by omega)
  have hs : ({x} : Finset V) ∈ F :=
    (hm _).mpr (card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_singleton_self _, hx⟩⟩)
  intro ma
  obtain ⟨i, hi⟩ := (ma.2 _).mp hs
  have hc : count P {x} i ≤ ({x} : Finset V).card := card_le_card inter_subset_left
  rw [card_singleton] at hc
  have := hl i
  omega

def rows (r : ℕ) : Blocks (Fin r × Fin r) r where
  B i := univ.map ⟨fun j => (i,j), fun _ _ h => congrArg Prod.snd h⟩
  sep := by
    intro i j hn
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ hx hy
    obtain ⟨a,_,ha⟩ := mem_map.mp hx
    obtain ⟨b,_,hb⟩ := mem_map.mp hy
    exact hn (congrArg Prod.fst (ha.trans hb.symm))
  cover := by
    rintro ⟨i,j⟩
    exact ⟨i, mem_map.mpr ⟨j, mem_univ _, rfl⟩⟩

theorem sharp (hr : 2 ≤ r) : ¬ OnlyMajority r r := by
  have hc (i : Fin r) : ((rows r).B i).card = r := by simp [rows]
  let j : Fin r := ⟨0, by omega⟩
  let G := (univ : Finset (Finset (Fin r × Fin r))).filter fun S => 0 < count (rows r) S j
  have hs : Star (rows r) G := ⟨j, hc j, by simp [G]⟩
  have hl : Large (rows r) r := fun i => (hc i).ge
  exact fun h => hs.not_majority hr hl (h _ _ G hl hs.valid hs.equal)

/-- The outstanding implication includes families that could violate the bound. -/
def Rigidity (k : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (Q : Blocks X k)
    (G : Finset (Finset X)), Large Q k → Valid Q G →
    2^Fintype.card X ≤ scaledMissing G k → Majority Q G ∨ Star Q G

theorem classify (h : Rigidity r) : Classification r := by
  intro X _ _ Q G hl hv
  have reverse : Majority Q G ∨ Star Q G → EqualSize G r :=
    fun hm => hm.elim Majority.equal Star.equal
  exact ⟨le_of_not_gt fun ht => (ne_of_gt ht) (reverse (h X Q G hl hv ht.le)),
    fun he => h X Q G hl hv (Eq.ge he), reverse⟩

theorem threshold (hr : 2 ≤ r) (h : Classification r) {n : ℕ} (hn : r ≤ n) :
    OnlyMajority r n ↔ r + 1 ≤ n := by
  constructor
  · intro hm
    by_contra hh
    have : n = r := by omega
    subst n
    exact sharp hr hm
  · intro hmin X _ _ Q G hl hv he
    rcases (h X Q G (fun i => hn.trans (hl i)) hv).2.mp he with ma | ⟨j,hj,_⟩
    · exact ma
    · have := hl j
      omega

theorem main_iff : Main ↔ ∃ R : ℕ, ∀ k ≥ R, Rigidity k := by
  constructor
  · rintro ⟨R,_,h⟩
    refine ⟨R, ?_⟩
    intro k hk X _ _ Q G hl hv he
    obtain ⟨hb,hc⟩ := (h k hk).1 X Q G hl hv
    exact hc.mp (le_antisymm hb he)
  · rintro ⟨R,h⟩
    refine ⟨max R 2, le_max_right _ _, ?_⟩
    intro k hk
    obtain ⟨hR,h2⟩ := max_le_iff.mp hk
    have hc := classify (h k hR)
    exact ⟨hc, fun _ hn => threshold h2 hc hn⟩

/-- The strict estimate still required in the positive lower-slice case. -/
def PositiveEstimate (k : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (Q : Blocks X k)
    (G : Finset (Finset X)), Large Q k → Valid Q G →
    (∀ x : X, {x} ∉ G) →
    (∃ S ∈ G, ∀ i, 2 * count Q S i ≤ (Q.B i).card) →
    scaledMissing G k < 2^Fintype.card X

theorem rigidity_iff_positive (hr : 2 ≤ r) : Rigidity r ↔ PositiveEstimate r := by
  constructor
  · intro h X _ _ Q G hl hv hn he
    by_contra! hge
    rcases h X Q G hl hv hge with hm | ⟨j,hj,hmem⟩
    · obtain ⟨S,hs,ht⟩ := he
      obtain ⟨i,hi⟩ := (hm.2 S).mp hs
      exact (ht i).not_gt hi
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Q.B j).card by omega)
      exact hn x ((hmem _).mpr (card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_singleton_self _,hx⟩⟩))
  · intro h X _ _ Q G hl hv hge
    by_cases hz : ZeroLower Q G
    · exact Or.inl (hz.majority hv fun i => lt_of_lt_of_le (by omega : 0 < r) (hl i))
    by_cases hs : ∃ x : X, {x} ∈ G
    · obtain ⟨x,hx⟩ := hs
      exact Or.inr (hv.star_of_singleton hl hx)
    unfold ZeroLower at hz
    push_neg at hz hs
    exact (hge.not_gt (h X Q G hl hv hs hz)).elim

theorem reduction : Main ↔ ∃ R : ℕ, ∀ k ≥ R, PositiveEstimate k := by
  rw [main_iff]
  constructor
  · rintro ⟨R,h⟩
    exact ⟨max R 2, fun k hk =>
      (rigidity_iff_positive (max_le_iff.mp hk).2).mp (h k (max_le_iff.mp hk).1)⟩
  · rintro ⟨R,h⟩
    exact ⟨max R 2, fun k hk =>
      (rigidity_iff_positive (max_le_iff.mp hk).2).mpr (h k (max_le_iff.mp hk).1)⟩

theorem Valid.count_up (hv : Valid P F) {S T : Finset V}
    (hs : S ∈ F) (hle : ∀ i, count P S i ≤ count P T i) : T ∈ F := by
  have hd : Disjoint (univ \ T) T := sdiff_disjoint
  obtain ⟨A,ha,he⟩ := realize (P := P) (univ \ T) S (fun i =>
    le_trans (Nat.add_le_add_left (hle i) _) (capacity hd i))
  apply hv.up ((hv.inv _ _ he).mpr hs)
  intro x hx
  by_contra hn
  exact disjoint_left.mp ha (mem_sdiff.mpr ⟨mem_univ _,hn⟩) hx

/-- Extend the complement test to the empty omission using a block of size ≥ r. -/
theorem Valid.all_missing (hv : Valid P F) (hr : 0 < r) (hl : Large P r)
    (S : Finset V) : S ∉ F ↔ Witness F r S := by
  refine ⟨?_, fun hw hm => hv.free (extend_matching hm hw)⟩
  intro hm
  by_cases hs : S.Nonempty
  · exact hv.sat S hs hm
  rw [not_nonempty_iff_eq_empty.mp hs]
  by_cases hex : ∃ T : Finset V, T.Nonempty ∧ T ∉ F
  · obtain ⟨T,ht,hn⟩ := hex
    obtain ⟨f,hf,hd,_⟩ := hv.sat T ht hn
    exact ⟨f,hf,hd,fun _ => by simp⟩
  obtain ⟨A,_,hc⟩ := exists_subset_card_eq (hl ⟨0,hr⟩)
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥A = r by simpa using hc)).symm
  refine ⟨fun i => {(e i).val}, ?_, ?_, fun _ => by simp⟩
  · intro i
    by_contra h
    exact hex ⟨_,singleton_nonempty _,h⟩
  · intro a b hn
    simp only [disjoint_singleton_left, mem_singleton]
    exact fun he => hn (e.injective (Subtype.ext he))


/-! Section 2. Fix the exempt coordinate *before* choosing a witness.
Each other coordinate can rule out at most one witness, since a violation
uses strictly more than half of its residual capacity. -/

theorem Valid.half_residual (hv : Valid P F) {S : Finset V}
    (hs : S.Nonempty) (hm : S ∉ F) (j : Fin r) :
    ∃ T ∈ F, Disjoint S T ∧ ∀ i, i ≠ j →
      2 * count P T i ≤ (P.B i).card - count P S i := by
  obtain ⟨f,hf,hd,he⟩ := hv.sat S hs hm
  by_contra! hn
  choose g hg using fun a => hn (f a) (hf a) (he a)
  have hin : Function.Injective g := by
    intro a b hab
    by_contra hne
    have hsum := capacity (P := P)
      (disjoint_union_left.mpr ⟨he b, hd hne⟩ : Disjoint (S ∪ f a) (f b)) (g b)
    rw [count_union (he a)] at hsum
    have ha := (hg a).2
    rw [hab] at ha
    have hb := (hg b).2
    omega
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hin j
  exact (hg a).1 ha

/-- The upper set may include any subset of the midpoint ties.
On every upper block except j the witness even fits floor(n/4). -/
theorem Valid.capped (hv : Valid P F) {S : Finset V} (hs : S.Nonempty)
    (hm : S ∉ F) (U : Finset (Fin r))
    (hu : ∀ i ∈ U, (P.B i).card ≤ 2 * count P S i) {j : Fin r} (hj : j ∈ U) :
    ∃ T ∈ F, ∀ i, count P T i ≤
      if i ∈ U then
        if i = j then (P.B i).card - count P S i
        else min ((P.B i).card - count P S i) (7 * (P.B i).card / 20)
      else ((P.B i).card - count P S i) / 2 := by
  obtain ⟨T,ht,hd,hb⟩ := hv.half_residual hs hm j
  refine ⟨T,ht,?_⟩
  intro i
  have hcap := capacity (P := P) hd i
  by_cases h : i ∈ U
  · rw [if_pos h]
    by_cases he : i = j
    · rw [if_pos he]
      omega
    rw [if_neg he]
    have := hb i he
    have := hu i h
    omega
  · rw [if_neg h]
    have := hb i (by rintro rfl; contradiction)
    omega

/-- Relative comparison on a finite uniform sample space. The bad event
can depend arbitrarily on the count. The test uses the capped count.
The two mass hypotheses are 1/100 and 10/11, giving exactly 11/1000. -/
theorem capped_relative {Ω : Type*} [Fintype Ω] (z : Ω → ℕ) (c : ℕ)
    (bad : Finset Ω) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ a b, a ≤ b → p a → p b)
    (hb : 100 * bad.card ≤ Fintype.card Ω)
    (ht : 10 * Fintype.card Ω ≤ 11 * (univ.filter fun x => c ≤ z x).card) :
    1000 * (bad.filter fun x => p (min (z x) c)).card ≤
      11 * (univ.filter fun x => p (z x)).card := by
  by_cases hc : p c
  · have h₁ := card_le_card (filter_subset (fun x => p (min (z x) c)) bad)
    have h₂ : (univ.filter fun x => c ≤ z x) ⊆ (univ.filter fun x => p (z x)) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, hp _ _ (mem_filter.mp hx).2 hc⟩
    have := card_le_card h₂
    omega
  · have he : (bad.filter fun x => p (min (z x) c)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hc (hp _ _ (min_le_right _ _) (mem_filter.mp hx).2)
    rw [he]
    simp

/-! Section 5. Two complementary omissions on the zero slice force all
r disjoint witnesses to use exactly one point of the distinguished block. -/

theorem Valid.complement_pack (hv : Valid P F) (hr : 0 < r) (hl : Large P r)
    (j : Fin r) (hj : (P.B j).card = r) (X : Finset V)
    (hx : X ∉ F) (hy : univ \ (X ∪ P.B j) ∉ F) :
    ∃ f : Fin r → Finset V, (∀ a, f a ∈ F) ∧
      Pairwise (fun a b => Disjoint (f a) (f b)) ∧
      ∀ a, f a ⊆ X ∪ P.B j ∧ count P (f a) j = 1 := by
  obtain ⟨f,hf,hd,he⟩ := (hv.all_missing hr hl _).mp hy
  have sub (a) : f a ⊆ X ∪ P.B j := by
    intro x ha
    by_contra hn
    exact disjoint_left.mp (he a) (mem_sdiff.mpr ⟨mem_univ _,hn⟩) ha
  have hits (a) : ∃ x : ↥(P.B j), x.val ∈ f a := by
    by_contra hn
    apply hx
    apply hv.up (hf a)
    intro x ha
    exact (mem_union.mp (sub a ha)).resolve_right (fun hb => hn ⟨⟨x,hb⟩,ha⟩)
  choose g hg using hits
  have hi : Function.Injective g := by
    intro a b hab
    by_contra hn
    exact disjoint_left.mp (hd hn) (hg a) (hab.symm ▸ hg b)
  have sur : Function.Surjective g := by
    let e := Fintype.equivFinOfCardEq (show Fintype.card ↥(P.B j) = r by simpa using hj)
    intro x
    obtain ⟨a,ha⟩ := Finite.surjective_of_injective (e.injective.comp hi) (e x)
    exact ⟨a,e.injective ha⟩
  refine ⟨f,hf,hd,fun a => ⟨sub a,?_⟩⟩
  have eq : f a ∩ P.B j = {(g a).val} := by
    ext x
    constructor
    · intro h
      obtain ⟨ha,hj'⟩ := mem_inter.mp h
      obtain ⟨b,hb⟩ := sur ⟨x,hj'⟩
      have heq : (g b).val = x := congrArg Subtype.val hb
      have hab : a = b := by
        by_contra hn
        exact disjoint_left.mp (hd hn) ha (heq ▸ hg b)
      rw [hab,heq]
      exact mem_singleton_self _
    · intro h
      rw [mem_singleton.mp h]
      exact mem_inter.mpr ⟨hg a,(g a).property⟩
  unfold count
  rw [eq,card_singleton]

theorem Valid.star_of_zero_slice (hv : Valid P F) (hr : 0 < r) (hl : Large P r)
    (j : Fin r) (hj : (P.B j).card = r)
    (hz : ∀ X, Disjoint X (P.B j) → X ∉ F) : Star P F := by
  have hy : univ \ ((∅ : Finset V) ∪ P.B j) ∉ F := by
    rw [empty_union]
    exact hz _ sdiff_disjoint
  obtain ⟨f,hf,_,hc⟩ := hv.complement_pack hr hl j hj ∅ hv.proper hy
  let a : Fin r := ⟨0,hr⟩
  obtain ⟨hs,he⟩ := hc a
  rw [empty_union] at hs
  unfold count at he
  rw [inter_eq_left.mpr hs] at he
  obtain ⟨x,hx⟩ := card_eq_one.mp he
  exact hv.star_of_singleton hl (x := x) (hx ▸ hf a)

/-! Folded law with independent fair midpoint coins. One sample is a
subset of V and a subset of the indices, both chosen uniformly. -/

abbrev Sample (V : Type*) (r : ℕ) := Finset V × Finset (Fin r)

def folded (P : Blocks V r) (S : Finset V) (i : Fin r) :=
  min (count P S i) ((P.B i).card - count P S i)

def high (P : Blocks V r) (s : Sample V r) (i : Fin r) : Prop :=
  (P.B i).card < 2 * count P s.1 i ∨
    ((P.B i).card = 2 * count P s.1 i ∧ i ∈ s.2)

private def toggle (P : Blocks V r) (i : Fin r) (s : Sample V r) : Sample V r :=
  (flipBlock (P.B i) s.1, flipBlock {i} s.2)

private theorem toggle_twice (i : Fin r) : Function.Involutive (toggle P i) := by
  rintro ⟨S,C⟩
  simp [toggle, flip_twice]

private theorem off_count {i j : Fin r} (h : i ≠ j) (S : Finset V) :
    count P (flipBlock (P.B i) S) j = count P S j := by
  unfold count
  congr 1
  ext x
  have hn : x ∈ P.B i → x ∈ P.B j → False := fun hx => disjoint_left.mp (P.sep h) hx
  simp only [flipBlock, mem_union, mem_sdiff, mem_inter]
  tauto

private theorem toggle_fold (s : Sample V r) (i : Fin r) :
    folded P (toggle P i s).1 = folded P s.1 := by
  funext j
  simp only [folded, toggle]
  by_cases h : i = j
  · subst j
    have := flip_count (P := P) i s.1
    omega
  · rw [off_count h]

private theorem toggle_high (s : Sample V r) (i : Fin r) :
    high P (toggle P i s) i ↔ ¬ high P s i := by
  have ht : i ∈ flipBlock {i} s.2 ↔ i ∉ s.2 := by simp [flipBlock]
  have := flip_count (P := P) i s.1
  simp only [high, toggle, ht]
  by_cases h : i ∈ s.2 <;> simp [h] <;> omega

private theorem toggle_off (s : Sample V r) {i j : Fin r} (h : i ≠ j) :
    high P (toggle P i s) j ↔ high P s j := by
  have ht : j ∈ flipBlock {i} s.2 ↔ j ∈ s.2 := by simp [flipBlock,Ne.symm h]
  simp only [high, toggle, ht, off_count h]

open scoped Classical in
noncomputable def cell (P : Blocks V r) (E : (Fin r → ℕ) → Prop) (U I : Finset (Fin r)) :
    Finset (Sample V r) :=
  univ.filter fun s => E (folded P s.1) ∧ ∀ i ∈ I, (high P s i ↔ i ∈ U)

theorem mem_cell {E : (Fin r → ℕ) → Prop} {U I : Finset (Fin r)} {s : Sample V r} :
    s ∈ cell P E U I ↔ E (folded P s.1) ∧ ∀ i ∈ I, (high P s i ↔ i ∈ U) := by
  classical
  simp [cell]

/-- Uniformity of every partial sign pattern even after any restriction
on the entire folded vector. The equality also covers empty events. -/
theorem pattern_card (E : (Fin r → ℕ) → Prop) (U I : Finset (Fin r)) :
    2^I.card * (cell P E U I).card = (cell P E U ∅).card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    let p := fun s => (high P s i ↔ i ∈ U)
    have he : cell P E U (insert i I) = (cell P E U I).filter p := by
      ext s
      simp only [mem_cell, mem_filter, forall_mem_insert, p]
      exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩
    have ha (s : Sample V r) : toggle P i s ∈ cell P E U I ↔ s ∈ cell P E U I := by
      rw [mem_cell, mem_cell, toggle_fold]
      apply and_congr_right
      intro _
      apply forall_congr'
      intro j
      apply forall_congr'
      intro hj
      rw [toggle_off s (show i ≠ j from fun h => hi (h.symm ▸ hj))]
    have hb : ((cell P E U I).filter p).card =
        ((cell P E U I).filter (fun s => ¬ p s)).card := by
      apply card_bijective (toggle P i) (toggle_twice i).bijective
      intro s
      simp only [mem_filter, ha, p, toggle_high]
      by_cases h : i ∈ U <;> simp [h]
    have hc := card_filter_add_card_filter_not (s := cell P E U I) p
    rw [← hb, ← Nat.two_mul] at hc
    rw [card_insert_of_notMem hi, pow_succ, Nat.mul_assoc, he, hc, ih]

open scoped Classical in
theorem folded_law (E : (Fin r → ℕ) → Prop) (U : Finset (Fin r)) :
    (cell P E U univ).card = (univ.filter fun S => E (folded P S)).card := by
  classical
  have he : cell P E U ∅ =
      (univ.filter fun S => E (folded P S)) ×ˢ (univ : Finset (Finset (Fin r))) := by
    ext s
    simp [mem_cell]
  have hc := pattern_card (P := P) E U univ
  rw [he, card_product, card_univ, card_univ, Fintype.card_finset, Fintype.card_fin,
      Nat.mul_comm] at hc
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) hc


noncomputable def lowerCell (P : Blocks V r) := cell P (fun _ => True) ∅ univ

noncomputable def outside (P : Blocks V r) (F : Finset (Finset V)) :=
  ((univ \ F) ×ˢ (univ : Finset (Finset (Fin r)))) \ lowerCell P

def winner (P : Blocks V r) (F : Finset (Finset V)) (z : Fin r → ℕ) : Prop :=
  ∃ S ∈ F, count P S = z

open scoped Classical in
noncomputable def foldedWins (P : Blocks V r) (F : Finset (Finset V)) :=
  univ.filter fun S => winner P F (folded P S)

theorem lower_count {s : Sample V r} (hs : s ∈ lowerCell P) :
    count P s.1 = folded P s.1 := by
  funext i
  have hn := (mem_cell.mp hs).2 i (mem_univ i)
  have h : 2 * count P s.1 i ≤ (P.B i).card :=
    le_of_not_gt fun ht => (notMem_empty i) (hn.mp (Or.inl ht))
  unfold folded
  omega

theorem lower_wins (hv : Valid P F) :
    ((lowerCell P).filter fun s => s.1 ∈ F).card = (foldedWins P F).card := by
  classical
  unfold foldedWins
  rw [← folded_law (winner P F) ∅]
  congr 1
  ext s
  constructor
  · intro h
    obtain ⟨hs,hf⟩ := mem_filter.mp h
    exact mem_cell.mpr ⟨⟨_,hf,lower_count hs⟩,(mem_cell.mp hs).2⟩
  · intro h
    obtain ⟨⟨S,hS,he⟩,hh⟩ := mem_cell.mp h
    have hs : s ∈ lowerCell P := mem_cell.mpr ⟨trivial,hh⟩
    exact mem_filter.mpr ⟨hs,(hv.inv _ _ (he.trans (lower_count hs).symm)).mp hS⟩

/-- Exact balance without division. Outside omissions are counted with
coins, whereas folded winners are counted once per original subset. -/
theorem folded_balance (hv : Valid P F) :
    scaledMissing F r + (foldedWins P F).card =
      2^Fintype.card V + (outside P F).card := by
  classical
  let M := (univ \ F) ×ˢ (univ : Finset (Finset (Fin r)))
  have hM : M.card = scaledMissing F r := by
    simp [M, scaledMissing, Nat.mul_comm]
  have hL : (lowerCell P).card = 2^Fintype.card V := by
    unfold lowerCell
    rw [folded_law]
    simp
  have hw : lowerCell P \ M = (lowerCell P).filter fun s => s.1 ∈ F := by
    ext s
    simp [M]
  have hm := remaining (lowerCell P) M
  have hl := remaining M (lowerCell P)
  rw [inter_comm M, hw, lower_wins hv, hL] at hl
  change (outside P F).card + _ = _ at hm
  rw [hM] at hm
  omega


theorem folded_positive (hv : Valid P F) :
    0 < (foldedWins P F).card ↔ ∃ S ∈ F, ∀ i, 2 * count P S i ≤ (P.B i).card := by
  classical
  rw [← lower_wins hv, card_pos]
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨ha,hb⟩ := mem_filter.mp hs
    refine ⟨_,hb,fun i => ?_⟩
    have hn := (mem_cell.mp ha).2 i (mem_univ i)
    exact le_of_not_gt fun ht => (notMem_empty i) (hn.mp (Or.inl ht))
  · rintro ⟨S,hS,hl⟩
    refine ⟨(S,∅),mem_filter.mpr ⟨mem_cell.mpr ⟨trivial,?_⟩,hS⟩⟩
    intro i _
    simp [high,not_lt.mpr (hl i)]

def OutsideEstimate (k : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (Q : Blocks X k)
    (G : Finset (Finset X)), Large Q k → Valid Q G →
    (∀ x : X, {x} ∉ G) → 0 < (foldedWins Q G).card →
    (outside Q G).card < (foldedWins Q G).card

theorem positive_iff_outside : PositiveEstimate r ↔ OutsideEstimate r := by
  constructor
  · intro h X _ _ Q G hl hv hn hp
    have := h X Q G hl hv hn ((folded_positive hv).mp hp)
    have := folded_balance hv
    omega
  · intro h X _ _ Q G hl hv hn hp
    have := h X Q G hl hv hn ((folded_positive hv).mpr hp)
    have := folded_balance hv
    omega

theorem outside_reduction : Main ↔ ∃ R : ℕ, ∀ k ≥ R, OutsideEstimate k := by
  simp only [reduction, positive_iff_outside]


/-! Sections 2 and 4 use the same integer budget test. -/

def total : (m : ℕ) → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m+1, a => a 0 + total m (fun i => a i.succ)

theorem total_mono {a b : Fin r → ℕ} (h : ∀ i, a i ≤ b i) :
    total r a ≤ total r b := by
  induction r with
  | zero => simp [total]
  | succ r ih =>
    simp only [total]
    exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

theorem total_strict {a b : Fin r → ℕ} (h : ∀ i, a i ≤ b i)
    (j : Fin r) (hj : a j < b j) : total r a < total r b := by
  induction r with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    simp only [total]
    cases j using Fin.cases with
    | zero =>
      exact Nat.add_lt_add_of_lt_of_le hj
        (total_mono (a := fun i : Fin r => a i.succ) (b := fun i => b i.succ) (fun i => h _))
    | succ j =>
      exact Nat.add_lt_add_of_le_of_lt (h 0)
        (ih (a := fun i => a i.succ) (b := fun i => b i.succ) (fun i => h _) j hj)

/-- If each packed vector exceeds y somewhere, k packed vectors consume
at least k units of the floor budget. Repetitions are allowed. -/
theorem floor_budget {k : ℕ} (y x : Fin r → ℕ) (f : Fin k → Finset V)
    (ex : ∀ a, ∃ i, y i < count P (f a) i)
    (fit : ∀ i, demand P i k f ≤ x i) :
    k ≤ total r (fun i => x i / (y i + 1)) := by
  induction k generalizing x with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let z := fun i => x i - count P (f 0) i
    have hz : ∀ i, demand P i k (fun a => f a.succ) ≤ z i := by
      intro i
      have := fit i
      rw [demand] at this
      unfold z
      omega
    have htail := ih z (fun a => f a.succ) (fun a => ex _) hz
    obtain ⟨j,hj⟩ := ex 0
    apply Nat.succ_le_of_lt
    apply lt_of_le_of_lt htail
    apply total_strict (fun i => Nat.div_le_div_right (Nat.sub_le _ _)) j
    have hf := fit j
    rw [demand] at hf
    apply Nat.le_div_iff_mul_le (Nat.succ_pos (y j)) |>.mpr
    rw [Nat.succ_mul]
    have hm := Nat.div_mul_le_self (z j) (y j + 1)
    have : z j + (y j + 1) ≤ x j := by unfold z; omega
    exact le_trans (Nat.add_le_add_right hm _) this

theorem Valid.omission_budget (hv : Valid P F) (hr : 0 < r) (hl : Large P r)
    {S : Finset V} (hs : S ∉ F) :
    r ≤ total r (fun i => ((P.B i).card - count P S i) / (count P S i + 1)) := by
  obtain ⟨f,hf,hc⟩ := (witness_iff_demand hv S r).mp ((hv.all_missing hr hl S).mp hs)
  apply floor_budget (P := P) (count P S) (fun i => (P.B i).card - count P S i) f
  · intro a
    by_contra! hn
    exact hs (hv.count_up (hf a) hn)
  · intro i
    have := hc i
    omega


private theorem total_add (a b : Fin r → ℕ) :
    total r (fun i => a i + b i) = total r a + total r b := by
  induction r with
  | zero => simp [total]
  | succ r ih =>
    simp only [total]
    rw [ih (fun i => a i.succ) (fun i => b i.succ)]
    omega

theorem total_one (m : ℕ) : total m (fun _ => 1) = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [total, ih, Nat.add_comm]

def allowance (P : Blocks V r) (S : Finset V) (i : Fin r) :=
  ((P.B i).card - count P S i) / (count P S i + 1)

/-- The excess capacity of the lower blocks covers the number of
upper blocks. U can break midpoint ties in either direction. -/
theorem Valid.exception_budget (hv : Valid P F) (hr : 0 < r) (hl : Large P r)
    {S : Finset V} (hs : S ∉ F) (U : Finset (Fin r))
    (hu : ∀ i ∈ U, (P.B i).card ≤ 2 * count P S i) :
    total r (fun i => if i ∈ U then 1 else 0) ≤
      total r (fun i => allowance P S i - 1) := by
  let a := allowance P S
  let b := fun i => if i ∈ U then 1 else 0
  have h : ∀ i, a i + b i ≤ (a i - 1) + 1 := by
    intro i
    by_cases hi : i ∈ U
    · have hz : a i = 0 := by
        apply Nat.div_eq_of_lt
        have := hu i hi
        omega
      simp [b, hi, hz]
    · simp only [b, if_neg hi]
      omega
  have hle := total_mono h
  rw [total_add a b, total_add (fun i => a i - 1) (fun _ => 1), total_one] at hle
  have ht : r ≤ total r a := hv.omission_budget hr hl hs
  change total r b ≤ total r (fun i => a i - 1)
  omega

theorem Valid.exists_exception (hv : Valid P F) (hr : 0 < r) (hl : Large P r)
    {S : Finset V} (hs : S ∉ F) {j : Fin r} (hj : (P.B j).card ≤ 2 * count P S j) :
    ∃ i, 3 * count P S i + 2 ≤ (P.B i).card := by
  by_contra! hn
  have h : ∀ i, allowance P S i ≤ 1 := by
    intro i
    have hi := hn i
    unfold allowance
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
    omega
  have hz : allowance P S j = 0 := by
    unfold allowance
    apply Nat.div_eq_of_lt
    omega
  have ht := total_strict (b := fun _ => 1) h j (by simp [hz])
  rw [total_one] at ht
  exact ht.not_ge (hv.omission_budget hr hl hs)


theorem total_zero (m : ℕ) : total m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [total,ih]

private theorem total_single (a : Fin r → ℕ) (j : Fin r) (h : ∀ i, i ≠ j → a i = 0) :
    total r a = a j := by
  induction r with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    rw [total]
    cases j using Fin.cases with
    | zero =>
      have he : (fun i : Fin r => a i.succ) = fun _ => 0 :=
        funext fun i => h _ (Fin.succ_ne_zero i)
      rw [he,total_zero,Nat.add_zero]
    | succ j =>
      rw [h 0 (Fin.succ_ne_zero j).symm, Nat.zero_add]
      exact ih _ j (fun i hi => h _ ((Fin.succ_injective _).ne hi))

/-- The surviving exceptional coordinate belongs to slice 0 or 1. -/
theorem Valid.small_slice (hv : Valid P F) (hr : 0 < r) (hl : Large P r)
    {S : Finset V} (hs : S ∉ F) (U : Finset (Fin r))
    (hu : ∀ i ∈ U, (P.B i).card ≤ 2 * count P S i)
    (ht : 2 * r < 5 * total r (fun i => if i ∈ U then 1 else 0))
    (j : Fin r) (hsize : 10 * (P.B j).card < 11 * r)
    (hunique : ∀ i, i ≠ j → (P.B i).card < 3 * count P S i + 2) :
    count P S j ≤ 1 := by
  have hb := hv.exception_budget hr hl hs U hu
  have hz (i : Fin r) (hi : i ≠ j) : allowance P S i - 1 = 0 := by
    have hle : allowance P S i < 2 := by
      unfold allowance
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
      have := hunique i hi
      omega
    omega
  rw [total_single _ j hz] at hb
  by_contra! hn
  have hdiv := Nat.div_mul_le_self ((P.B j).card - count P S j) (count P S j + 1)
  have hmul := Nat.mul_le_mul_left (allowance P S j) (show 3 ≤ count P S j + 1 by omega)
  unfold allowance at hb hmul
  omega



/-! Section 5, with all error terms expressed as integer cardinalities.
The slice universe consists of the subsets avoiding B j. -/

def slice (P : Blocks V r) (j : Fin r) := ((univ : Finset V) \ P.B j).powerset

def defect (P : Blocks V r) (F : Finset (Finset V)) (j : Fin r) :=
  ((slice P j) ∩ F).card

def badOne (P : Blocks V r) (F : Finset (Finset V)) (j : Fin r) :=
  (slice P j).filter fun X => ∃ x ∈ P.B j, insert x X ∉ F

def FitsOne (P : Blocks V r) (F : Finset (Finset V)) (j : Fin r) (X : Finset V) :=
  ∃ f : Fin r → Finset V, (∀ a, f a ∈ F) ∧
    Pairwise (fun a b => Disjoint (f a) (f b)) ∧
    ∀ a, f a ⊆ X ∪ P.B j ∧ count P (f a) j = 1

open scoped Classical in
noncomputable def failures (P : Blocks V r) (F : Finset (Finset V)) (j : Fin r) :=
  (slice P j).filter fun X => ¬ FitsOne P F j X

theorem mem_slice {j : Fin r} {X : Finset V} :
    X ∈ slice P j ↔ Disjoint X (P.B j) := by
  rw [slice,mem_powerset,disjoint_left]
  constructor
  · intro h x hx
    exact (mem_sdiff.mp (h hx)).2
  · intro h x hx
    exact mem_sdiff.mpr ⟨mem_univ _,h hx⟩

theorem Valid.failure_bound (hv : Valid P F) (hr : 0 < r) (hl : Large P r)
    {j : Fin r} (hj : (P.B j).card = r) :
    (failures P F j).card ≤ 2 * defect P F j := by
  classical
  let c := fun X : Finset V => (univ : Finset V) \ (X ∪ P.B j)
  let A := slice P j ∩ F
  have h : failures P F j ⊆ A ∪ A.image c := by
    intro X hx
    obtain ⟨hs,hn⟩ := mem_filter.mp hx
    by_cases hm : X ∈ F
    · exact mem_union_left _ (mem_inter.mpr ⟨hs,hm⟩)
    have hy : c X ∈ F := by
      by_contra hy
      exact hn (hv.complement_pack hr hl j hj X hm hy)
    have hc : c X ∈ slice P j := by
      apply mem_slice.mpr
      exact disjoint_left.mpr fun x h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_union_right _ h₂)
    refine mem_union_right _ (mem_image.mpr ⟨c X,mem_inter.mpr ⟨hc,hy⟩,?_⟩)
    ext x
    have hd : x ∈ X → x ∈ P.B j → False := fun h => disjoint_left.mp (mem_slice.mp hs) h
    simp only [c,mem_sdiff,mem_univ,mem_union]
    tauto
  rw [Nat.two_mul]
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem Valid.outside_slice_bound (hv : Valid P F) {j : Fin r} (hj : (P.B j).card = r) :
    ((univ \ F) \ slice P j).card ≤ 2^r * (badOne P F j).card := by
  have hc : ((P.B j).powerset ×ˢ badOne P F j).card = 2^r * (badOne P F j).card := by
    rw [card_product,card_powerset,hj]
  rw [← hc]
  let splitSet := fun S : Finset V => (S ∩ P.B j, S \ P.B j)
  apply card_le_card_of_injOn splitSet
  · intro S hs
    obtain ⟨hmiss,hout⟩ := mem_sdiff.mp hs
    have hd : ¬ Disjoint S (P.B j) := fun h => hout (mem_slice.mpr h)
    have hex := nonempty_iff_ne_empty.mpr (mt disjoint_iff_inter_eq_empty.mpr hd)
    obtain ⟨x,hx⟩ := hex
    refine mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_filter.mpr ⟨mem_slice.mpr sdiff_disjoint,x,(mem_inter.mp hx).2,?_⟩⟩
    intro hw
    exact (mem_sdiff.mp hmiss).2 (hv.up hw (insert_subset (mem_inter.mp hx).1 sdiff_subset))
  · intro S _ T _ he
    have h₁ : S ∩ P.B j = T ∩ P.B j := congrArg Prod.fst he
    have h₂ : S \ P.B j = T \ P.B j := congrArg Prod.snd he
    ext x
    have ha := Finset.ext_iff.mp h₁ x
    have hb := Finset.ext_iff.mp h₂ x
    simp only [mem_inter,mem_sdiff] at ha hb
    tauto

theorem Valid.defect_bound (hv : Valid P F) {j : Fin r} (hj : (P.B j).card = r)
    (hd : 2^Fintype.card V ≤ scaledMissing F r) :
    defect P F j ≤ 2^r * (badOne P F j).card := by
  have hc : 2^r * (slice P j).card = 2^Fintype.card V := by
    have he := card_sdiff_add_card_eq_card (subset_univ (P.B j))
    rw [hj, card_univ] at he
    rw [slice,card_powerset,← pow_add,Nat.add_comm,he]
  rw [← hc,scaledMissing] at hd
  have hb := Nat.le_of_mul_le_mul_left hd (Nat.pow_pos (by decide : 0 < 2))
  have hm := remaining (slice P j) (univ \ F)
  have hs := remaining (univ \ F) (slice P j)
  have he : slice P j \ (univ \ F) = slice P j ∩ F := by ext; simp
  rw [he,inter_comm (univ \ F)] at hs
  have := hv.outside_slice_bound hj
  unfold defect
  omega

/-- A constant 1/4 in the relative packing estimate suffices. No division
by the defect or the probability of failure is needed. -/
theorem Valid.exact_of_packing (hv : Valid P F) (hr : 0 < r) (hl : Large P r)
    {j : Fin r} (hj : (P.B j).card = r)
    (hd : 2^Fintype.card V ≤ scaledMissing F r)
    (hp : 4 * (2^r * (badOne P F j).card) ≤ (failures P F j).card) :
    Star P F := by
  have hu := hv.failure_bound hr hl hj
  have hb := hv.defect_bound hj hd
  have hz : defect P F j = 0 := by omega
  apply hv.star_of_zero_slice hr hl j hj
  intro X hX hmem
  have hpos : 0 < defect P F j :=
    card_pos.mpr ⟨X,mem_inter.mpr ⟨mem_slice.mpr hX,hmem⟩⟩
  omega

/-- Uniform consequence of Sections 2 and 3 needed in the endgame. -/
def SliceLimit : Prop :=
  ∀ L : ℕ, ∃ R : ℕ, ∀ k ≥ R, ∀ (X : Type) [Fintype X] [DecidableEq X]
    (Q : Blocks X k) (G : Finset (Finset X)), Large Q k → Valid Q G →
    2^Fintype.card X ≤ scaledMissing G k → 0 < (foldedWins Q G).card →
    ∃ j, (Q.B j).card = k ∧ L * defect Q G j ≤ (slice Q j).card

/-- A fixed relative factor for sufficiently small packing failure probability.
This specialization uses the valid family to specify the one-point section. -/
def PackingLimit : Prop :=
  ∃ K R : ℕ, ∀ k ≥ R, ∀ (X : Type) [Fintype X] [DecidableEq X]
    (Q : Blocks X k) (G : Finset (Finset X)), Large Q k → Valid Q G →
    ∀ j, (Q.B j).card = k → K * (failures Q G j).card ≤ (slice Q j).card →
    4 * (2^k * (badOne Q G j).card) ≤ (failures Q G j).card

theorem main_of_limits (hs : SliceLimit) (hp : PackingLimit) : Main := by
  obtain ⟨K,Rp,hp⟩ := hp
  obtain ⟨Rs,hs⟩ := hs (K * 2)
  apply main_iff.mpr
  refine ⟨max 2 (max Rs Rp),?_⟩
  intro k hk X _ _ Q G hl hv hd
  obtain ⟨h2,hrest⟩ := max_le_iff.mp hk
  obtain ⟨hks,hkp⟩ := max_le_iff.mp hrest
  by_cases hz : ZeroLower Q G
  · exact Or.inl (hz.majority hv (fun i => lt_of_lt_of_le (by omega : 0 < k) (hl i)))
  unfold ZeroLower at hz
  push_neg at hz
  obtain ⟨j,hj,hδ⟩ := hs k hks X Q G hl hv hd ((folded_positive hv).mpr hz)
  have hr : 0 < k := by omega
  have hu := Nat.mul_le_mul_left K (hv.failure_bound hr hl hj)
  rw [Nat.mul_assoc] at hδ
  exact Or.inr (hv.exact_of_packing hr hl hj hd (hp k hkp X Q G hl hv j hj (hu.trans hδ)))


end EK
