module

public import SarvateZhang.Transport

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

open scoped BigOperators

/-!
Developments of base blocks over a finite abelian group, difference classes,
pair counts of the development of `0, a, a+b`, the generic disjoint triple family
`a_i = 4+2i`, `b_i = 3j+2-i` (`i < j`, largest difference `4j+5`), and the fill that sends
one copy of a difference class through a new point. The last section assembles these into
an index-`k` layer that uses no new pairs.
-/

private theorem ite_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℕ) else 0) = if Q then 1 else 0 := by
  by_cases hq : Q
  · rw [if_pos (h.2 hq), if_pos hq]
  · rw [if_neg (fun hp => hq (h.1 hp)), if_neg hq]

private theorem ite_or_add {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬ (P ∧ Q)) :
    (if P ∨ Q then (1 : ℕ) else 0) = (if P then 1 else 0) + (if Q then 1 else 0) := by
  by_cases hP : P
  · have hQ : ¬ Q := fun hQ => h ⟨hP, hQ⟩
    rw [if_pos (Or.inl hP), if_pos hP, if_neg hQ]
  · by_cases hQ : Q
    · rw [if_pos (Or.inr hQ), if_neg hP, if_pos hQ]
    · rw [if_neg (not_or.mpr ⟨hP, hQ⟩), if_neg hP, if_neg hQ]

private theorem pairMultiplicity_finsetSum {I V : Type*} [DecidableEq V] (S : Finset I)
    (B : I → Blocks V) (x y : V) :
    pairMultiplicity (∑ i ∈ S, B i) x y = ∑ i ∈ S, pairMultiplicity (B i) x y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pairMultiplicity]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, pairMultiplicity_add, ih]

private theorem isTripleSystem_finsetSum {I V : Type*} (S : Finset I) (B : I → Blocks V)
    (hB : ∀ i ∈ S, IsTripleSystem (B i)) : IsTripleSystem (∑ i ∈ S, B i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [IsTripleSystem]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hB i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hB j (Finset.mem_insert_of_mem hj))

section Classes

variable {V : Type*} [AddCommGroup V] [DecidableEq V]

/-- Ordered incidences of the difference `e` on the pair `x, y`. For `e + e ≠ 0` this is the
0/1 indicator of the difference class of `e` (a 2-factor of the Cayley graph). -/
def diffCount (e x y : V) : ℕ := (if e = y - x then 1 else 0) + (if e = x - y then 1 else 0)

theorem diffCount_comm (e x y : V) : diffCount e x y = diffCount e y x := by
  unfold diffCount
  exact Nat.add_comm _ _

theorem diffCount_neg (e x y : V) : diffCount (-e) x y = diffCount e x y := by
  have h1 : (-e = y - x) ↔ (e = x - y) := by rw [neg_eq_iff_eq_neg, neg_sub]
  have h2 : (-e = x - y) ↔ (e = y - x) := by rw [neg_eq_iff_eq_neg, neg_sub]
  unfold diffCount
  rw [ite_iff h1, ite_iff h2]
  exact Nat.add_comm _ _

theorem diffCount_le_one {e : V} (he : e + e ≠ 0) (x y : V) : diffCount e x y ≤ 1 := by
  unfold diffCount
  by_cases h1 : e = y - x
  · by_cases h2 : e = x - y
    · exact absurd (show e + e = 0 by
        rw [show e + e = (y - x) + (x - y) by rw [← h1, ← h2]]; abel) he
    · rw [if_pos h1, if_neg h2]
  · rw [if_neg h1]
    split <;> omega

/-- Each difference class is 2-regular as a multigraph. -/
theorem sum_diffCount [Fintype V] (e x : V) : ∑ y, diffCount e x y = 2 := by
  have h1 (y : V) : (e = y - x) ↔ (y = e + x) := by
    constructor <;> intro h <;> rw [h] <;> abel
  have h2 (y : V) : (e = x - y) ↔ (y = x - e) := by
    constructor <;> intro h <;> rw [h] <;> abel
  calc ∑ y, diffCount e x y
      = ∑ y : V, ((if y = e + x then 1 else 0) + (if y = x - e then 1 else 0)) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        unfold diffCount
        rw [ite_iff (h1 y), ite_iff (h2 y)]
    _ = 2 := by
        rw [Finset.sum_add_distrib]
        simp

end Classes

section ZModClasses

variable {n : ℕ}

theorem zmod_natCast_ne_zero {d : ℕ} (h0 : 0 < d) (hd : d < n) : (d : ZMod n) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hd, ZMod.val_zero] at hv
  omega

theorem natCast_eq_iff_val [NeZero n] {d : ℕ} (hd : d < n) (z : ZMod n) :
    ((d : ZMod n) = z) ↔ d = z.val := by
  constructor
  · rintro rfl
    exact (ZMod.val_natCast_of_lt hd).symm
  · rintro rfl
    exact ZMod.natCast_zmod_val z

theorem zmod_val_neg_of_ne [NeZero n] (z : ZMod n) (hz : z ≠ 0) : (-z).val = n - z.val := by
  have hlt := ZMod.val_lt z
  have hp : 0 < z.val := by
    by_contra! h
    exact hz (by simpa [Nat.eq_zero_of_le_zero h] using (ZMod.natCast_zmod_val z).symm)
  have hc : ((n - z.val : ℕ) : ZMod n) = -z := by
    apply eq_neg_of_add_eq_zero_left
    calc
      ((n - z.val : ℕ) : ZMod n) + z = ((n - z.val : ℕ) : ZMod n) + (z.val : ZMod n) :=
        congrArg _ (ZMod.natCast_zmod_val z).symm
      _ = 0 := by rw [← Nat.cast_add, Nat.sub_add_cancel hlt.le, ZMod.natCast_self]
  rw [← hc, ZMod.val_natCast_of_lt (by omega)]

/-- A positive class `d < n` meets the pair `x, y` in terms of the residue of `y - x`. -/
theorem diffCount_natCast [NeZero n] {d : ℕ} (hd : d < n) {x y : ZMod n} (hxy : x ≠ y) :
    diffCount (d : ZMod n) x y =
      (if d = (y - x).val then 1 else 0) + (if d = n - (y - x).val then 1 else 0) := by
  have hz : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hneg : (x - y).val = n - (y - x).val := by
    rw [← neg_sub y x]
    exact zmod_val_neg_of_ne _ hz
  unfold diffCount
  rw [ite_iff (natCast_eq_iff_val hd (y - x)), ite_iff (natCast_eq_iff_val hd (x - y)), hneg]

/-- For odd `n` the classes `1, ..., (n-1)/2` partition the pairs of `ZMod n`. -/
theorem sum_diffCount_odd (hn : n % 2 = 1) {x y : ZMod n} (hxy : x ≠ y) :
    ∑ d ∈ Finset.Icc 1 ((n-1)/2), diffCount (d : ZMod n) x y = 1 := by
  haveI : NeZero n := ⟨by omega⟩
  have hz : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hv0 : (y - x).val ≠ 0 := fun h => hz ((ZMod.val_eq_zero _).mp h)
  have hvn := ZMod.val_lt (y - x)
  rw [Finset.sum_congr rfl fun d hd => diffCount_natCast
    (show d < n by rw [Finset.mem_Icc] at hd; omega) hxy]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_Icc]
  split_ifs <;> omega

/-- For even `n` the classes `1, ..., n/2-1` and the antipodal matching partition the pairs. -/
theorem sum_diffCount_even (hn : n % 2 = 0) (h2 : 2 ≤ n) {x y : ZMod n} (hxy : x ≠ y) :
    ∑ d ∈ Finset.Icc 1 (n/2 - 1), diffCount (d : ZMod n) x y +
      (if ((n/2 : ℕ) : ZMod n) = y - x then 1 else 0) = 1 := by
  haveI : NeZero n := ⟨by omega⟩
  have hz : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hv0 : (y - x).val ≠ 0 := fun h => hz ((ZMod.val_eq_zero _).mp h)
  have hvn := ZMod.val_lt (y - x)
  rw [Finset.sum_congr rfl fun d hd => diffCount_natCast
    (show d < n by rw [Finset.mem_Icc] at hd; omega) hxy,
    ite_iff (natCast_eq_iff_val (show n/2 < n by omega) (y - x))]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_Icc]
  split_ifs <;> omega

end ZModClasses

section Dev

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- The translate `z + S`. -/
def translate (z : V) (S : Finset V) : Finset V := S.map (Equiv.addLeft z).toEmbedding

theorem mem_translate {z x : V} {S : Finset V} : x ∈ translate z S ↔ x - z ∈ S := by
  rw [translate, Finset.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    rw [← h]
    simpa using ha
  · intro h
    exact ⟨x - z, h, by simp⟩

theorem card_translate (z : V) (S : Finset V) : (translate z S).card = S.card := by
  rw [translate, Finset.card_map]

/-- The full development of a base block: all `|V|` translates, with multiplicity. -/
def dev (S : Finset V) : Blocks V := (Finset.univ : Finset V).val.map fun z => translate z S

theorem isTripleSystem_dev {S : Finset V} (hS : S.card = 3) : IsTripleSystem (dev S) := by
  apply isTripleSystem_iff_mem.mpr
  intro b hb
  obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hb
  rw [card_translate, hS]

/-- The pair count of a development is the number of ordered base pairs with that difference. -/
theorem pairMultiplicity_dev (S : Finset V) (x y : V) :
    pairMultiplicity (dev S) x y =
      ((S ×ˢ S).filter fun pq : V × V => pq.2 - pq.1 = y - x).card := by
  have hA : pairMultiplicity (dev S) x y =
      ((Finset.univ : Finset V).filter fun z => x - z ∈ S ∧ y - z ∈ S).card := by
    unfold pairMultiplicity dev
    rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val]
    congr 1
    ext z
    simp [mem_translate]
  rw [hA]
  apply Finset.card_nbij' (fun z => (x - z, y - z)) (fun pq => x - pq.1)
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at hz ⊢
    exact ⟨hz, by abel⟩
  · rintro ⟨p, q⟩ hpq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at hpq ⊢
    refine ⟨by rw [sub_sub_cancel]; exact hpq.1.1, ?_⟩
    rw [show y - (x - p) = (y - x) + p by abel, ← hpq.2, sub_add_cancel]
    exact hpq.1.2
  · intro z _
    show x - (x - z) = z
    abel
  · rintro ⟨p, q⟩ hpq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hpq
    show (x - (x - p), y - (x - p)) = (p, q)
    refine Prod.ext ?_ ?_
    · show x - (x - p) = p
      abel
    · show y - (x - p) = q
      rw [show y - (x - p) = (y - x) + p by abel, ← hpq.2]
      abel

/-- The development of the base triangle `0, a, a+b`. -/
def devTriple (a b : V) : Blocks V := dev {0, a, a + b}

theorem card_baseTriple {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    ({0, a, a + b} : Finset V).card = 3 := by
  have h1 : (0 : V) ∉ ({a, a + b} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm ha, Ne.symm hab⟩
  have h2 : a ∉ ({a + b} : Finset V) := by
    rw [Finset.mem_singleton]
    intro h
    exact hb (by rw [show b = (a + b) - a by abel, ← h, sub_self])
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]

theorem isTripleSystem_devTriple {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    IsTripleSystem (devTriple a b) :=
  isTripleSystem_dev (card_baseTriple ha hb hab)

/-- dev(0, a, a+b) covers the classes of `a`, `b` and `a+b` once each (exact ordered count,
no distinctness needed). -/
theorem pairMultiplicity_devTriple {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    {x y : V} (hxy : x ≠ y) :
    pairMultiplicity (devTriple a b) x y =
      diffCount a x y + diffCount b x y + diffCount (a + b) x y := by
  have h1 : (0 : V) ∉ ({a, a + b} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm ha, Ne.symm hab⟩
  have h2 : a ∉ ({a + b} : Finset V) := by
    rw [Finset.mem_singleton]
    intro h
    exact hb (by rw [show b = (a + b) - a by abel, ← h, sub_self])
  have h0 : ¬ ((0 : V) = y - x) := fun h => hxy (sub_eq_zero.mp h.symm).symm
  rw [devTriple, pairMultiplicity_dev, Finset.card_filter, Finset.sum_product]
  simp only [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp only [sub_self, sub_zero, zero_sub, add_sub_cancel_left, sub_add_cancel_left,
    neg_eq_iff_eq_neg, neg_sub, h0, ↓reduceIte, add_zero, zero_add]
  unfold diffCount
  omega

end Dev

section Generic

/-- The differences used by the generic family: `4+2i`, `3j+2-i`, `3j+6+i` for `i < j`. -/
def genericDiffs (j : ℕ) : Finset ℕ :=
  ((Finset.range j).image fun i => 4 + 2*i) ∪ ((Finset.range j).image fun i => 3*j + 2 - i) ∪
    ((Finset.range j).image fun i => 3*j + 6 + i)

theorem mem_genericDiffs {j d : ℕ} : d ∈ genericDiffs j ↔
    (4 ≤ d ∧ d ≤ 2*j + 2 ∧ d % 2 = 0) ∨ (2*j + 3 ≤ d ∧ d ≤ 3*j + 2) ∨
      (3*j + 6 ≤ d ∧ d ≤ 4*j + 5) := by
  simp only [genericDiffs, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) <;> omega
  · rintro (h | h | h)
    · exact Or.inl (Or.inl ⟨(d - 4)/2, by omega, by omega⟩)
    · exact Or.inl (Or.inr ⟨3*j + 2 - d, by omega, by omega⟩)
    · exact Or.inr ⟨d - (3*j + 6), by omega, by omega⟩

/-- Sums over the generic differences, read off triple by triple. -/
theorem sum_genericDiffs {M : Type*} [AddCommMonoid M] (j : ℕ) (f : ℕ → M) :
    ∑ d ∈ genericDiffs j, f d =
      ∑ i ∈ Finset.range j, (f (4 + 2*i) + f (3*j + 2 - i) + f (3*j + 6 + i)) := by
  have d1 : Disjoint ((Finset.range j).image fun i => 4 + 2*i)
      ((Finset.range j).image fun i => 3*j + 2 - i) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [Finset.mem_image, Finset.mem_range] at h1 h2
    obtain ⟨i, hi, rfl⟩ := h1
    obtain ⟨i', hi', h⟩ := h2
    omega
  have d2 : Disjoint (((Finset.range j).image fun i => 4 + 2*i) ∪
      ((Finset.range j).image fun i => 3*j + 2 - i))
      ((Finset.range j).image fun i => 3*j + 6 + i) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at h1 h2
    obtain ⟨i', hi', rfl⟩ := h2
    rcases h1 with ⟨i, hi, h⟩ | ⟨i, hi, h⟩ <;> omega
  have i1 : Set.InjOn (fun i : ℕ => 4 + 2*i) (Finset.range j) := fun a _ b _ h => by
    have h' : 4 + 2*a = 4 + 2*b := h
    omega
  have i2 : Set.InjOn (fun i : ℕ => 3*j + 2 - i) (Finset.range j) := fun a ha b hb h => by
    have h' : 3*j + 2 - a = 3*j + 2 - b := h
    have := Finset.mem_range.mp (Finset.mem_coe.mp ha)
    have := Finset.mem_range.mp (Finset.mem_coe.mp hb)
    omega
  have i3 : Set.InjOn (fun i : ℕ => 3*j + 6 + i) (Finset.range j) := fun a _ b _ h => by
    have h' : 3*j + 6 + a = 3*j + 6 + b := h
    omega
  rw [genericDiffs, Finset.sum_union d2, Finset.sum_union d1, Finset.sum_image i1,
    Finset.sum_image i2, Finset.sum_image i3, Finset.sum_add_distrib, Finset.sum_add_distrib]

theorem card_genericDiffs (j : ℕ) : (genericDiffs j).card = 3*j := by
  rw [Finset.card_eq_sum_ones, sum_genericDiffs]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

theorem genericDiffs_subset {n j : ℕ} (hj : 4*j + 5 ≤ (n-1)/2) :
    genericDiffs j ⊆ Finset.Icc 1 ((n-1)/2) := by
  intro d hd
  rw [mem_genericDiffs] at hd
  rw [Finset.mem_Icc]
  omega

variable {n : ℕ} [NeZero n]

/-- The generic family: `j` disjoint developments of `0, 4+2i, 3j+6+i`. -/
def genericBlocks (n j : ℕ) [NeZero n] : Blocks (ZMod n) :=
  ∑ i ∈ Finset.range j, devTriple ((4 + 2*i : ℕ) : ZMod n) ((3*j + 2 - i : ℕ) : ZMod n)

private theorem generic_facts {j i : ℕ} (hj : 4*j + 5 < n) (hi : i < j) :
    ((4 + 2*i : ℕ) : ZMod n) ≠ 0 ∧ ((3*j + 2 - i : ℕ) : ZMod n) ≠ 0 ∧
      ((4 + 2*i : ℕ) : ZMod n) + ((3*j + 2 - i : ℕ) : ZMod n) = ((3*j + 6 + i : ℕ) : ZMod n) ∧
      ((3*j + 6 + i : ℕ) : ZMod n) ≠ 0 := by
  refine ⟨zmod_natCast_ne_zero (by omega) (by omega), zmod_natCast_ne_zero (by omega) (by omega),
    ?_, zmod_natCast_ne_zero (by omega) (by omega)⟩
  rw [← Nat.cast_add]
  exact congrArg _ (by omega)

theorem isTripleSystem_genericBlocks {j : ℕ} (hj : 4*j + 5 < n) :
    IsTripleSystem (genericBlocks n j) := by
  apply isTripleSystem_finsetSum
  intro i hi
  obtain ⟨ha, hb, hab, hc⟩ := generic_facts (n := n) hj (Finset.mem_range.mp hi)
  exact isTripleSystem_devTriple ha hb (hab ▸ hc)

/-- The generic family covers each class in `genericDiffs j` exactly once. -/
theorem pairMultiplicity_genericBlocks {j : ℕ} (hj : 4*j + 5 < n) {x y : ZMod n} (hxy : x ≠ y) :
    pairMultiplicity (genericBlocks n j) x y = ∑ d ∈ genericDiffs j, diffCount (d : ZMod n) x y := by
  rw [genericBlocks, pairMultiplicity_finsetSum, sum_genericDiffs]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨ha, hb, hab, hc⟩ := generic_facts (n := n) hj (Finset.mem_range.mp hi)
  rw [pairMultiplicity_devTriple ha hb (hab ▸ hc) hxy, hab]

/-- The development of `0, 1, 3`. -/
def dev013 (n : ℕ) [NeZero n] : Blocks (ZMod n) := devTriple ((1 : ℕ) : ZMod n) ((2 : ℕ) : ZMod n)

theorem isTripleSystem_dev013 (hn : 4 ≤ n) : IsTripleSystem (dev013 n) := by
  have h3 : ((1 : ℕ) : ZMod n) + ((2 : ℕ) : ZMod n) = ((3 : ℕ) : ZMod n) := (Nat.cast_add 1 2).symm
  exact isTripleSystem_devTriple (zmod_natCast_ne_zero (by omega) (by omega))
    (zmod_natCast_ne_zero (by omega) (by omega)) (h3 ▸ zmod_natCast_ne_zero (by omega) (by omega))

theorem pairMultiplicity_dev013 (hn : 4 ≤ n) {x y : ZMod n} (hxy : x ≠ y) :
    pairMultiplicity (dev013 n) x y = diffCount ((1 : ℕ) : ZMod n) x y +
      diffCount ((2 : ℕ) : ZMod n) x y + diffCount ((3 : ℕ) : ZMod n) x y := by
  have h3 : ((1 : ℕ) : ZMod n) + ((2 : ℕ) : ZMod n) = ((3 : ℕ) : ZMod n) := (Nat.cast_add 1 2).symm
  rw [dev013, pairMultiplicity_devTriple (zmod_natCast_ne_zero (by omega) (by omega))
    (zmod_natCast_ne_zero (by omega) (by omega)) (h3 ▸ zmod_natCast_ne_zero (by omega) (by omega))
    hxy, h3]

end Generic

section ClassForm

/-- Rewrite a sum over a set of classes as a weighted sum over all classes. -/
theorem sum_indicator_classes (G S : Finset ℕ) (h : G ⊆ S) (g : ℕ → ℕ) :
    ∑ d ∈ G, g d = ∑ d ∈ S, (if d ∈ G then 1 else 0) * g d := by
  simp only [boole_mul]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr h]

variable {n : ℕ} [NeZero n]

theorem genericBlocks_classes {j : ℕ} (hj : 4*j + 5 ≤ (n-1)/2) {x y : ZMod n} (hxy : x ≠ y) :
    pairMultiplicity (genericBlocks n j) x y = ∑ d ∈ Finset.Icc 1 ((n-1)/2),
      (if d ∈ genericDiffs j then 1 else 0) * diffCount (d : ZMod n) x y := by
  rw [pairMultiplicity_genericBlocks (by omega) hxy]
  exact sum_indicator_classes _ _ (genericDiffs_subset hj) _

theorem dev013_classes (hn : 7 ≤ n) {x y : ZMod n} (hxy : x ≠ y) :
    pairMultiplicity (dev013 n) x y = ∑ d ∈ Finset.Icc 1 ((n-1)/2),
      (if d ∈ ({1, 2, 3} : Finset ℕ) then 1 else 0) * diffCount (d : ZMod n) x y := by
  have hsub : ({1, 2, 3} : Finset ℕ) ⊆ Finset.Icc 1 ((n-1)/2) := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Finset.mem_Icc]
    omega
  rw [pairMultiplicity_dev013 (by omega) hxy,
    ← sum_indicator_classes _ _ hsub (fun d => diffCount (d : ZMod n) x y)]
  rw [Finset.sum_insert (show (1 : ℕ) ∉ ({2, 3} : Finset ℕ) by simp),
    Finset.sum_insert (show (2 : ℕ) ∉ ({3} : Finset ℕ) by simp), Finset.sum_singleton, add_assoc]

end ClassForm

section Copy

variable {V W : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] [DecidableEq W]

/-- One copy of the class of `e` through the new point `u`, started at `z`. -/
def copyBlock (u : W) (e z : V) : Finset (V ⊕ W) := {Sum.inl z, Sum.inl (z + e), Sum.inr u}

theorem card_copyBlock (u : W) {e : V} (he : e ≠ 0) (z : V) : (copyBlock u e z).card = 3 := by
  have h1 : (Sum.inl z : V ⊕ W) ∉ ({Sum.inl (z + e), Sum.inr u} : Finset (V ⊕ W)) := by
    intro h
    rw [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · have hz : z = z + e := Sum.inl_injective h
      exact he (by rw [show e = (z + e) - z by abel, ← hz, sub_self])
    · exact Sum.inl_ne_inr h
  have h2 : (Sum.inl (z + e) : V ⊕ W) ∉ ({Sum.inr u} : Finset (V ⊕ W)) := by
    intro h
    rw [Finset.mem_singleton] at h
    exact Sum.inl_ne_inr h
  rw [copyBlock, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_singleton]

variable {I : Type*} [Fintype I]

/-- Copy `i` sends the whole class of `d i` through the new point `w i`: blocks
`{x, x + d i, w i}` for every `x`. Each copy covers its class once and meets every old
point twice at `w i`. -/
def copyFill (w : I → W) (d : I → V) : Blocks (V ⊕ W) :=
  (Finset.univ : Finset (I × V)).val.map fun p => copyBlock (w p.1) (d p.1) p.2

theorem isTripleSystem_copyFill (w : I → W) (d : I → V) (hd : ∀ i, d i ≠ 0) :
    IsTripleSystem (copyFill w d) := by
  apply isTripleSystem_iff_mem.mpr
  intro b hb
  obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hb
  exact card_copyBlock _ (hd p.1) _

private theorem pm_copyFill (w : I → W) (d : I → V) (a b : V ⊕ W) :
    pairMultiplicity (copyFill w d) a b =
      ∑ i, ∑ z, (if a ∈ copyBlock (w i) (d i) z ∧ b ∈ copyBlock (w i) (d i) z then 1 else 0) := by
  unfold pairMultiplicity copyFill
  rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val,
    Finset.card_filter, Fintype.sum_prod_type]
  rfl

private theorem pair_in_edge {x y z e : V} (hxy : x ≠ y) :
    ((x = z ∨ x = z + e) ∧ (y = z ∨ y = z + e)) ↔
      ((z = x ∧ e = y - x) ∨ (z = y ∧ e = x - y)) := by
  constructor
  · rintro ⟨hx | hx, hy | hy⟩
    · exact absurd (hx.trans hy.symm) hxy
    · left
      refine ⟨hx.symm, ?_⟩
      rw [hx, hy]
      abel
    · right
      refine ⟨hy.symm, ?_⟩
      rw [hx, hy]
      abel
    · exact absurd (hx.trans hy.symm) hxy
  · rintro (⟨hz, he⟩ | ⟨hz, he⟩)
    · refine ⟨Or.inl hz.symm, Or.inr ?_⟩
      rw [hz, he]
      abel
    · refine ⟨Or.inr ?_, Or.inl hz.symm⟩
      rw [hz, he]
      abel

theorem copyFill_old (w : I → W) (d : I → V) {x y : V} (hxy : x ≠ y) :
    pairMultiplicity (copyFill w d) (Sum.inl x) (Sum.inl y) = ∑ i, diffCount (d i) x y := by
  rw [pm_copyFill]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hM (z : V) : (Sum.inl x ∈ copyBlock (w i) (d i) z ∧ Sum.inl y ∈ copyBlock (w i) (d i) z) ↔
      ((z = x ∧ d i = y - x) ∨ (z = y ∧ d i = x - y)) := by
    simp only [copyBlock, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq,
      or_false]
    exact pair_in_edge hxy
  rw [Finset.sum_congr rfl fun z _ => ite_iff (hM z),
    Finset.sum_congr rfl fun z _ => ite_or_add (P := z = x ∧ d i = y - x) (Q := z = y ∧ d i = x - y)
      (fun h => hxy (h.1.1.symm.trans h.2.1))]
  simp only [Finset.sum_add_distrib, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] <;>
    rfl

theorem copyFill_mixed (w : I → W) (d : I → V) (hd : ∀ i, d i ≠ 0) (x : V) (u : W) :
    pairMultiplicity (copyFill w d) (Sum.inl x) (Sum.inr u) =
      2 * (Finset.univ.filter fun i => w i = u).card := by
  rw [pm_copyFill, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hM (z : V) : (Sum.inl x ∈ copyBlock (w i) (d i) z ∧ Sum.inr u ∈ copyBlock (w i) (d i) z) ↔
      ((z = x ∨ z = x - d i) ∧ w i = u) := by
    simp only [copyBlock, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, or_false, false_or]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2.symm⟩
      rcases h1 with h | h
      · exact Or.inl h.symm
      · right
        rw [h]
        abel
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2.symm⟩
      rcases h1 with h | h
      · exact Or.inl h.symm
      · right
        rw [h]
        abel
  by_cases hw : w i = u
  · rw [if_pos hw, Finset.sum_congr rfl fun z _ => ite_iff ((hM z).trans (and_iff_left hw)),
      Finset.sum_congr rfl fun z _ => ite_or_add (P := z = x) (Q := z = x - d i)
        (fun h => hd i (by rw [show d i = x - (x - d i) by abel, ← h.1.symm.trans h.2, sub_self]))]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] <;> rfl
  · rw [if_neg hw, mul_zero]
    exact Finset.sum_eq_zero fun z _ => if_neg fun hm => hw ((hM z).1 hm).2

theorem copyFill_new (w : I → W) (d : I → V) {u v : W} (huv : u ≠ v) :
    pairMultiplicity (copyFill w d) (Sum.inr u) (Sum.inr v) = 0 := by
  rw [pm_copyFill]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun z _ => if_neg ?_
  simp only [copyBlock, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq,
    false_or]
  rintro ⟨h1, h2⟩
  exact huv (h1.trans h2.symm)

end Copy

section Lift

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- Old blocks placed on the old points of `V ⊕ W`. -/
def liftOld (T : Blocks V) : Blocks (V ⊕ W) := T.map (Finset.map Function.Embedding.inl)

theorem isTripleSystem_liftOld {T : Blocks V} (hT : IsTripleSystem T) :
    IsTripleSystem (liftOld (W := W) T) :=
  (isTripleSystem_map _ _).2 hT

theorem liftOld_inl (T : Blocks V) (x y : V) :
    pairMultiplicity (liftOld (W := W) T) (Sum.inl x) (Sum.inl y) = pairMultiplicity T x y :=
  pairMultiplicity_map Function.Embedding.inl T x y

theorem liftOld_inr_left (T : Blocks V) (u : W) (b : V ⊕ W) :
    pairMultiplicity (liftOld (W := W) T) (Sum.inr u) b = 0 :=
  pairMultiplicity_map_of_not_mem_range _ _ (by rintro ⟨z, hz⟩; cases hz) _

theorem liftOld_inl_inr (T : Blocks V) (x : V) (u : W) :
    pairMultiplicity (liftOld (W := W) T) (Sum.inl x) (Sum.inr u) = 0 := by
  rw [pairMultiplicity_comm, liftOld_inr_left]

end Lift

section Layer

/-- Index `k` on every pair touching an old point, nothing on new pairs. -/
def emptyLayerCount {V W : Type*} (k : ℕ) : V ⊕ W → V ⊕ W → ℕ
  | .inr _, .inr _ => 0
  | _, _ => k

theorem emptyLayerCount_inl_inl {V W : Type*} (k : ℕ) (x y : V) :
    emptyLayerCount (W := W) k (Sum.inl x) (Sum.inl y) = k := rfl
theorem emptyLayerCount_inl_inr {V W : Type*} (k : ℕ) (x : V) (u : W) :
    emptyLayerCount k (Sum.inl x) (Sum.inr u) = k := rfl
theorem emptyLayerCount_inr_inl {V W : Type*} (k : ℕ) (u : W) (x : V) :
    emptyLayerCount k (Sum.inr u) (Sum.inl x) = k := rfl
theorem emptyLayerCount_inr_inr {V W : Type*} (k : ℕ) (u v : W) :
    emptyLayerCount (V := V) k (Sum.inr u) (Sum.inr v) = 0 := rfl

private theorem sum_fiber {I : Type*} [Fintype I] (c : I → ℕ) (S : Finset ℕ)
    (hc : ∀ i, c i ∈ S) (g : ℕ → ℕ) :
    ∑ i, g (c i) = ∑ d ∈ S, (Finset.univ.filter fun i => c i = d).card * g d := by
  rw [← Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := S) (g := c)
    (fun i _ => hc i) g]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_const, smul_eq_mul]

variable {n k : ℕ} [NeZero n] {W I : Type*} [DecidableEq W] [Fintype I]

/-- Empty-layer assembly on `ZMod n` (n odd). Old blocks `T` cover class `d` with weight
`f d`; copy `i` sends class `c i` through the new point `w i`. If every class gets total
weight `k` and every new point gets `k/2` copies, the union is an index-`k` layer that
uses no new pair. -/
theorem emptyLayer_zmod (hn : n % 2 = 1) {T : Blocks (ZMod n)} (hT : IsTripleSystem T)
    (f : ℕ → ℕ)
    (hTc : ∀ x y : ZMod n, x ≠ y → pairMultiplicity T x y =
      ∑ d ∈ Finset.Icc 1 ((n-1)/2), f d * diffCount (d : ZMod n) x y)
    (w : I → W) (c : I → ℕ) (hc : ∀ i, c i ∈ Finset.Icc 1 ((n-1)/2))
    (hcls : ∀ d ∈ Finset.Icc 1 ((n-1)/2), f d + (Finset.univ.filter fun i => c i = d).card = k)
    (hnew : ∀ u, 2 * (Finset.univ.filter fun i => w i = u).card = k) :
    IsTripleSystem (liftOld T + copyFill w fun i => (c i : ZMod n)) ∧
      ∀ x y, x ≠ y → pairMultiplicity (liftOld T + copyFill w fun i => (c i : ZMod n)) x y =
        emptyLayerCount k x y := by
  have hcz : ∀ i, ((c i : ℕ) : ZMod n) ≠ 0 := fun i => by
    have h := Finset.mem_Icc.mp (hc i)
    exact zmod_natCast_ne_zero h.1 (by omega)
  refine ⟨(isTripleSystem_liftOld hT).add (isTripleSystem_copyFill w _ hcz), ?_⟩
  intro a b hab
  rw [pairMultiplicity_add]
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      have hxy : x ≠ y := fun h => hab (congrArg Sum.inl h)
      have hsum : ∑ d ∈ Finset.Icc 1 ((n-1)/2), (f d * diffCount (d : ZMod n) x y +
          (Finset.univ.filter fun i => c i = d).card * diffCount (d : ZMod n) x y) =
          ∑ d ∈ Finset.Icc 1 ((n-1)/2), k * diffCount (d : ZMod n) x y :=
        Finset.sum_congr rfl fun d hd => by rw [← add_mul, hcls d hd]
      rw [emptyLayerCount_inl_inl, liftOld_inl, hTc x y hxy, copyFill_old _ _ hxy,
        sum_fiber c _ hc (fun d => diffCount (d : ZMod n) x y), ← Finset.sum_add_distrib, hsum,
        ← Finset.mul_sum, sum_diffCount_odd hn hxy, mul_one]
    | inr v =>
      rw [emptyLayerCount_inl_inr, liftOld_inl_inr, copyFill_mixed _ _ hcz, zero_add, hnew]
  | inr u =>
    cases b with
    | inl y =>
      rw [emptyLayerCount_inr_inl, liftOld_inr_left, pairMultiplicity_comm (copyFill w fun i => (c i : ZMod n)),
        copyFill_mixed _ _ hcz, zero_add, hnew]
    | inr v =>
      have huv : u ≠ v := fun h => hab (congrArg Sum.inr h)
      rw [emptyLayerCount_inr_inr, liftOld_inr_left, copyFill_new _ _ huv]

/-- The same layer with the old points relabelled as `Fin n` (the shape of `IsLocalFill`
with zero quota). -/
theorem emptyLayer_fin (hn : n % 2 = 1) {T : Blocks (ZMod n)} (hT : IsTripleSystem T)
    (f : ℕ → ℕ)
    (hTc : ∀ x y : ZMod n, x ≠ y → pairMultiplicity T x y =
      ∑ d ∈ Finset.Icc 1 ((n-1)/2), f d * diffCount (d : ZMod n) x y)
    (w : I → W) (c : I → ℕ) (hc : ∀ i, c i ∈ Finset.Icc 1 ((n-1)/2))
    (hcls : ∀ d ∈ Finset.Icc 1 ((n-1)/2), f d + (Finset.univ.filter fun i => c i = d).card = k)
    (hnew : ∀ u, 2 * (Finset.univ.filter fun i => w i = u).card = k) :
    ∃ B : Blocks (Fin n ⊕ W), IsTripleSystem B ∧
      ∀ x y, x ≠ y → pairMultiplicity B x y = emptyLayerCount k x y := by
  obtain ⟨hB, hcnt⟩ := emptyLayer_zmod hn hT f hTc w c hc hcls hnew
  let e : ZMod n ⊕ W ≃ Fin n ⊕ W := Equiv.sumCongr (ZMod.finEquiv n).symm.toEquiv (Equiv.refl W)
  refine ⟨(liftOld T + copyFill w fun i => (c i : ZMod n)).map (Finset.map e.toEmbedding),
    (isTripleSystem_map _ _).2 hB, ?_⟩
  intro x y hxy
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  have hne : x ≠ y := fun h => hxy (congrArg e h)
  rw [show e x = e.toEmbedding x from rfl, show e y = e.toEmbedding y from rfl,
    pairMultiplicity_map, hcnt x y hne]
  cases x <;> cases y <;> rfl

end Layer

#print axioms sum_diffCount
#print axioms sum_diffCount_odd
#print axioms sum_diffCount_even
#print axioms pairMultiplicity_dev
#print axioms pairMultiplicity_devTriple
#print axioms mem_genericDiffs
#print axioms card_genericDiffs
#print axioms pairMultiplicity_genericBlocks
#print axioms genericBlocks_classes
#print axioms dev013_classes
#print axioms copyFill_old
#print axioms copyFill_mixed
#print axioms copyFill_new
#print axioms emptyLayer_zmod
#print axioms emptyLayer_fin

end SarvateZhang
