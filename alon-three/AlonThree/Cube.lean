module

public import AlonThree.Block
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# The cube starting block

Group coordinates by their columns on a proposed transversal. Balancing the
new center within each group loses at most one in twice the distance per
column type. The argument works for arbitrary dimensions and radii.
-/

namespace AlonThree

abbrev CubeWord (m : ℕ) := Fin m → Bool

variable {m : ℕ}

/-- Hamming distance. -/
def cubeDist (x y : CubeWord m) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

theorem cubeDist_comm (x y : CubeWord m) : cubeDist x y = cubeDist y x := by
  simp only [cubeDist, ne_comm]

theorem cubeDist_triangle (x y z : CubeWord m) :
    cubeDist x z ≤ cubeDist x y + cubeDist y z := by
  unfold cubeDist
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hi ⊢
  by_cases h : x i = y i
  · exact Or.inr (h ▸ hi)
  · exact Or.inl h

def cubeGraph (m r : ℕ) : SimpleGraph (CubeWord m) where
  Adj x y := 2 * r < cubeDist x y
  symm := ⟨fun x y h => by rwa [cubeDist_comm]⟩
  loopless := ⟨fun x => by simp [cubeDist]⟩

def cubeBall (r : ℕ) (x : CubeWord m) : Finset (CubeWord m) :=
  Finset.univ.filter fun y => cubeDist x y ≤ r

@[simp] theorem mem_cubeBall {x y : CubeWord m} {r : ℕ} :
    y ∈ cubeBall r x ↔ cubeDist x y ≤ r := by
  simp [cubeBall]

theorem cubeBall_indep (r : ℕ) (x : CubeWord m) :
    (cubeGraph m r).IsIndepSet (cubeBall r x) := by
  intro y hy z hz _ h
  have hy' := mem_cubeBall.mp hy
  have hz' := mem_cubeBall.mp hz
  have ht := cubeDist_triangle y x z
  rw [cubeDist_comm y x] at ht
  change 2 * r < cubeDist y z at h
  omega

theorem cube_center (S : Finset (CubeWord m)) :
    ∃ x : CubeWord m, ∀ y ∈ S, m ≤ 2 * cubeDist x y + 2 ^ S.card := by
  classical
  let P := ↥S → Bool
  let col : Fin m → P := fun i y => y.val i
  let A (p : P) := Finset.univ.filter fun i => col i = p
  have split : ∀ p : P, ∃ B ⊆ A p, B.card = (A p).card / 2 :=
    fun p => Finset.exists_subset_card_eq (by omega)
  choose B sub size using split
  let x : CubeWord m := fun i => decide (i ∈ B (col i))
  refine ⟨x, fun y hy => ?_⟩
  let D := Finset.univ.filter fun i => x i ≠ y i
  let E (p : P) := D.filter fun i => col i = p
  have bound (p : P) : (A p).card ≤ 2 * (E p).card + 1 := by
    have val (i : Fin m) (hi : i ∈ A p) : y i = p ⟨y,hy⟩ :=
      congrFun (Finset.mem_filter.mp hi).2 ⟨y,hy⟩
    have n := size p
    cases h : p ⟨y,hy⟩ with
    | false =>
      have inc : B p ⊆ E p := by
        intro i hi
        have ha := sub p hi
        have hc := (Finset.mem_filter.mp ha).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hc⟩
        simp [x, hc, hi, val i ha, h]
      have := Finset.card_le_card inc
      omega
    | true =>
      have inc : A p \ B p ⊆ E p := by
        intro i hi
        obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hi
        have hc := (Finset.mem_filter.mp ha).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hc⟩
        simp [x, hc, hn, val i ha, h]
      have le := Finset.card_le_card inc
      rw [Finset.card_sdiff_of_subset (sub p)] at le
      omega
  have total (U : Finset (Fin m)) :
      U.card = ∑ p : P, (U.filter fun i => col i = p).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have ha : m = ∑ p : P, (A p).card := by
    simpa only [Finset.card_univ, Fintype.card_fin, A] using total Finset.univ
  have hd : cubeDist x y = ∑ p : P, (E p).card := total D
  have hp : Fintype.card P = 2 ^ S.card := by simp [P]
  calc
    m = ∑ p : P, (A p).card := ha
    _ ≤ ∑ p : P, (2 * (E p).card + 1) := Finset.sum_le_sum fun p _ => bound p
    _ = 2 * cubeDist x y + 2 ^ S.card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hd, Finset.sum_const,
        Finset.card_univ, hp, smul_eq_mul, Nat.mul_one]

/-- Translate a binary word by the center. -/
def cubeShift (x : CubeWord m) : CubeWord m ≃ CubeWord m where
  toFun y i := x i ^^ y i
  invFun y i := x i ^^ y i
  left_inv y := by funext i; simp
  right_inv y := by funext i; simp

def cubeVolume (m r : ℕ) : ℕ := (cubeBall r (fun _ : Fin m => false)).card

theorem cubeBall_card (r : ℕ) (x : CubeWord m) :
    (cubeBall r x).card = cubeVolume m r := by
  let z : CubeWord m := fun _ => false
  have dist (y : CubeWord m) : cubeDist z (cubeShift x y) = cubeDist x y := by
    unfold cubeDist
    congr 1
    ext i
    rw [Finset.mem_filter, Finset.mem_filter, and_iff_right (Finset.mem_univ _), and_iff_right (Finset.mem_univ _)]
    change (false ≠ (x i ^^ y i)) ↔ x i ≠ y i
    cases x i <;> cases y i <;> decide
  have eq : (cubeBall r x).map (cubeShift x).toEmbedding = cubeBall r z := by
    ext y
    obtain ⟨w, rfl⟩ := (cubeShift x).surjective y
    rw [Finset.mem_map_equiv, mem_cubeBall, mem_cubeBall, dist]
    simp
  exact (Finset.card_map _).symm.trans (congrArg Finset.card eq)

/-- If the dimension exceeds twice the radius by more than the number
of column types, a ball avoids the entire forbidden set. -/
theorem cube_avoid {r : ℕ} (S : Finset (CubeWord m)) (h : 2 * r + 2 ^ S.card < m) :
    ∃ x : CubeWord m, Disjoint (cubeBall r x) S := by
  obtain ⟨x, hx⟩ := cube_center S
  refine ⟨x, Finset.disjoint_left.mpr ?_⟩
  intro y hy hys
  have := hx y hys
  have := mem_cubeBall.mp hy
  omega

theorem cube_selector_lower {r k : ℕ} (gap : 2 * r + 2 ^ k < m)
    (diameter : (cubeGraph m r).indepNum ≤ cubeVolume m r)
    (S : Finset (CubeWord m)) (hS : SelectorHits (cubeGraph m r) S) :
    k + 1 ≤ S.card := by
  by_contra hn
  have hpow : 2 ^ S.card ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨x, hx⟩ := cube_avoid (r := r) S (by omega)
  have hi := cubeBall_indep r x
  have he : (cubeBall r x).card = (cubeGraph m r).indepNum :=
    le_antisymm hi.card_le_indepNum (diameter.trans_eq (cubeBall_card r x).symm)
  obtain ⟨y, hy, hys⟩ := hS _ ⟨hi, he⟩
  exact Finset.disjoint_left.mp hx hy hys

/-- The only remaining numerical hypotheses are the diameter theorem
and the strict volume margin. -/
theorem cube_block {r : ℕ} (gap : 2 * r + 2 ^ 35 < m)
    (diameter : (cubeGraph m r).indepNum ≤ cubeVolume m r)
    (volume : 2 ^ m < cubeVolume m r * 3) :
    Nonempty (Block (CubeWord m × Fin 3) (fiberGraph (cubeGraph m r))
      ((cubeGraph m r).indepNum * 3) 4 1) := by
  have dense : ThirdDense (cubeGraph m r) := by
    apply thirdDense_of_cover Finset.univ (cubeBall r) (fun i _ => cubeBall_indep r i)
    intro x
    have eq : (Finset.univ.filter fun i => x ∈ cubeBall r i) = cubeBall r x := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cubeBall, cubeDist_comm i x]
    rw [eq, cubeBall_card, Finset.card_univ]
    simpa [CubeWord] using volume
  have le := (cubeBall_indep r (fun _ : Fin m => false)).card_le_indepNum
  rw [cubeBall_card] at le
  have hpos : 0 < 2 ^ m := Nat.pow_pos (by decide)
  exact fiber_block dense (by omega) (cube_selector_lower gap diameter)

end AlonThree
