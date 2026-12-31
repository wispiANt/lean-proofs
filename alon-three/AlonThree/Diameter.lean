module

public import AlonThree.Cube
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The even diameter theorem for the binary cube

We compress toward a zero first bit. For either prescribed value at a
second coordinate, move a word starting in one by flipping both bits
when the destination is absent. This signed swap can only increase the
distance to a word agreeing at both coordinates. The simultaneous move
or its already present image controls exactly that case.
-/

namespace AlonThree
namespace Diameter

variable {m r : ℕ}

def Small (r : ℕ) (F : Finset (CubeWord m)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, cubeDist x y ≤ 2 * r

theorem dist_sum (x y : CubeWord m) :
    cubeDist x y = ∑ j, if x j ≠ y j then 1 else 0 := by
  rw [cubeDist, Finset.card_eq_sum_ones, Finset.sum_filter]

def flip (i : Fin m) (x : CubeWord (m+1)) : CubeWord (m+1) :=
  fun j => if j = 0 ∨ j = i.succ then !x j else x j

@[simp] theorem flip_zero (i : Fin m) (x : CubeWord (m+1)) :
    flip i x 0 = !x 0 := by simp [flip]

@[simp] theorem flip_twice (i : Fin m) (x : CubeWord (m+1)) :
    flip i (flip i x) = x := by
  funext j
  unfold flip
  split <;> simp

@[simp] theorem flip_dist (i : Fin m) (x y : CubeWord (m+1)) :
    cubeDist (flip i x) (flip i y) = cubeDist x y := by
  rw [dist_sum, dist_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold flip
  split <;> simp

theorem flip_count (i : Fin m) (x y : CubeWord (m+1)) :
    cubeDist (flip i x) y + (if x 0 ≠ y 0 then 2 else 0) +
      (if x i.succ ≠ y i.succ then 2 else 0) = cubeDist x y + 2 := by
  let d (a b : Bool) : ℕ := if a ≠ b then 1 else 0
  have point (j : Fin (m+1)) :
      d (flip i x j) (y j) + (if j = 0 then 2 * d (x 0) (y 0) else 0) +
          (if j = i.succ then 2 * d (x i.succ) (y i.succ) else 0) =
        d (x j) (y j) + (if j = 0 then 1 else 0) + (if j = i.succ then 1 else 0) := by
    by_cases hz : j = 0
    · subst j
      simp [d, Ne.symm i.succ_ne_zero]
      cases x 0 <;> cases y 0 <;> decide
    by_cases hi : j = i.succ
    · subst j
      simp [flip, d]
      cases x i.succ <;> cases y i.succ <;> decide
    simp [flip, hz, hi]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => point j)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  unfold d at h
  rw [dist_sum, dist_sum]
  split_ifs at h ⊢ <;> omega

def move (F : Finset (CubeWord (m+1))) (i : Fin m) (b : Bool)
    (x : CubeWord (m+1)) : CubeWord (m+1) :=
  if x 0 = true ∧ x i.succ = b ∧ flip i x ∉ F then flip i x else x

variable {F : Finset (CubeWord (m+1))}

theorem move_inj (i : Fin m) (b : Bool) : Set.InjOn (move F i b) F := by
  intro x hx y hy e
  unfold move at e
  split_ifs at e with h k k
  · simpa using congrArg (flip i) e
  · exact (h.2.2 (e.symm ▸ hy)).elim
  · exact (k.2.2 (e ▸ hx)).elim
  · exact e

theorem move_small (h : Small r F) (i : Fin m) (b : Bool) :
    Small r (F.image (move F i b)) := by
  have one (x y : CubeWord (m+1)) (hx : x ∈ F) (hy : y ∈ F)
      (a : x 0 = true ∧ x i.succ = b ∧ flip i x ∉ F)
      (c : ¬ (y 0 = true ∧ y i.succ = b ∧ flip i y ∉ F)) :
      cubeDist (flip i x) y ≤ 2 * r := by
    have old := h x hx y hy
    have count := flip_count i x y
    by_cases eq : x 0 = y 0 ∧ x i.succ = y i.succ
    · have mem : flip i y ∈ F := by
        by_contra hn
        exact c ⟨eq.1.symm.trans a.1, eq.2.symm.trans a.2.1, hn⟩
      rw [← flip_dist i (flip i x) y, flip_twice]
      exact h x hx _ mem
    · split_ifs at count <;> first | omega | tauto
  intro u hu v hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
  unfold move
  split_ifs with a c c
  · simpa using h x hx y hy
  · exact one x y hx hy a c
  · rw [cubeDist_comm]; exact one y x hy hx c a
  · exact h x hx y hy

def score (F : Finset (CubeWord (m+1))) : ℕ :=
  ∑ x ∈ F, if x 0 = true then 1 else 0

theorem compress (h : Small r F) :
    ∃ A : Finset (CubeWord (m+1)), Small r A ∧ A.card = F.card ∧
      ∀ x ∈ A, x 0 = true → ∀ i : Fin m, flip i x ∈ A := by
  classical
  have hex : ∃ n : ℕ, ∃ A, Small r A ∧ A.card = F.card ∧
      score (m := m) A = n := ⟨_, F, h, rfl, rfl⟩
  obtain ⟨A, ha, hac, hs⟩ := Nat.find_spec hex
  refine ⟨A, ha, hac, ?_⟩
  intro x hx hx0 i
  by_contra hne
  let f := move A i (x i.succ)
  have le : Nat.find hex ≤ score (A.image f) :=
    Nat.find_min' hex ⟨_, move_small ha i (x i.succ),
      (Finset.card_image_of_injOn (move_inj i _)).trans hac, rfl⟩
  rw [← hs, score, score, Finset.sum_image (show Set.InjOn f A from move_inj i _)] at le
  apply (not_lt_of_ge le)
  apply Finset.sum_lt_sum
  · intro y _
    unfold f move
    split
    · rename_i hy
      simp [hy.1]
    · exact le_rfl
  · exact ⟨x, hx, by simp [f, move, hx0, hne]⟩

def cons (b : Bool) (x : CubeWord m) : CubeWord (m+1) := Fin.cons b x

@[simp] theorem cons_zero (b : Bool) (x : CubeWord m) : cons b x 0 = b :=
  Fin.cons_zero _ _

@[simp] theorem cons_succ (b : Bool) (x : CubeWord m) (i : Fin m) :
    cons b x i.succ = x i := Fin.cons_succ _ _ _

theorem dist_cons (a b : Bool) (x y : CubeWord m) :
    cubeDist (cons a x) (cons b y) = (if a ≠ b then 1 else 0) + cubeDist x y := by
  rw [dist_sum, dist_sum, Fin.sum_univ_succ]
  simp only [cons_zero, cons_succ]

def slice (F : Finset (CubeWord (m+1))) (b : Bool) : Finset (CubeWord m) :=
  Finset.univ.filter fun x => cons b x ∈ F

@[simp] theorem mem_slice {x : CubeWord m} {b : Bool} :
    x ∈ slice F b ↔ cons b x ∈ F := by simp [slice]

theorem slice_count (F : Finset (CubeWord (m+1))) :
    F.card = (slice F false).card + (slice F true).card := by
  have cnt (b : Bool) : (F.filter fun x => x 0 = b).card = (slice F b).card := by
    symm
    apply Finset.card_bij (fun x _ => cons b x)
    · exact fun x hx => Finset.mem_filter.mpr ⟨mem_slice.mp hx, cons_zero _ _⟩
    · intro x _ y _ he
      funext j
      simpa using congrFun he j.succ
    · intro x hx
      obtain ⟨ha, he⟩ := Finset.mem_filter.mp hx
      have e : cons b (Fin.tail x) = x := by rw [← he]; exact Fin.cons_self_tail _
      exact ⟨Fin.tail x, mem_slice.mpr (e.symm ▸ ha), e⟩
  rw [← cnt, ← cnt]
  simpa using (Finset.card_filter_add_card_filter_not (s := F) (fun x => x 0 = false)).symm

theorem slice_step (h : Small (r+1) F) (hm : 2 * (r+1) < m)
    (closed : ∀ x ∈ F, x 0 = true → ∀ i : Fin m, flip i x ∈ F) :
    Small (r+1) (slice F false) ∧ Small r (slice F true) := by
  constructor
  · intro x hx y hy
    simpa [dist_cons] using h _ (mem_slice.mp hx) _ (mem_slice.mp hy)
  · intro x hx y hy
    have low : cubeDist x y ≤ 2 * (r+1) := by
      simpa [dist_cons] using h _ (mem_slice.mp hx) _ (mem_slice.mp hy)
    have agree : ∃ i, x i = y i := by
      by_contra hn
      have neq : ∀ i, x i ≠ y i := fun i he => hn ⟨i, he⟩
      simp [cubeDist, neq] at low
      omega
    obtain ⟨i, hi⟩ := agree
    have hh := h _ (closed _ (mem_slice.mp hx) (cons_zero _ _) i) _ (mem_slice.mp hy)
    have eq := flip_count i (cons true x) (cons true y)
    simp [dist_cons, hi] at eq
    omega

def opposite (x : CubeWord m) : CubeWord m := fun i => !x i

@[simp] theorem opposite_twice (x : CubeWord m) : opposite (opposite x) = x := by
  funext i
  simp [opposite]

theorem dist_opposite (x y : CubeWord m) :
    cubeDist x y + cubeDist x (opposite y) = m := by
  rw [dist_sum, dist_sum, ← Finset.sum_add_distrib]
  have point (i : Fin m) : (if x i ≠ y i then 1 else 0) +
      (if x i ≠ opposite y i then 1 else 0) = (1 : ℕ) := by
    unfold opposite
    cases x i <;> cases y i <;> decide
  simp_rw [point]
  simp

theorem boundary (A : Finset (CubeWord m)) (h : Small r A) (hm : m = 2 * r + 1) :
    A.card ≤ cubeVolume m r := by
  let z : CubeWord m := fun _ => false
  let B := cubeBall r z
  have inj : Function.Injective (opposite (m := m)) :=
    Function.LeftInverse.injective (g := opposite) opposite_twice
  have dis : Disjoint A (A.image opposite) := by
    apply Finset.disjoint_left.mpr
    intro y hy hmem
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hmem
    have e := dist_opposite x x
    have zero : cubeDist x x = 0 := by simp [cubeDist]
    have le := h _ hx _ hy
    omega
  have sub : A ∪ A.image opposite ⊆ B ∪ B.image opposite := by
    intro x _
    by_cases le : cubeDist z x ≤ r
    · exact Finset.mem_union_left _ (mem_cubeBall.mpr le)
    · have e := dist_opposite z x
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨opposite x, mem_cubeBall.mpr (by omega), opposite_twice x⟩)
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ inj,
    Finset.card_image_of_injective _ inj] at bound
  change A.card ≤ B.card
  omega

theorem volume_step (m r : ℕ) :
    cubeVolume (m+1) (r+1) = cubeVolume m (r+1) + cubeVolume m r := by
  let z : CubeWord m := fun _ => false
  rw [← cubeBall_card (r+1) (cons false z), slice_count,
      ← cubeBall_card (r+1) z, ← cubeBall_card r z]
  congr 1
  · apply congrArg Finset.card
    ext x
    simp [dist_cons]
  · apply congrArg Finset.card
    ext x
    simp [dist_cons]
    omega

theorem small_zero (A : Finset (CubeWord m)) (h : Small 0 A) :
    A.card ≤ cubeVolume m 0 := by
  have le : A.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    funext i
    by_contra he
    have hpos : 0 < cubeDist x y :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    have hh := h _ hx _ hy
    omega
  let z : CubeWord m := fun _ => false
  have pos : 0 < (cubeBall 0 z).card :=
    Finset.card_pos.mpr ⟨z, mem_cubeBall.mpr (by simp [cubeDist])⟩
  exact le.trans pos

theorem bound (A : Finset (CubeWord m)) (h : Small r A) (hm : 2 * r < m) :
    A.card ≤ cubeVolume m r := by
  induction m generalizing r with
  | zero => omega
  | succ m ih =>
    cases r with
    | zero => exact small_zero A h
    | succ r =>
      by_cases eq : m = 2 * (r+1)
      · exact boundary A h (by omega)
      obtain ⟨B, hb, hc, closed⟩ := compress h
      obtain ⟨h₀, h₁⟩ := slice_step hb (by omega) closed
      rw [← hc, slice_count, volume_step]
      exact Nat.add_le_add (ih _ h₀ (by omega)) (ih _ h₁ (by omega))

end Diameter

/-- Kleitman's binary diameter theorem for diameter at most twice the radius. -/
theorem cube_diameter {m r : ℕ} (h : 2 * r < m) :
    (cubeGraph m r).indepNum = cubeVolume m r := by
  obtain ⟨A, ha⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := cubeGraph m r)
  apply le_antisymm
  · rw [← ha.card_eq]
    refine Diameter.bound _ ?_ h
    intro x hx y hy
    by_cases eq : x = y
    · simp [eq, cubeDist]
    exact le_of_not_gt (ha.isIndepSet hx hy eq)
  · exact (cubeBall_indep r (fun _ : Fin m => false)).card_le_indepNum

/-- Given just the numerical margin on the Hamming ball, the cube yields the
starting block with four messages and tolerance of eight extra deletions. -/
theorem cube_block_of_volume {m r : ℕ} (gap : 2 * r + 2 ^ 35 < m)
    (volume : 2 ^ m < cubeVolume m r * 3) :
    Nonempty (Block (CubeWord m × Fin 3) (fiberGraph (cubeGraph m r))
      ((cubeGraph m r).indepNum * 3) 4 1) :=
  cube_block gap (cube_diameter (by omega)).le volume

end AlonThree
