module
public import Events
public import Holes
public import Incidence
public import Averaged

@[expose] public section
open scoped Classical
open CubePartitions Set
noncomputable section
namespace GKWReflection

variable {d : ℕ}

def small (B : Set (Vertex d)) := gkwCube B 0 ∨ gkwCube B 1
def sqr (B : Set (Vertex d)) := gkwCube B 2
def adj (v : Vertex d) := Finset.univ.image (CubePartitions.flip v)

theorem split_cube : (fun B : Set (Vertex d) => sqr B ∨ small B) = cubeBlock := by
  funext B
  apply propext
  simp only [cubeBlock, sqr, small, Set.mem_insert_iff, Set.mem_singleton_iff]
  grind

theorem not_small (B : Set (Vertex d)) (h : sqr B) : ¬ small B := by
  rintro (h'|h') <;> have := SquareCount.cube_dimension_unique h h' <;> omega

theorem w_square (t : ℝ) (B : Set (Vertex d)) (h : sqr B) : cubeWeight t B = 1 :=
  ite_eq_right fun hz => not_small B h (.inl hz)

theorem singleton_cube (v : Vertex d) : gkwCube {v} 0 :=
  CubeWeighted.cube_zero_iff.mpr ⟨v,rfl⟩

theorem w_single (t : ℝ) (v : Vertex d) : cubeWeight t {v} = t := ite_eq_left (singleton_cube v)

theorem adj_ne (v : Vertex d) : v ∉ adj v := by
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  exact rev_ne (v i) ((flip_eq v i).symm.trans (congrFun hi i))

theorem w_adj (t : ℝ) (v : Vertex d) (u : Vertex d) (hu : u ∈ adj v) :
    cubeWeight t {v,u} = 1 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  apply ite_eq_right
  intro h
  have := SquareCount.cube_dimension_unique h (edge_cube v i)
  omega

theorem adj_card (v : Vertex d) : (adj v).card = d := by
  simp [adj, Finset.card_image_of_injective _ (flip_injective v)]

theorem small_iff (v : Vertex d) (B : Set (Vertex d)) (hv : v ∈ B) :
    small B ↔ B = {v} ∨ ∃ j ∈ adj v, B = {v,j} := by
  rw [small, edge_iff B v hv]
  constructor
  · rintro (h|⟨i,rfl⟩)
    · obtain ⟨x,rfl⟩ := CubeWeighted.cube_zero_iff.mp h
      exact .inl (by rw [show v = x from hv])
    · exact .inr ⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩
  · rintro (rfl|⟨j,hj,rfl⟩)
    · exact .inl (singleton_cube v)
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
      exact .inr ⟨i,rfl⟩

theorem small_cube (B : Set (Vertex d)) (h : small B) : cubeBlock B := by
  rw [← split_cube]; exact .inr h

def H (d r : ℕ) (t : ℝ) :=
  if h : ∃ B : Set (Vertex d), gkwCube B r then holeZ t h.choose else 0

theorem hole_eq {r : ℕ} (t : ℝ) {B : Set (Vertex d)} (h : gkwCube B r) :
    holeZ t B = H d r t := by
  have e : ∃ C : Set (Vertex d), gkwCube C r := ⟨_,h⟩
  rw [H,dite_eq_left e]
  exact cube_symmetric t h e.choose_spec

theorem H_nn (d r : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ H d r t := by
  unfold H
  split
  · apply Finset.sum_nonneg
    intro P _
    rw [wt_cube]
    positivity
  · exact le_rfl

theorem cube_total (d : ℕ) (t : ℝ) :
    cubeZ t (univ : Set (Vertex d)) = CubeWeighted.Z d t := by
  unfold cubeZ Z
  simp_rw [wt_cube]
  rfl

theorem available_eq (v : Vertex d) (t : ℝ) :
    availableMass sqr small (cubeWeight t) univ v = t*H d 0 t+d*H d 1 t := by
  unfold availableMass
  rw [split_cube]
  change avail cubeBlock small _ _ _ = _
  rw [avail_expand cubeBlock small _ t adj small_cube adj_ne small_iff (w_single t)
    (w_adj t) _ _ (mem_univ v)]
  have hv : Z cubeBlock (cubeWeight t) (univ \ {v}) = H d 0 t :=
    hole_eq t (singleton_cube v)
  rw [hv]
  congr 1
  calc
    _ = ∑ _ ∈ adj v, H d 1 t := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
      rw [ite_eq_left (mem_univ _), show (univ \ {v}) \ {CubePartitions.flip v i} = univ \ ({v,CubePartitions.flip v i} : Set (Vertex d)) by ext; simp]
      exact hole_eq t (edge_cube v i)
    _ = _ := by simp [adj_card]

theorem mixed_le (v : Vertex d) {t : ℝ} (ht : 0 ≤ t) (u : Vertex d) (hu : u ∈ adj v) :
    mixedMass sqr small (cubeWeight t) univ v u ≤
      t*(t*H d 1 t + d*Real.sqrt (H d 1 t * H d 2 t)) := by
  have ne : v ≠ u := fun h => adj_ne v (h ▸ hu)
  unfold mixedMass
  rw [split_cube, mixed_expand cubeBlock small _ _ _ ne (small_cube _ (.inl (singleton_cube u))),
    w_single, avail_expand cubeBlock small _ t adj small_cube adj_ne small_iff (w_single t)
      (w_adj t) (univ \ {u}) v ⟨mem_univ _,ne⟩]
  apply mul_le_mul_of_nonneg_left _ ht
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  have e : (univ \ {CubePartitions.flip v i}) \ {v} = univ \ ({v, CubePartitions.flip v i} : Set (Vertex d)) := by
    ext; simp; tauto
  rw [e, show Z cubeBlock (cubeWeight t) (univ \ {v,CubePartitions.flip v i}) = H d 1 t from
    hole_eq t (edge_cube v i)]
  apply add_le_add_right
  calc
    _ ≤ ∑ _ ∈ adj v, Real.sqrt (H d 1 t * H d 2 t) := by
      apply Finset.sum_le_sum
      intro k hk
      split_ifs with h
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hk
        have hij : i ≠ j := fun eq => h.2 (by rw [eq]; rfl)
        have ee : ((univ \ {v,CubePartitions.flip v i}) \ {CubePartitions.flip v j}) =
            univ \ ({v,CubePartitions.flip v i,CubePartitions.flip v j} : Set (Vertex d)) := by ext; simp; tauto
        rw [ee]
        have hr := holeZ_three_sq_le t v i j hij
        rw [hole_eq t (edge_cube v i), hole_eq t (square_cube v i j hij)] at hr
        exact Real.le_sqrt_of_sq_le hr
      · exact Real.sqrt_nonneg _
    _ = _ := by simp [adj_card]

theorem raw_lower (v : Vertex d) {t : ℝ} (ht : 0 < t) :
    t*(t*H d 0 t+d*H d 1 t)^2 ≤ H d 0 t *
    ((t^2+1)*(t*H d 0 t+d*H d 1 t)+d*(t*(t*H d 1 t+d*Real.sqrt (H d 1 t*H d 2 t)))) := by
  have hz : ∀ U : Set (Vertex d), 0 < Z small (cubeWeight t) U :=
    Z_pos _ _ (fun i => .inl (singleton_cube i)) (fun i => by rw [w_single]; exact ht)
      (fun B _ => by unfold cubeWeight; split <;> positivity)
  have a := averaged sqr small (cubeWeight t) not_small (w_square t) t ht adj adj_ne
    small_iff (w_single t) (w_adj t) hz univ v (mem_univ _)
  rw [available_eq, split_cube, show Z cubeBlock (cubeWeight t) (univ \ {v}) =
    H d 0 t from hole_eq t (singleton_cube v)] at a
  apply a.trans
  apply mul_le_mul_of_nonneg_left _ (H_nn _ _ ht.le)
  apply add_le_add_right
  have h := Finset.sum_le_sum (s := adj v) (mixed_le v ht.le)
  simpa only [Finset.sum_const, nsmul_eq_mul, adj_card] using h

theorem raw_total (v : Vertex d) (t : ℝ) : CubeWeighted.Z d t =
    (t*H d 0 t+d*H d 1 t)+(d.choose 2 : ℝ)*H d 2 t := by
  rw [← available_eq v t, ← cube_total]
  unfold availableMass
  rw [split_cube]
  change Z cubeBlock _ _ = avail cubeBlock small _ _ _ + _
  rw [Z_through _ _ _ v (mem_univ _), avail_through _ _ _ _ _ small_cube]
  let S := {B : Set (Vertex d) | small B ∧ v ∈ B ∧ B ⊆ univ}.toFinset
  have eq : {B : Set (Vertex d) | cubeBlock B ∧ v ∈ B ∧ B ⊆ univ}.toFinset =
      S ∪ SquarePacking.through v := by
    ext B
    simp only [S, Finset.mem_union, Set.mem_toFinset, Set.mem_ofPred_eq,
      SquarePacking.mem_through, ← split_cube, sqr, Set.subset_univ]
    tauto
  have dis : Disjoint S (SquarePacking.through v) := by
    exact Finset.disjoint_left.mpr fun B hb hc =>
      not_small B (SquarePacking.mem_through.mp hc).1 (Set.mem_toFinset.mp hb).1
  rw [eq, Finset.sum_union dis]
  congr 1
  calc
    _ = ∑ _ ∈ SquarePacking.through v, H d 2 t := by
      refine Finset.sum_congr rfl fun B hb => ?_
      have h := (SquarePacking.mem_through.mp hb).1
      rw [w_square t B h, one_mul]
      exact hole_eq t h
    _ = _ := by simp [SquarePacking.through_card]
