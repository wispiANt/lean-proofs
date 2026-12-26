module
public import PGiantSmall
@[expose] public section

/-! In the live core count only bridges with both endpoints of degree ≥ 3.
Split recursively at these bridges. On each remaining block either three
edges leave it, or it carries at least as many edges as vertices. -/
namespace Par.Bridge
open KS KSRandom Finset Filter Topology Pin KSDouble
noncomputable section
open scoped Classical
variable {n L : ℕ} {p c : ℝ}
local notation "V" => Fin n

def deg (s : Board n) (i : V) := ∑ j ∈ W s, ind (U.net s i j)

def mark (s : Board n) (i j : V) :=
  U.net s i j ∧ 3 ≤ deg s i ∧ 3 ≤ deg s j ∧
  ∃ A : Finset V, i ∈ A ∧ j ∉ A ∧ ∀ u ∈ W s, ∀ v ∈ W s, u ∈ A → v ∉ A →
    U.net s u v → u = i ∧ v = j

def total (X Y : Finset V) (f : V → V → ℝ) := ∑ i ∈ X, ∑ j ∈ Y, f i j

def arrows (s : Board n) (i j : V) := ind (U.net s i j)

def marked (s : Board n) (i j : V) := ind (mark s i j)

def tax (L : ℕ) (s : Board n) (i : V) := 3 + 3*(L:ℝ)*ind (dense L s i)

theorem arrows_card (s : Board n) (X : Finset V) :
    total X X (arrows s) = 2*(cells s X).card := by
  unfold total arrows
  rw [ULocal.ordered_sum _ _ (by intro i; exact ind_no (U.irr s i))]
  have eq : (2:ℝ)*(cells s X).card = ∑ _ ∈ cells s X, (2:ℝ) := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
  conv_rhs => rw [eq,cells,sum_filter]
  apply sum_congr rfl
  rintro ⟨x,y⟩ h
  have lt : x < y := (mem_filter.mp h).2
  have k : U.key x y = (x,y) := by rw [U.key,min_eq_left lt.le,max_eq_right lt.le]
  by_cases b : (x,y) ∈ s <;> simp [U.net,U.key_comm y x,k,lt.ne,lt.ne',ind,b]; norm_num

theorem deg_ge (s : Board n) {i : V} (hi : i ∈ W s) : 2 ≤ deg s i := by
  obtain ⟨x,hx,y,hy,ne,ex,ey⟩ := core_min (U.sym s) rfl i hi
  have t : ({x,y} : Finset V) ⊆ W s := insert_subset hx (singleton_subset_iff.mpr hy)
  unfold deg
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg t (fun _ _ _ => (ind_bounds _).1))
  rw [sum_insert (by simp [ne]),sum_singleton,ind_yes ex,ind_yes ey]
  norm_num

private theorem base (s : Board n) (L : ℕ) (X : Finset V) (sub : X ⊆ W s)
    (high : ∃ i ∈ X, 3 ≤ deg s i) :
    (L:ℝ)*(3 + total X X (arrows s)) ≤ L*(∑ i ∈ X, deg s i) + ∑ i ∈ X, tax L s i := by
  obtain ⟨i,hi,hg⟩ := high
  have pos j : 0 ≤ tax L s j :=
    add_nonneg (by norm_num) (mul_nonneg (by positivity) (ind_bounds _).1)
  by_cases sparse : (cells s X).card < X.card
  · have d : (∑ j ∈ X, ((2:ℝ) + ind (j = i))) ≤ ∑ j ∈ X, deg s j := by
      apply sum_le_sum
      intro j hj
      by_cases e : j = i
      · subst j; rw [ind_yes rfl]; linarith
      rw [ind_no e,add_zero]
      exact deg_ge s (sub hj)
    have v : (∑ j ∈ X, ind (j = i)) = 1 := by
      rw [sum_eq_single_of_mem i hi,ind_yes rfl]
      exact fun _ _ ne => ind_no ne
    rw [sum_add_distrib,v,sum_const,nsmul_eq_mul] at d
    have h : ((cells s X).card:ℝ) + 1 ≤ X.card := by exact_mod_cast sparse
    apply le_add_of_le_of_nonneg _ (sum_nonneg fun j _ => pos j)
    rw [arrows_card]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have mono : total X X (arrows s) ≤ ∑ i ∈ X, deg s i :=
    sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => (ind_bounds _).1
  rw [mul_add,add_comm]
  refine add_le_add (mul_le_mul_of_nonneg_left mono (by positivity)) ?_
  by_cases big : L ≤ X.card
  · have t : (L:ℝ) ≤ X.card := by exact_mod_cast big
    refine le_trans ?_ (sum_le_sum (s:=X) (f:=fun _ => (3:ℝ)) ?_)
    · rw [sum_const,nsmul_eq_mul]; linarith
    intro j _
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (ind_bounds _).1)
  have t : dense L s i := ⟨X,hi,lt_of_not_ge big,le_of_not_gt sparse⟩
  refine le_trans ?_ (single_le_sum (fun j _ => pos j) hi)
  rw [tax,ind_yes t]; linarith

private theorem split (f : V → V → ℝ) {A B X : Finset V} (h : X = A ∪ B)
    (d : Disjoint A B) :
    total X X f = total A A f + total B B f + total A B f + total B A f := by
  simp only [h,total,sum_union d,sum_add_distrib]
  ring

private theorem cross {s : Board n} {A B : Finset V} {i j : V}
    (hi : i ∈ A) (hj : j ∈ B)
    (unique : ∀ u ∈ A, ∀ v ∈ B, U.net s u v → u = i ∧ v = j)
    (f : V → V → Prop) (h : ∀ x y, f x y → U.net s x y) :
    total A B (fun u v => ind (f u v)) ≤ 1 := by
  unfold total
  rw [sum_eq_single_of_mem i hi, sum_eq_single_of_mem j hj]
  · exact (ind_bounds _).2
  · exact fun v hv ne => ind_no fun e => ne (unique i hi v hv (h _ _ e)).2
  exact fun u hu ne => sum_eq_zero fun v hv => ind_no fun e => ne (unique u hu v hv (h _ _ e)).1

private theorem split_le {s : Board n} {A B X : Finset V} {i j : V}
    (hi : i ∈ A) (hj : j ∈ B) (x : X = A ∪ B) (d : Disjoint A B)
    (unique : ∀ u ∈ A, ∀ v ∈ B, U.net s u v → u = i ∧ v = j)
    (f : V → V → Prop) (h : ∀ x y, f x y → U.net s x y) :
    let g := fun u v => ind (f u v)
    total X X g ≤ total A A g + total B B g + 2 := by
  dsimp only
  rw [split _ x d]
  have r : ∀ u ∈ B, ∀ v ∈ A, U.net s u v → u = j ∧ v = i :=
    fun u hu v hv e => (unique _ hv _ hu (U.sym s u v e)).symm
  linarith [cross hi hj unique f h,cross hj hi r f h]

private theorem rec_bound (s : Board n) (L : ℕ) (X : Finset V) (sub : X ⊆ W s)
    (high : ∃ i ∈ X, 3 ≤ deg s i) :
    (L:ℝ)*(3 + total X X (arrows s) + total X X (marked s)/2) ≤
      L*(∑ i ∈ X, deg s i) + ∑ i ∈ X, tax L s i := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases t : ∃ i ∈ X, ∃ j ∈ X, mark s i j
    swap
    · have eq : total X X (marked s) = 0 :=
        sum_eq_zero fun i hi => sum_eq_zero fun j hj => ind_no fun e => t ⟨i,hi,j,hj,e⟩
      rw [eq,zero_div,add_zero]
      exact base s L X sub high
    obtain ⟨i,hi,j,hj,_,di,dj,C,ic,jc,only⟩ := t
    let A := X ∩ C
    let B := X \ C
    have ai : i ∈ A := mem_inter.mpr ⟨hi,ic⟩
    have bj : j ∈ B := mem_sdiff.mpr ⟨hj,jc⟩
    have ax : A ⊆ X := inter_subset_left
    have bx : B ⊆ X := sdiff_subset
    have aa : A ⊂ X := ⟨ax,fun h => jc (mem_inter.mp (h hj)).2⟩
    have bb : B ⊂ X := ⟨bx,fun h => (mem_sdiff.mp (h hi)).2 ic⟩
    have d : Disjoint A B := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp a).2
    have x : X = A ∪ B := by ext; simp [A,B]
    have u : ∀ a ∈ A, ∀ b ∈ B, U.net s a b → a = i ∧ b = j :=
      fun _ ha _ hb => only _ (sub (ax ha)) _ (sub (bx hb)) (mem_inter.mp ha).2 (mem_sdiff.mp hb).2
    have ar : total X X (arrows s) ≤ total A A (arrows s) + total B B (arrows s) + 2 :=
      split_le ai bj x d u (U.net s) (fun _ _ e => e)
    have ma : total X X (marked s) ≤ total A A (marked s) + total B B (marked s) + 2 :=
      split_le ai bj x d u (mark s) (fun _ _ e => e.1)
    have a := ih A aa (ax.trans sub) ⟨i,ai,di⟩
    have b := ih B bb (bx.trans sub) ⟨j,bj,dj⟩
    conv_rhs => simp only [x,sum_union d]
    linarith only [a,b,mul_le_mul_of_nonneg_left ar (Nat.cast_nonneg L : (0:ℝ) ≤ L),
      mul_le_mul_of_nonneg_left ma (Nat.cast_nonneg L : (0:ℝ) ≤ L)]

theorem bridge_bound (s : Board n) (L : ℕ) :
    L * total (W s) (W s) (marked s) ≤
      6*(n:ℝ) + 6*L*(∑ i, ind (dense L s i)) := by
  have nn : 0 ≤ ∑ i : V, ind (dense L s i) := sum_nonneg fun _ _ => (ind_bounds _).1
  by_cases h : ∃ i ∈ W s, 3 ≤ deg s i
  swap
  · have z : total (W s) (W s) (marked s) = 0 :=
      sum_eq_zero fun i hi => sum_eq_zero fun j _ =>
        ind_no (show ¬mark s i j from fun t => h ⟨i,hi,t.2.1⟩)
    rw [z,mul_zero]
    positivity
  have e := rec_bound s L (W s) Subset.rfl h
  have a : total (W s) (W s) (arrows s) = ∑ i ∈ W s, deg s i := rfl
  have b : (∑ i ∈ W s, tax L s i) ≤ ∑ i, tax L s i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      add_nonneg (by norm_num) (mul_nonneg (by positivity) (ind_bounds _).1)
  rw [a] at e
  conv_rhs at b => simp only [tax,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin]
  linarith only [e,b,Nat.cast_nonneg L (α:=ℝ)]

end
end Par.Bridge
