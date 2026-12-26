module
public import PGiantBridge
@[expose] public section
/-! Inserting a single edge between different core components preserves the
live vertex set and creates a bridge with both endpoint degrees at least three. -/
namespace Par.Bridge
open KS KSRandom Finset Filter Topology Pin KSDouble
noncomputable section
open scoped Classical
variable {n L : ℕ} {p c : ℝ}
local notation "V" => Fin n

def src (s : Board n) (i j : V) :=
  i ∈ W s ∧ j ∈ W s ∧ j ∉ part (U.net s) i
def dst (s : Board n) (i j : V) :=
  i ∈ W s ∧ j ∈ W s ∧ mark s i j

private theorem degree_jump {s : Board n} {i j : V}
    (hi : i ∈ W s) (hj : j ∈ W s) (ne : i ≠ j) (no : ¬ U.net s i j)
    (live : W (insert (U.key i j) s) = W s) :
    3 ≤ deg (insert (U.key i j) s) i := by
  have low : (∑ k ∈ W s, (ind (U.net s i k) + ind (k = j))) ≤
      ∑ k ∈ W s, ind (U.net (insert (U.key i j) s) i k) := by
    apply sum_le_sum
    intro k _
    by_cases a : k = j
    · subst k; simp [ind,U.net,ne,show U.key i j ∉ s from fun h => no ⟨ne,h⟩]
    rw [ind_no a,add_zero]
    by_cases b : U.net s i k
    · rw [ind_yes b,ind_yes (show U.net (insert (U.key i j) s) i k from
        ⟨b.1,mem_insert_of_mem b.2⟩)]
    rw [ind_no b]
    exact (ind_bounds _).1
  have t : (∑ k ∈ W s, ind (k = j)) = 1 := by
    rw [sum_eq_single_of_mem j hj,ind_yes rfl]
    exact fun _ _ e => ind_no e
  rw [sum_add_distrib,t] at low
  have a := deg_ge s hi
  unfold deg at a ⊢
  rw [live]
  linarith
private theorem part_mem {T : Type} [Fintype T] [DecidableEq T] (E : T → T → Prop) (i j : T)
    (hj : j ∈ KS.live (core E)) (h : ∀ A : Finset T, i ∈ A →
      (∀ u v, core E u v → u ∈ A → v ∈ A) → j ∈ A) : j ∈ part E i :=
  mem_filter.mpr ⟨hj,h⟩


theorem add {s : Board n} {i j : V} (h : src s i j) :
    dst (insert (U.key i j) s) i j := by
  obtain ⟨hi,hj,d⟩ := h
  have sep : ¬∀ A : Finset V, i ∈ A →
      (∀ u v, core (U.net s) u v → u ∈ A → v ∈ A) → j ∈ A :=
    fun a => d (part_mem _ _ _ hj a)
  push Not at sep
  obtain ⟨A,ia,cl,ja⟩ := sep
  have ne : i ≠ j := by rintro rfl; exact ja ia
  have no (u) (hu : u ∈ W s) (v) (hv : v ∈ W s) (ua : u ∈ A) (va : v ∉ A) :
      ¬ U.net s u v := by
    intro e
    apply va (cl u v _ ua)
    rw [core_inside (U.sym s) (L:=W s) rfl]
    exact ⟨e,hu,hv⟩
  have none := no i hi j hj ia ja
  have l : W (insert (U.key i j) s) = W s := by
    apply Pin.add_edge
    rcases ne.lt_or_gt with lt|lt
    · rw [U.key,min_eq_left lt.le,max_eq_right lt.le]
      exact ⟨lt,hi,hj⟩
    rw [U.key,min_eq_right lt.le,max_eq_left lt.le]
    exact ⟨lt,hj,hi⟩
  have rev := degree_jump hj hi ne.symm (fun a => none (U.sym s j i a))
  rw [U.key_comm j i] at rev
  refine ⟨l.symm ▸ hi,l.symm ▸ hj,⟨ne,mem_insert_self _ _⟩,degree_jump hi hj ne none l,
    rev l,A,ia,ja,?_⟩
  rw [l]
  intro u hu v hv ua va e
  have a := (mem_insert.mp e.2).resolve_right fun m => no _ hu _ hv ua va ⟨e.1,m⟩
  exact ((URect.key_eq _ _ _ _).mp a).resolve_right fun eq => ja (eq.1 ▸ ua)

private theorem one_edge (hp : 0 ≤ p) (hq : p ≤ 1) (i j : V) :
    p*avg p (fun s => ind (src s i j)) ≤ avg p (fun s => ind (dst s i j)) := by
  let e := U.key i j
  rw [← avg_mul,← resample p {e} (fun s => ind (dst s i j))]
  apply avg_mono hp hq
  intro s
  conv_lhs => rw [← KSLocal.avg_edge p e,← avg_mul_right]
  apply avg_mono hp hq
  intro t
  by_cases a : e ∈ t ∧ src s i j
  · have eq : mix {e} s t = insert e s := by
      ext k; by_cases b : k = e <;> simp [b,a.1]
    rw [eq,ind_yes a.1,ind_yes a.2,ind_yes (add a.2),one_mul]
  by_cases b : e ∈ t
  · rw [ind_no (show ¬src s i j from fun c => a ⟨b,c⟩),mul_zero]
    exact (ind_bounds _).1
  rw [ind_no b,zero_mul]
  exact (ind_bounds _).1

def away (s : Board n) := ∑ i, ∑ j, ind (src s i j)

theorem resampling (hp : 0 ≤ p) (hq : p ≤ 1) :
    p*avg p (away (n:=n)) ≤ avg p (fun s : Board n => total (W s) (W s) (marked s)) := by
  have eq (s : Board n) : total (W s) (W s) (marked s) = ∑ i, ∑ j, ind (dst s i j) := by
    unfold total marked
    symm
    rw [← sum_subset (subset_univ (W s)) (fun i _ a => sum_eq_zero fun _ _ =>
      ind_no (show ¬dst s i _ from fun h => a h.1))]
    apply sum_congr rfl
    intro i hi
    rw [← sum_subset (subset_univ (W s)) (fun j _ a =>
      ind_no (show ¬dst s i j from fun h => a h.2.1))]
    exact sum_congr rfl fun j hj => by simp [dst,hi,hj]
  unfold away
  simp only [eq,avg_sum,mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => one_edge hp hq i j

theorem away_lower {ε : ℝ} (he : 0 < ε) (s : Board n) :
    ind (¬((W s).card:ℝ) ≤ big (U.net s) + ε*n) * (ε*n)^2 ≤ away s := by
  unfold away
  by_cases h : ((W s).card:ℝ) ≤ big (U.net s) + ε*n
  · rw [ind_no (not_not.mpr h),zero_mul]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => (ind_bounds _).1
  rw [ind_yes h,one_mul,sq]
  have w : ε*n ≤ ((W s).card:ℝ) :=
    le_trans (le_add_of_nonneg_left (by positivity)) (le_of_not_ge h)
  apply le_trans (b:= ∑ _ ∈ W s, ε*n)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right w (by positivity)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (W s)) fun _ _ _ =>
    sum_nonneg fun _ _ => (ind_bounds _).1)
  apply sum_le_sum
  intro i hi
  let X := W s \ part (U.net s) i
  have lb : (part (U.net s) i).card ≤ big (U.net s) :=
    le_sup (f:=fun u => (part (U.net s) u).card) (mem_univ i)
  have ub : ((W s).card:ℝ) ≤ X.card + (part (U.net s) i).card := by
    have t : W s ⊆ X ∪ part (U.net s) i := by
      intro j hj
      by_cases a : j ∈ part (U.net s) i
      · exact mem_union_right _ a
      exact mem_union_left _ (mem_sdiff.mpr ⟨hj,a⟩)
    exact_mod_cast (card_le_card t).trans (card_union_le _ _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ X) (fun _ _ _ => (ind_bounds _).1))
  have eq (j) (hj : j ∈ X) : ind (src s i j) = 1 :=
    ind_yes ⟨hi,mem_sdiff.mp hj⟩
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_one]
  linarith [Nat.cast_le (α:=ℝ) |>.mpr lb]
end
end Par.Bridge
