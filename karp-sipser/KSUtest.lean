module
public import KSUPred
@[expose] public section
namespace Pin
open Finset KS KSRandom ULocal KSLocal
noncomputable section
variable {V : Type} [Fintype V] [LinearOrder V]
local notation "G" => Finset (V × V)
def graph (A B : Finset V) (s : G) := mask (U.net s) A B
def cut (A B : Finset V) (v : V) (s : G) := graph A B (s \ star v)
theorem cut_eq (A B : Finset V) (s : G) (v : V) :
    cut A B v s = erase (graph A B s) v := by
  funext x y
  simp [cut,erase,row,rev,dropCol,graph,mask,drop_ustar,drop,and_assoc,and_left_comm,and_comm]

def key (v : V) : V ↪ V × V := ⟨U.key v,key_inj v⟩
def miss (v : V) (t : G) (S : Finset V) := Disjoint (S.map (key v)) t
omit [Fintype V] in
theorem miss_iff {v : V} {t : Finset (V × V)} {S : Finset V} :
    miss v t S ↔ ∀ i, U.key v i ∈ t → i ∉ S := by
  rw [miss,disjoint_left]
  constructor
  · exact fun h i a b => h (mem_map.mpr ⟨i,b,rfl⟩) a
  · intro h x hx b
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact h i b hi

def ok (A B : Finset V) (v : V) (t : G) (H : Net V) :=
  v ∉ A ∪ B ∧ miss v t (insert v (A ∪ B)) ∧
  ∀ i j, U.key v i ∈ t → U.key v j ∈ t → i ≠ j → j ∉ conflicts H i

structure Test (F H : Net V) (v : V) (t : G) : Prop where
  cut : erase F v = H
  left : ∀ i, F v i ↔ U.key v i ∈ t
  right : ∀ i, F i v ↔ U.key v i ∈ t
  irr : U.key v v ∉ t
  sep : ∀ i j, U.key v i ∈ t → U.key v j ∈ t → i ≠ j → j ∉ conflicts H i

theorem test {A B : Finset V} {v : V} {s t : G} (h : ok A B v t (cut A B v s)) :
    Test (graph A B (mix (star v) s t)) (cut A B v s) v t := by
  have r (i : V) := miss_iff.mp h.2.1 i
  have m (i : V) : U.key v i ∈ mix (star v) s t ↔ U.key v i ∈ t := by
    have a : U.key v i ∈ star v := by rcases key_cases v i with e|e <;> simp [e]
    simp [a]
  refine ⟨?_,?_,?_,fun a => r v a (mem_insert_self _ _),h.2.2⟩
  · rw [← cut_eq]
    unfold cut graph mask
    rw [drop_ustar,drop_umix,drop_ustar]
  · intro i
    simp only [graph,mask,U.net,m]
    specialize r i
    have := h.1
    grind
  · intro i
    simp only [graph,mask,U.net,U.key_comm i v,m]
    specialize r i
    have := h.1
    grind
variable {F H : Net V} {v : V} {t : Finset (V × V)}

theorem Test.ne (h : Test F H v t) {i} (hi : U.key v i ∈ t) : i ≠ v :=
  fun e => h.irr (e ▸ hi)
theorem Test.f (h : Test F H v t) : v ∈ free F ↔ miss v t (Y H) := by
  simp only [miss_iff,free_test,h.left,h.cut]
  exact ⟨fun g i a => g i a (h.ne a),fun g i a _ => g i a⟩
theorem Test.g (h : Test F H v t) : v ∈ free (rev F) ↔ miss v t (D H) := by
  simp only [miss_iff,free_test',h.right,h.cut]
  exact ⟨fun g i a => g i a (h.ne a),fun g i a _ => g i a⟩
theorem Test.u (h : Test F H v t) :
    v ∈ free F ∩ free (rev F) ↔ miss v t (either H) := by
  simp only [mem_inter,h.f,h.g,miss_iff,either,mem_union]
  grind
theorem Test.b (h : Test F H v t) : v ∈ both F ↔ miss v t (wide H) := by
  rw [both_test (fun e => h.irr ((h.left _).mp e)),h.u,h.cut,miss_iff,miss_iff]
  constructor
  · rintro ⟨a,b⟩ i e
    rw [wide_diag]
    exact fun q => q.elim (fun d => a i e (mem_union_left _ d))
      (b i i ((h.right _).mpr e) ((h.left _).mpr e))
  · intro a
    constructor
    · intro i e q
      exact a i e ((mem_union.mp q).elim (fun d => mem_union_left _ (mem_free.mpr (up _ _ d)))
        (fun y => mem_union_right _ y))
    intro i j x y d
    have ex := (h.right _).mp x
    have ey := (h.left _).mp y
    by_cases ij : i = j
    · subst j
      exact a i ex ((wide_diag _).mpr (.inr d))
    exact h.sep i j ex ey ij (mem_union_left _ (mem_sdiff.mpr ⟨d,fun m =>
      a j ey (mem_union_right _ m)⟩))

theorem Test.touch (h : Test F H v t) (m : 2 ≤ ((D H).map (key v) ∩ t).card) :
    v ∈ nbr F (D F) := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp m
  obtain ⟨ga,x⟩ := mem_inter.mp ha
  obtain ⟨gb,y⟩ := mem_inter.mp hb
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ga
  obtain ⟨j,hj,rfl⟩ := mem_map.mp gb
  have ij : i ≠ j := fun e => ne (congrArg _ e)
  apply touch_of_pair ij ((h.right _).mpr x) ((h.right _).mpr y) (h.ne x) (h.ne y)
  · rwa [h.cut]
  rw [h.cut]
  by_contra bad
  exact h.sep i j x y ij (mem_union_right _ (mem_sdiff.mpr ⟨hj,bad⟩))

variable {p : ℝ}

def fee (p : ℝ) (A B : Finset V) (v : V) (H : Net V) :=
  ind (v ∈ A ∪ B) + ((A.card:ℝ) + B.card + 1)*p + p^2 * accum H

theorem bad_bound (hp : 0 ≤ p) (hq : p ≤ 1) (A B : Finset V) (v : V) (H : Net V) :
    avg p (fun t => ind (¬ok A B v t H)) ≤ fee p A B v H := by
  let S := insert v (A ∪ B)
  let C := fun i => (conflicts H i).erase i
  let f := fun i j (t : G) => ind (U.key v i ∈ t ∧ U.key v j ∈ t)
  have a (t : G) : ind (¬ok A B v t H) ≤ ind (v ∈ A ∪ B) +
      (∑ j ∈ S, ind (U.key v j ∈ t)) + ∑ i, ∑ j ∈ C i, f i j t := by
    have nn (i : V) : 0 ≤ ∑ j ∈ C i, f i j t := sum_nonneg fun j _ => (ind_bounds _).1
    have x := (ind_bounds (v ∈ A ∪ B)).1
    have y : 0 ≤ ∑ j ∈ S, ind (U.key v j ∈ t) := sum_nonneg fun j _ => (ind_bounds _).1
    have z : 0 ≤ ∑ i, ∑ j ∈ C i, f i j t := sum_nonneg fun i _ => nn _
    by_cases e : ok A B v t H
    · rw [ind_no (not_not.mpr e)]; positivity
    rw [ind_yes e]
    unfold ok at e
    rw [miss_iff] at e
    push Not at e
    by_cases b : v ∈ A ∪ B
    · rw [ind_yes b]; linarith
    by_cases q : ∃ i ∈ S, U.key v i ∈ t
    · obtain ⟨i,hi,m⟩ := q
      have a := single_le_sum (s := S) (f := fun i => ind (U.key v i ∈ t))
        (fun _ _ => (ind_bounds _).1) hi
      rw [ind_yes m] at a
      linarith
    obtain ⟨i,j,u,w,ne,h⟩ := e b (fun i m h => q ⟨i,h,m⟩)
    have a : f i j t ≤ ∑ i, ∑ j ∈ C i, f i j t :=
      (single_le_sum (f := fun j => f i j t) (s := C i) (fun _ _ => (ind_bounds _).1)
        (mem_erase.mpr ⟨ne.symm,h⟩)).trans (single_le_sum (fun i _ => nn i) (mem_univ i))
    rw [show f i j t = 1 from ind_yes ⟨u,w⟩] at a
    linarith
  refine (avg_mono hp hq a).trans ?_
  simp only [avg_add,avg_const,avg_sum,avg_edge,sum_const,nsmul_eq_mul]
  apply add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right _ hp))
  · rw [accum,mul_sum]
    apply sum_le_sum
    intro i _
    have e : (∑ j ∈ C i, avg p (f i j)) = (C i).card * p^2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun j hj => avg_pair _ _ _
        (fun eq => (mem_erase.mp hj).1 (key_inj v eq.symm))
    rw [e,mul_comm]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans
      (conflicts_le H i)) (sq_nonneg _)
  · exact_mod_cast (card_insert_le v (A ∪ B)).trans (Nat.add_le_add_right (card_union_le A B) 1)

end
end Pin
