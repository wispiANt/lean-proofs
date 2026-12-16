module

public import EK.Shift
public import EK.Construction
public import EK.TwoSingleton

@[expose] public section


/-! Rank two. At each leaf of the decision tree we exhibit 22 absent sets
of sizes two and three, in addition to the empty set and nine singletons.
Triple absences have explicit matching witnesses. -/
namespace EK.Two
open Finset
abbrev V := Point 2
variable {F : Family 2}

private theorem edge {X : Finset (V)} (hc : X.card = 2) :
    ∃ a b : V, a < b ∧ X = {a,b} := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
  rcases hab.lt_or_gt with h|h
  · exact ⟨a,b,h,rfl⟩
  exact ⟨b,a,h,pair_comm _ _⟩

private theorem lower (hs : Shifted F) {a b i j : V}
    (h : {a,b} ∈ F) (hab : a < b) (hij : i < j) (hia : i ≤ a) (hjb : j ≤ b) :
    {i,j} ∈ F := by
  have hib := hia.trans_lt hab
  have h₁ : {i,b} ∈ F := by
    rcases hia.eq_or_lt with rfl|hlt
    · exact h
    have hu := hs _ h i a hlt (mem_insert_self _ _) (by simp [hlt.ne,hib.ne])
    rwa [erase_insert (by simp [hab.ne])] at hu
  rcases hjb.eq_or_lt with rfl|hlt
  · exact h₁
  rw [pair_comm] at h₁ ⊢
  have hv := hs _ h₁ j b hlt (mem_insert_self _ _) (by simp [hlt.ne,hij.ne'])
  rwa [erase_insert (by simp [hib.ne'])] at hv

private theorem reject (he : ∅ ∉ F) (hx : ∀ x : V, {x} ∉ F) (hb : target 2 ≤ F.card)
    (L : List (Finset V))
    (hd : ([∅,{0},{1},{2},{3},{4},{5},{6},{7},{8}] ++ L).Nodup)
    (hlen : L.length = 22) (hl : ∀ X ∈ L, X ∉ F) : False := by
  let U : List (Finset V) := [∅,{0},{1},{2},{3},{4},{5},{6},{7},{8}] ++ L
  have dis : Disjoint F U.toFinset := by
    apply disjoint_left.mpr
    intro A ha hA
    simp only [List.mem_toFinset, U, List.mem_append] at hA
    rcases hA with hA|hA
    · simp only [List.mem_cons, List.not_mem_nil] at hA
      rcases hA with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hA
      · exact he ha
      all_goals first | exact hx _ ha | contradiction
    exact hl _ hA ha
  have ub := card_le_univ (F ∪ U.toFinset)
  have hu : U.length = 32 := by simp [U, hlen]
  rw [card_union_of_disjoint dis, List.toFinset_card_of_nodup hd, hu] at ub
  rw [show Fintype.card (Finset V) = 512 by simp [V,Point]] at ub
  rw [show target 2 = 481 by decide] at hb
  omega

private theorem avoid (hs : Shifted F) {a b i j : V}
    (h : {i,j} ∉ F) (hp : a < b ∧ i < j ∧ i ≤ a ∧ j ≤ b) : {a,b} ∉ F :=
  fun m => h (lower hs m hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)

private theorem force (hs : Shifted F) {a b i j : V}
    (h : {a,b} ∈ F) (hp : a < b ∧ i < j ∧ i ≤ a ∧ j ≤ b) : {i,j} ∈ F :=
  lower hs h hp.1 hp.2.1 hp.2.2.1 hp.2.2.2

private theorem block (h : NoFour F) {A B C D : Finset V}
    (a : A ∈ F) (b : B ∈ F) (c : C ∈ F)
    (hc : A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧
      Disjoint B C ∧ Disjoint B D ∧ Disjoint C D) : D ∉ F := by
  obtain ⟨ab,ac,ad,bc,bd,cd,u,v,w,x,y,z⟩ := hc
  exact fun d => h _ a _ b _ c _ d ab ac ad bc bd cd u v w x y z
private theorem leaf1 (hs : Shifted F)
    (he : ∅ ∉ F) (hx : ∀ x : V, {x} ∉ F) (hb : target 2 ≤ F.card)
    (h15 : {1,5} ∉ F)
    : False := by
  apply reject he hx hb
    [{1,5},{1,6},{1,7},{1,8},{2,5},{2,6},{2,7},{2,8},{3,5},{3,6},{3,7},{3,8},{4,5},{4,6},{4,7},{4,8},{5,6},{5,7},{5,8},{6,7},{6,8},{7,8}] (by decide +kernel) rfl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)
  · exact avoid hs h15 (by decide)

private theorem leaf2 (hs : Shifted F) (h : NoFour F)
    (he : ∅ ∉ F) (hx : ∀ x : V, {x} ∉ F) (hb : target 2 ≤ F.card)
    (h23 : {2,3} ∈ F)
    (h15 : {1,5} ∈ F)
    (h06 : {0,6} ∉ F)
    : False := by
  apply reject he hx hb
    [{0,6},{0,7},{0,8},{1,6},{1,7},{1,8},{2,6},{2,7},{2,8},{3,6},{3,7},{3,8},{4,6},{4,7},{4,8},{5,6},{5,7},{5,8},{6,7},{6,8},{7,8},{6,7,8}] (by decide +kernel) rfl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact avoid hs h06 (by decide)
  · exact avoid hs h06 (by decide)
  · exact avoid hs h06 (by decide)
  · exact avoid hs h06 (by decide)
  · exact avoid hs h06 (by decide)
  · exact avoid hs h06 (by decide)
  · exact avoid hs h06 (by decide)
  · exact avoid hs h06 (by decide)
  · exact avoid hs h06 (by decide)
  · exact avoid hs h06 (by decide)
  · exact avoid hs h06 (by decide)
  · exact avoid hs h06 (by decide)
  · exact avoid hs h06 (by decide)
  · exact avoid hs h06 (by decide)
  · exact avoid hs h06 (by decide)
  · exact avoid hs h06 (by decide)
  · exact avoid hs h06 (by decide)
  · exact avoid hs h06 (by decide)
  · exact avoid hs h06 (by decide)
  · exact avoid hs h06 (by decide)
  · exact avoid hs h06 (by decide)
  · exact block h (force hs (i := 0) (j := 5) h15 (by decide))
      (force hs (i := 1) (j := 4) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)

private theorem leaf3 (hs : Shifted F) (h : NoFour F)
    (he : ∅ ∉ F) (hx : ∀ x : V, {x} ∉ F) (hb : target 2 ≤ F.card)
    (h23 : {2,3} ∈ F)
    (h15 : {1,5} ∈ F)
    (h06 : {0,6} ∈ F)
    (h24 : {2,4} ∉ F)
    : False := by
  apply reject he hx hb
    [{2,4},{2,5},{2,6},{2,7},{2,8},{3,4},{3,5},{3,6},{3,7},{3,8},{4,5},{4,6},{4,7},{4,8},{5,6},{5,7},{5,8},{6,7},{6,8},{7,8},{4,7,8},{5,7,8}] (by decide +kernel) rfl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact avoid hs h24 (by decide)
  · exact avoid hs h24 (by decide)
  · exact avoid hs h24 (by decide)
  · exact avoid hs h24 (by decide)
  · exact avoid hs h24 (by decide)
  · exact avoid hs h24 (by decide)
  · exact avoid hs h24 (by decide)
  · exact avoid hs h24 (by decide)
  · exact avoid hs h24 (by decide)
  · exact avoid hs h24 (by decide)
  · exact avoid hs h24 (by decide)
  · exact avoid hs h24 (by decide)
  · exact avoid hs h24 (by decide)
  · exact avoid hs h24 (by decide)
  · exact avoid hs h24 (by decide)
  · exact avoid hs h24 (by decide)
  · exact avoid hs h24 (by decide)
  · exact avoid hs h24 (by decide)
  · exact avoid hs h24 (by decide)
  · exact avoid hs h24 (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 4) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)

private theorem leaf4 (hs : Shifted F) (h : NoFour F)
    (he : ∅ ∉ F) (hx : ∀ x : V, {x} ∉ F) (hb : target 2 ≤ F.card)
    (h23 : {2,3} ∈ F)
    (h15 : {1,5} ∈ F)
    (h06 : {0,6} ∈ F)
    (h24 : {2,4} ∈ F)
    (h16 : {1,6} ∉ F)
    : False := by
  apply reject he hx hb
    [{1,6},{1,7},{1,8},{2,6},{2,7},{2,8},{3,6},{3,7},{3,8},{4,6},{4,7},{4,8},{5,6},{5,7},{5,8},{6,7},{6,8},{7,8},{3,7,8},{4,7,8},{5,7,8},{6,7,8}] (by decide +kernel) rfl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact avoid hs h16 (by decide)
  · exact avoid hs h16 (by decide)
  · exact avoid hs h16 (by decide)
  · exact avoid hs h16 (by decide)
  · exact avoid hs h16 (by decide)
  · exact avoid hs h16 (by decide)
  · exact avoid hs h16 (by decide)
  · exact avoid hs h16 (by decide)
  · exact avoid hs h16 (by decide)
  · exact avoid hs h16 (by decide)
  · exact avoid hs h16 (by decide)
  · exact avoid hs h16 (by decide)
  · exact avoid hs h16 (by decide)
  · exact avoid hs h16 (by decide)
  · exact avoid hs h16 (by decide)
  · exact avoid hs h16 (by decide)
  · exact avoid hs h16 (by decide)
  · exact avoid hs h16 (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 2) (j := 4) h24 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 4) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 5) h15 (by decide))
      (force hs (i := 1) (j := 4) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)

private theorem leaf5 (hs : Shifted F) (h : NoFour F)
    (he : ∅ ∉ F) (hx : ∀ x : V, {x} ∉ F) (hb : target 2 ≤ F.card)
    (h23 : {2,3} ∈ F)
    (h15 : {1,5} ∈ F)
    (h06 : {0,6} ∈ F)
    (h24 : {2,4} ∈ F)
    (h25 : {2,5} ∉ F)
    : False := by
  apply reject he hx hb
    [{2,5},{2,6},{2,7},{2,8},{3,5},{3,6},{3,7},{3,8},{4,5},{4,6},{4,7},{4,8},{5,6},{5,7},{5,8},{6,7},{6,8},{7,8},{3,7,8},{4,7,8},{5,7,8},{6,7,8}] (by decide +kernel) rfl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact avoid hs h25 (by decide)
  · exact avoid hs h25 (by decide)
  · exact avoid hs h25 (by decide)
  · exact avoid hs h25 (by decide)
  · exact avoid hs h25 (by decide)
  · exact avoid hs h25 (by decide)
  · exact avoid hs h25 (by decide)
  · exact avoid hs h25 (by decide)
  · exact avoid hs h25 (by decide)
  · exact avoid hs h25 (by decide)
  · exact avoid hs h25 (by decide)
  · exact avoid hs h25 (by decide)
  · exact avoid hs h25 (by decide)
  · exact avoid hs h25 (by decide)
  · exact avoid hs h25 (by decide)
  · exact avoid hs h25 (by decide)
  · exact avoid hs h25 (by decide)
  · exact avoid hs h25 (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 2) (j := 4) h24 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 4) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 5) h15 (by decide))
      (force hs (i := 1) (j := 4) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)

private theorem leaf6 (hs : Shifted F) (h : NoFour F)
    (he : ∅ ∉ F) (hx : ∀ x : V, {x} ∉ F) (hb : target 2 ≤ F.card)
    (h23 : {2,3} ∈ F)
    (h15 : {1,5} ∈ F)
    (h06 : {0,6} ∈ F)
    (h24 : {2,4} ∈ F)
    (h47 : {4,7} ∉ F)
    (h36 : {3,6} ∉ F)
    (h07 : {0,7} ∉ F)
    : False := by
  apply reject he hx hb
    [{0,7},{0,8},{1,7},{1,8},{2,7},{2,8},{3,6},{3,7},{3,8},{4,6},{4,7},{4,8},{5,6},{5,7},{5,8},{6,7},{6,8},{7,8},{3,7,8},{4,7,8},{5,7,8},{6,7,8}] (by decide +kernel) rfl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact avoid hs h07 (by decide)
  · exact avoid hs h07 (by decide)
  · exact avoid hs h07 (by decide)
  · exact avoid hs h07 (by decide)
  · exact avoid hs h07 (by decide)
  · exact avoid hs h07 (by decide)
  · exact avoid hs h36 (by decide)
  · exact avoid hs h36 (by decide)
  · exact avoid hs h36 (by decide)
  · exact avoid hs h36 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h36 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 2) (j := 4) h24 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 4) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 5) h15 (by decide))
      (force hs (i := 1) (j := 4) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)

private theorem leaf7 (hs : Shifted F) (h : NoFour F)
    (he : ∅ ∉ F) (hx : ∀ x : V, {x} ∉ F) (hb : target 2 ≤ F.card)
    (h23 : {2,3} ∈ F)
    (h15 : {1,5} ∈ F)
    (h06 : {0,6} ∈ F)
    (h24 : {2,4} ∈ F)
    (h16 : {1,6} ∈ F)
    (h25 : {2,5} ∈ F)
    (h07 : {0,7} ∈ F)
    (h47 : {4,7} ∉ F)
    (h36 : {3,6} ∉ F)
    : False := by
  apply reject he hx hb
    [{3,6},{3,7},{3,8},{4,6},{4,7},{4,8},{5,6},{5,7},{5,8},{6,7},{6,8},{7,8},{3,4,8},{3,5,8},{3,6,8},{3,7,8},{4,5,8},{4,6,8},{4,7,8},{5,6,8},{5,7,8},{6,7,8}] (by decide +kernel) rfl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact avoid hs h36 (by decide)
  · exact avoid hs h36 (by decide)
  · exact avoid hs h36 (by decide)
  · exact avoid hs h36 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h36 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact block h (force hs (i := 0) (j := 7) h07 (by decide))
      (force hs (i := 1) (j := 6) h16 (by decide))
      (force hs (i := 2) (j := 5) h25 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h07 (by decide))
      (force hs (i := 1) (j := 6) h16 (by decide))
      (force hs (i := 2) (j := 4) h24 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h07 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 2) (j := 4) h24 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 2) (j := 4) h24 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h07 (by decide))
      (force hs (i := 1) (j := 6) h16 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h07 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h07 (by decide))
      (force hs (i := 1) (j := 4) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 4) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 5) h15 (by decide))
      (force hs (i := 1) (j := 4) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)

private theorem leaf8 (hs : Shifted F) (h : NoFour F)
    (he : ∅ ∉ F) (hx : ∀ x : V, {x} ∉ F) (hb : target 2 ≤ F.card)
    (h23 : {2,3} ∈ F)
    (h15 : {1,5} ∈ F)
    (h06 : {0,6} ∈ F)
    (h24 : {2,4} ∈ F)
    (h16 : {1,6} ∈ F)
    (h25 : {2,5} ∈ F)
    (h36 : {3,6} ∈ F)
    (h47 : {4,7} ∉ F)
    (h07 : {0,7} ∉ F)
    : False := by
  apply reject he hx hb
    [{0,7},{0,8},{1,7},{1,8},{2,7},{2,8},{3,7},{3,8},{4,7},{4,8},{5,7},{5,8},{6,7},{6,8},{7,8},{0,7,8},{1,7,8},{2,7,8},{3,7,8},{4,7,8},{5,7,8},{6,7,8}] (by decide +kernel) rfl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact avoid hs h07 (by decide)
  · exact avoid hs h07 (by decide)
  · exact avoid hs h07 (by decide)
  · exact avoid hs h07 (by decide)
  · exact avoid hs h07 (by decide)
  · exact avoid hs h07 (by decide)
  · exact avoid hs h07 (by decide)
  · exact avoid hs h07 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact block h (force hs (i := 1) (j := 6) h16 (by decide))
      (force hs (i := 2) (j := 5) h25 (by decide))
      (force hs (i := 3) (j := 4) h36 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 2) (j := 5) h25 (by decide))
      (force hs (i := 3) (j := 4) h36 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 3) (j := 4) h36 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 2) (j := 4) h24 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 4) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 5) h15 (by decide))
      (force hs (i := 1) (j := 4) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)

private theorem leaf9 (hs : Shifted F) (h : NoFour F)
    (he : ∅ ∉ F) (hx : ∀ x : V, {x} ∉ F) (hb : target 2 ≤ F.card)
    (h23 : {2,3} ∈ F)
    (h15 : {1,5} ∈ F)
    (h06 : {0,6} ∈ F)
    (h24 : {2,4} ∈ F)
    (h16 : {1,6} ∈ F)
    (h25 : {2,5} ∈ F)
    (h36 : {3,6} ∈ F)
    (h07 : {0,7} ∈ F)
    (h47 : {4,7} ∉ F)
    : False := by
  apply reject he hx hb
    [{4,7},{4,8},{5,7},{5,8},{6,7},{6,8},{7,8},{0,7,8},{1,4,8},{1,5,8},{1,6,8},{1,7,8},{2,4,8},{2,5,8},{2,6,8},{2,7,8},{3,4,8},{3,5,8},{3,6,8},{3,7,8},{4,5,8},{4,6,8}] (by decide +kernel) rfl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact avoid hs h47 (by decide)
  · exact block h (force hs (i := 1) (j := 6) h16 (by decide))
      (force hs (i := 2) (j := 5) h25 (by decide))
      (force hs (i := 3) (j := 4) h36 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h07 (by decide))
      (force hs (i := 2) (j := 6) h36 (by decide))
      (force hs (i := 3) (j := 5) h36 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h07 (by decide))
      (force hs (i := 2) (j := 6) h36 (by decide))
      (force hs (i := 3) (j := 4) h36 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h07 (by decide))
      (force hs (i := 2) (j := 5) h25 (by decide))
      (force hs (i := 3) (j := 4) h36 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 2) (j := 5) h25 (by decide))
      (force hs (i := 3) (j := 4) h36 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h07 (by decide))
      (force hs (i := 1) (j := 6) h16 (by decide))
      (force hs (i := 3) (j := 5) h36 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h07 (by decide))
      (force hs (i := 1) (j := 6) h16 (by decide))
      (force hs (i := 3) (j := 4) h36 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h07 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 3) (j := 4) h36 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 3) (j := 4) h36 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h07 (by decide))
      (force hs (i := 1) (j := 6) h16 (by decide))
      (force hs (i := 2) (j := 5) h25 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h07 (by decide))
      (force hs (i := 1) (j := 6) h16 (by decide))
      (force hs (i := 2) (j := 4) h24 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h07 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 2) (j := 4) h24 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 2) (j := 4) h24 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h07 (by decide))
      (force hs (i := 1) (j := 6) h16 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h07 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 2) (j := 3) h23 (by decide)) (by decide)

private theorem leaf10 (hs : Shifted F) (h : NoFour F)
    (he : ∅ ∉ F) (hx : ∀ x : V, {x} ∉ F) (hb : target 2 ≤ F.card)
    (h15 : {1,5} ∈ F)
    (h06 : {0,6} ∈ F)
    (h24 : {2,4} ∈ F)
    (h16 : {1,6} ∈ F)
    (h25 : {2,5} ∈ F)
    (h47 : {4,7} ∈ F)
    : False := by
  apply reject he hx hb
    [{0,1,8},{0,2,8},{0,3,8},{0,4,8},{0,5,8},{0,6,8},{0,7,8},{1,2,8},{1,3,8},{1,4,8},{1,5,8},{1,6,8},{1,7,8},{2,3,8},{2,4,8},{2,5,8},{2,6,8},{2,7,8},{3,4,8},{3,5,8},{3,6,8},{3,7,8}] (by decide +kernel) rfl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact block h (force hs (i := 2) (j := 7) h47 (by decide))
      (force hs (i := 3) (j := 6) h47 (by decide))
      (force hs (i := 4) (j := 5) h47 (by decide)) (by decide)
  · exact block h (force hs (i := 1) (j := 7) h47 (by decide))
      (force hs (i := 3) (j := 6) h47 (by decide))
      (force hs (i := 4) (j := 5) h47 (by decide)) (by decide)
  · exact block h (force hs (i := 1) (j := 7) h47 (by decide))
      (force hs (i := 2) (j := 6) h47 (by decide))
      (force hs (i := 4) (j := 5) h47 (by decide)) (by decide)
  · exact block h (force hs (i := 1) (j := 7) h47 (by decide))
      (force hs (i := 2) (j := 6) h47 (by decide))
      (force hs (i := 3) (j := 5) h47 (by decide)) (by decide)
  · exact block h (force hs (i := 1) (j := 7) h47 (by decide))
      (force hs (i := 2) (j := 6) h47 (by decide))
      (force hs (i := 3) (j := 4) h47 (by decide)) (by decide)
  · exact block h (force hs (i := 1) (j := 7) h47 (by decide))
      (force hs (i := 2) (j := 5) h25 (by decide))
      (force hs (i := 3) (j := 4) h47 (by decide)) (by decide)
  · exact block h (force hs (i := 1) (j := 6) h16 (by decide))
      (force hs (i := 2) (j := 5) h25 (by decide))
      (force hs (i := 3) (j := 4) h47 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h47 (by decide))
      (force hs (i := 3) (j := 6) h47 (by decide))
      (force hs (i := 4) (j := 5) h47 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h47 (by decide))
      (force hs (i := 2) (j := 6) h47 (by decide))
      (force hs (i := 4) (j := 5) h47 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h47 (by decide))
      (force hs (i := 2) (j := 6) h47 (by decide))
      (force hs (i := 3) (j := 5) h47 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h47 (by decide))
      (force hs (i := 2) (j := 6) h47 (by decide))
      (force hs (i := 3) (j := 4) h47 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h47 (by decide))
      (force hs (i := 2) (j := 5) h25 (by decide))
      (force hs (i := 3) (j := 4) h47 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 2) (j := 5) h25 (by decide))
      (force hs (i := 3) (j := 4) h47 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h47 (by decide))
      (force hs (i := 1) (j := 6) h16 (by decide))
      (force hs (i := 4) (j := 5) h47 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h47 (by decide))
      (force hs (i := 1) (j := 6) h16 (by decide))
      (force hs (i := 3) (j := 5) h47 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h47 (by decide))
      (force hs (i := 1) (j := 6) h16 (by decide))
      (force hs (i := 3) (j := 4) h47 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h47 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 3) (j := 4) h47 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 3) (j := 4) h47 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h47 (by decide))
      (force hs (i := 1) (j := 6) h16 (by decide))
      (force hs (i := 2) (j := 5) h25 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h47 (by decide))
      (force hs (i := 1) (j := 6) h16 (by decide))
      (force hs (i := 2) (j := 4) h24 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 7) h47 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 2) (j := 4) h24 (by decide)) (by decide)
  · exact block h (force hs (i := 0) (j := 6) h06 (by decide))
      (force hs (i := 1) (j := 5) h15 (by decide))
      (force hs (i := 2) (j := 4) h24 (by decide)) (by decide)

theorem no23 (hs : Shifted F) (h : NoFour F)
    (he : ∅ ∉ F) (hx : ∀ x : V, {x} ∉ F) (hb : target 2 ≤ F.card) :
    {2,3} ∉ F := by
  intro h23
  by_cases h15 : {1,5} ∈ F
  · by_cases h06 : {0,6} ∈ F
    · by_cases h24 : {2,4} ∈ F
      · by_cases h16 : {1,6} ∈ F
        · by_cases h25 : {2,5} ∈ F
          · by_cases h47 : {4,7} ∈ F
            · exact leaf10 hs h he hx hb h15 h06 h24 h16 h25 h47
            · by_cases h36 : {3,6} ∈ F
              · by_cases h07 : {0,7} ∈ F
                · exact leaf9 hs h he hx hb h23 h15 h06 h24 h16 h25 h36 h07 h47
                · exact leaf8 hs h he hx hb h23 h15 h06 h24 h16 h25 h36 h47 h07
              · by_cases h07 : {0,7} ∈ F
                · exact leaf7 hs h he hx hb h23 h15 h06 h24 h16 h25 h07 h47 h36
                · exact leaf6 hs h he hx hb h23 h15 h06 h24 h47 h36 h07
          · exact leaf5 hs h he hx hb h23 h15 h06 h24 h25
        · exact leaf4 hs h he hx hb h23 h15 h06 h24 h16
      · exact leaf3 hs h he hx hb h23 h15 h06 h24
    · exact leaf2 hs h he hx hb h23 h15 h06
  · exact leaf1 hs he hx hb h15

theorem shifted (hs : Shifted F) (h : NoFour F) (he : ∅ ∉ F)
    (hb : target 2 ≤ F.card) : F = marked 2 {0,1} := by
  have hx : ∀ x : V, {x} ∉ F :=
    fun x m => (two_singleton h he ⟨x,m⟩).not_ge hb
  have h23 := no23 hs h he hx hb
  apply eq_of_subset_of_card_le _ ((marked_card (by decide : ({0,1} : Finset V).card = 2)).le.trans hb)
  intro X m
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr (subset_univ _), ?_⟩
  have hpos : 0 < X.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (fun e => he (e ▸ m)))
  have h1 : X.card ≠ 1 := by
    intro h1
    obtain ⟨x,rfl⟩ := card_eq_one.mp h1
    exact hx x m
  by_cases h2 : X.card = 2
  · obtain ⟨a,b,hab,rfl⟩ := edge h2
    have ha : a < 2 := by
      by_contra! hge
      exact h23 (lower hs m hab (by decide) hge ((by decide : ∀ a b : V, a < b → 2 ≤ a → 3 ≤ b) a b hab hge))
    have ham := (by decide : ∀ a : V, a < 2 → a ∈ ({0,1} : Finset V)) a ha
    have hi := card_pos.mpr (show (({a,b} : Finset V) ∩ {0,1}).Nonempty from
      ⟨a, mem_inter.mpr ⟨mem_insert_self _ _, ham⟩⟩)
    omega
  omega

end EK.Two
