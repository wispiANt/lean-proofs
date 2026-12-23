module
public import FourHoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace FourHoles
open scoped Classical

/-- Every secant of A misses the closed convex hull of B. -/
def Misses (A B : Finset Point) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ q ∈ convexHull ℝ (B : Set Point), area a b q ≠ 0

def Split (S A B : Finset Point) : Prop :=
  A ∪ B = S ∧ Disjoint A B ∧ A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1 ∧
    Misses A B ∧ Misses B A

def Nested (S : Finset Point) : Prop :=
  ∃ A B U V W Z, Split S A B ∧ Split A U V ∧ Split B W Z

def Upper : Prop :=
  ∀ R B : Finset Point, Disjoint R B → GeneralPosition (R ∪ B) →
    Nested (R ∪ B) → ¬ HasHole R B → (R ∪ B).card ≤ 86

theorem halfspace (a b : Point) : Convex ℝ {q | 0 < area a b q} := by
  intro x hx y hy u v hu hv e
  change 0 < area a b x at hx
  change 0 < area a b y at hy
  change 0 < area a b (u • x + v • y)
  have lin : area a b (u • x + v • y) = u * area a b x + v * area a b y := by
    simp only [area, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h : u = 1 - v := by linarith
    rw [h]
    ring
  rw [lin]
  rcases hu.eq_or_lt with h | h
  · rw [← h,zero_mul,zero_add]
    exact mul_pos (by linarith) hy
  exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hv hy.le)

def testPair (a b : P) (t : List P) : Bool :=
  (a.x == b.x && a.y == b.y) ||
    (t.all fun q => side a b q == 2) || (t.all fun q => side a b q == 1)

def away (s t : List P) : Bool := s.all fun a => s.all fun b => testPair a b t

theorem reverseArea (a b q : Point) : area b a q = -area a b q := by
  unfold area
  ring

theorem misses {s t} (ok : away s t = true) : Misses (sites s) (sites t) := by
  intro a ha b hb ne q hq
  obtain ⟨a,h1,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  obtain ⟨b,h2,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  have e := List.all_eq_true.mp (List.all_eq_true.mp ok a h1) b h2
  simp only [testPair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at e
  rcases e with (⟨ex,ey⟩|pos)|neg
  · exact False.elim (ne (by funext i; simp [pt,ex,ey]))
  · apply ne_of_gt
    apply convexHull_min _ (halfspace (pt a) (pt b)) hq
    intro p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    change 0 < area _ _ _
    have h := sign a b z
    rw [pos z hz] at h
    simpa using h
  · have hn : 0 < area (pt b) (pt a) q := by
      apply convexHull_min _ (halfspace (pt b) (pt a)) hq
      intro p hp
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
      change 0 < area _ _ _
      rw [reverseArea,neg_pos]
      have h := sign a b z
      rw [neg z hz] at h
      simpa using h
    rw [reverseArea] at hn
    exact (neg_pos.mp hn).ne

theorem appendSites (l r : List P) : sites (l ++ r) = sites l ∪ sites r := by
  rw [sites,List.map_append,List.toFinset_append]
  rfl

theorem split_ok {l r : List P} (nd : ((l ++ r).map P.x).Nodup)
    (a : l.length ≤ r.length+1) (b : r.length ≤ l.length+1)
    (lr : away l r = true) (rl : away r l = true) :
    Split (sites (l++r)) (sites l) (sites r) := by
  have h := distinct nd
  rw [List.map_append,List.nodup_append] at h
  obtain ⟨nl,nr,d⟩ := h
  refine ⟨(appendSites l r).symm,?_,?_,?_,misses lr,misses rl⟩
  · exact Finset.disjoint_left.mpr fun {x} hx hy =>
      d x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl
  · rwa [counts nl,counts nr]
  · rwa [counts nl,counts nr]

/-- Only a second split of the larger child is needed for this reduction. -/
def LocalGoal : Prop :=
  ∀ (R B A C U V : Finset Point), Disjoint R B → GeneralPosition (R ∪ B) →
    ¬ HasHole R B → Split (R ∪ B) A C → Split A U V →
    43 ≤ C.card → 22 ≤ U.card → 22 ≤ V.card → False

theorem reduction (localBound : LocalGoal) : Upper := by
  rintro R B d g ⟨A,C,U,V,W,Z,h,h1,h2⟩ avoid
  have count : ∀ S X Y, Split S X Y → S.card = X.card + Y.card := by
    rintro _ _ _ ⟨rfl,d,_⟩
    exact Finset.card_union_of_disjoint d
  have m := count _ _ _ h
  have m1 := count _ _ _ h1
  have m2 := count _ _ _ h2
  by_contra big
  rcases h with ⟨e,dj,a,b,x,y⟩
  have u := h1.2.2.1
  have v := h1.2.2.2.1
  have w := h2.2.2.1
  have z := h2.2.2.2.1
  by_cases left : 44 ≤ A.card
  · exact localBound R B A C U V d g avoid ⟨e,dj,a,b,x,y⟩ h1 (by omega) (by omega) (by omega)
  · exact localBound R B C A W Z d g avoid
      ⟨(Finset.union_comm _ _).trans e,dj.symm,b,a,y,x⟩ h2 (by omega) (by omega) (by omega)

end FourHoles
