module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Copied from earlier work on this problem (UniCross.Shift), which ported it from erdos-frankl-cross. -/
open Finset
namespace LargeK
abbrev PointSet (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (PointSet n)
def Downward {n : ℕ} (G : Family n) : Prop := ∀ A ∈ G, ∀ B ⊆ A, B ∈ G
def Right {n : ℕ} (G : Family n) : Prop :=
  ∀ A ∈ G, ∀ i ∈ A, ∀ j : Fin n, i < j → j ∉ A → insert j (A.erase i) ∈ G
variable {r n u : ℕ} {x y : Fin n} {A B : PointSet n} {G : Family n}

def UnionBound (u : ℕ) (F : Fin r → Family n) : Prop :=
  ∀ X : Fin r → PointSet n, (∀ i, X i ∈ F i) → (univ.biUnion X).card ≤ u

def move (x y : Fin n) (A : PointSet n) := insert y (A.erase x)

def Shifts (x y : Fin n) (G : Family n) (A : PointSet n) :=
  x ∈ A ∧ y ∉ A ∧ move x y A ∉ G

instance (x y : Fin n) (G : Family n) (A : PointSet n) : Decidable (Shifts x y G A) := by
  unfold Shifts; infer_instance

def step (x y : Fin n) (G : Family n) (A : PointSet n) :=
  if Shifts x y G A then move x y A else A

def shift (x y : Fin n) (G : Family n) := G.image (step x y G)

theorem move_back (hx : x ∈ A) (hy : y ∉ A) : move y x (move x y A) = A := by
  unfold move
  rw [erase_insert (fun h => hy (mem_erase.mp h).2),insert_erase hx]

theorem step_inj (x y : Fin n) (G : Family n) :
    Set.InjOn (step x y G) (G : Set (PointSet n)) := by
  intro A ha B hb he
  change A ∈ G at ha
  change B ∈ G at hb
  unfold step at he
  split at he <;> split at he
  · rename_i h k
    rw [← move_back h.1 h.2.1,he,move_back k.1 k.2.1]
  · rename_i h _
    exact False.elim (h.2.2 (he.symm ▸ hb))
  · rename_i _ k
    exact False.elim (k.2.2 (he ▸ ha))
  · exact he

theorem card_step (x y : Fin n) (G : Family n) (A : PointSet n) :
    (step x y G A).card = A.card := by
  unfold step
  split
  · rename_i h
    rw [move,card_insert_of_notMem (fun he => h.2.1 (mem_erase.mp he).2),card_erase_add_one h.1]
  rfl

theorem UnionBound.shift_all {F : Fin r → Family n} (h : UnionBound u F) (hxy : x < y) :
    UnionBound u (fun i => shift x y (F i)) := by
  intro Y hy
  choose X hx he using fun i => mem_image.mp (hy i)
  let U := univ.biUnion X
  let V := univ.biUnion Y
  have hu : U.card ≤ u := h X hx
  have old (z : Fin n) (hz : z ∈ V) (hne : z ≠ y) : z ∈ U := by
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    refine mem_biUnion.mpr ⟨i,hi,?_⟩
    rw [← he i,step] at hz
    split at hz
    · exact (mem_erase.mp ((mem_insert.mp hz).resolve_left hne)).2
    exact hz
  by_cases hv : y ∈ V ∧ y ∉ U
  · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv.1
    have hj' : Shifts x y (F j) (X j) := by
      by_contra hn
      rw [← he j,step,ite_eq_right hn] at hj
      exact hv.2 (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)
    have hxU : x ∈ U := mem_biUnion.mpr ⟨j,mem_univ _,hj'.1⟩
    by_cases hxV : x ∈ V
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hxV
      have hi' : ¬ Shifts x y (F i) (X i) := by
        intro hs
        rw [← he i,step,ite_eq_left hs] at hi
        simp [move,hxy.ne] at hi
      rw [← he i,step,ite_eq_right hi'] at hi
      have hij : j ≠ i := by rintro rfl; contradiction
      have hm : move x y (X i) ∈ F i := by
        by_contra hn
        exact hi' ⟨hi,fun h => hv.2 (mem_biUnion.mpr ⟨i,mem_univ _,h⟩),hn⟩
      let Z := Function.update X i (move x y (X i))
      have hz (k) : Z k ∈ F k := by
        by_cases hk : k = i
        · subst k; simpa [Z] using hm
        simpa [Z,hk] using hx k
      refine (card_le_card ?_).trans (h Z hz)
      intro z hz'
      by_cases zy : z = y
      · subst z; exact mem_biUnion.mpr ⟨i,mem_univ _,by simp [Z,move]⟩
      by_cases zx : z = x
      · subst z; exact mem_biUnion.mpr ⟨j,mem_univ _,by simpa [Z,hij] using hj'.1⟩
      obtain ⟨k,hk,hzk⟩ := mem_biUnion.mp (old z hz' zy)
      refine mem_biUnion.mpr ⟨k,hk,?_⟩
      by_cases hki : k = i
      · subst k; simp [Z,move,zx,hzk]
      simpa [Z,hki] using hzk
    · have sub : V ⊆ insert y (U.erase x) := by
        intro z hz
        by_cases heq : z = y
        · simp [heq]
        exact mem_insert.mpr (.inr (mem_erase.mpr ⟨fun e => hxV (e ▸ hz),old z hz heq⟩))
      exact (card_le_card sub).trans ((card_insert_le _ _).trans
        ((card_erase_add_one hxU).trans_le hu))
  · refine (card_le_card (show V ⊆ U from ?_)).trans hu
    intro z hz
    by_cases e : z = y
    · subst z; by_contra hn; exact hv ⟨hz,hn⟩
    exact old z hz e

theorem step_stays (ha : A ∈ G) (hs : ¬ Shifts x y G A) : A ∈ shift x y G :=
  mem_image.mpr ⟨A,ha,ite_eq_right hs⟩

theorem moved_mem (ha : A ∈ G) (hx : x ∈ A) (hy : y ∉ A) : move x y A ∈ shift x y G := by
  by_cases hm : move x y A ∈ G
  · exact step_stays hm (fun h => h.2.1 (mem_insert_self _ _))
  exact mem_image.mpr ⟨A,ha,ite_eq_left ⟨hx,hy,hm⟩⟩

def labelSum (A : PointSet n) := ∑ z ∈ A, z.val

theorem step_increase (hxy : x < y) (hs : Shifts x y G A) :
    labelSum A < labelSum (step x y G A) := by
  unfold labelSum step
  rw [ite_eq_left hs,move,sum_insert (fun h => hs.2.1 (mem_erase.mp h).2),
    ← add_sum_erase A _ hs.1]
  exact Nat.add_lt_add_right hxy _

def potential (G : Family n) := ∑ A ∈ G, labelSum A

theorem potential_shift (hxy : x < y) (G : Family n) :
    potential G ≤ potential (shift x y G) ∧
    (potential G = potential (shift x y G) → ∀ A ∈ G, x ∈ A → y ∉ A → move x y A ∈ G) := by
  unfold potential shift
  rw [sum_image (step_inj x y G)]
  have le (A : PointSet n) (_ : A ∈ G) : labelSum A ≤ labelSum (step x y G A) := by
    by_cases hs : Shifts x y G A
    · exact (step_increase hxy hs).le
    rw [step,ite_eq_right hs]
  refine ⟨sum_le_sum le,?_⟩
  intro he A ha hx hy
  by_contra hn
  exact (sum_lt_sum le ⟨A,ha,step_increase hxy ⟨hx,hy,hn⟩⟩).ne he

inductive Reachable (F : Fin r → Family n) : (Fin r → Family n) → Prop where
  | refl : Reachable F F
  | next {G : Fin r → Family n} {x y : Fin n} (h : Reachable F G) (hxy : x < y) :
    Reachable F (fun i => shift x y (G i))

theorem shift_exists (F : Fin r → Family n) :
    ∃ G : Fin r → Family n, Reachable F G ∧ ∀ i, Right (G i) := by
  classical
  let T := univ.filter (Reachable F)
  have hf : F ∈ T := mem_filter.mpr ⟨mem_univ _,Reachable.refl⟩
  obtain ⟨G,hg,hmax⟩ := exists_max_image T (fun G => ∑ i, potential (G i)) ⟨F,hf⟩
  have h := (mem_filter.mp hg).2
  refine ⟨G,h,?_⟩
  intro i A ha x hx y hxy hy
  have hm := hmax (fun j => shift x y (G j)) (mem_filter.mpr ⟨mem_univ _,h.next hxy⟩)
  apply (potential_shift hxy (G i)).2 _ A ha hx hy
  refine le_antisymm (potential_shift hxy _).1 (le_of_not_gt fun hlt => ?_)
  exact (not_lt_of_ge hm) (sum_lt_sum (fun j _ => (potential_shift hxy (G j)).1)
    ⟨i,mem_univ _,hlt⟩)

end LargeK
