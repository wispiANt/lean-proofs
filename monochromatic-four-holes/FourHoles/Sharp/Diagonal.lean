module
public import FourHoles.Sharp.Blocker
public import FourHoles.Sharp.Packet
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {a b c d p : Point} {S R B Q : Finset Point}

theorem gpArea (g : GeneralPosition S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : area a b c ≠ 0 := by
  have sub : ({a,b,c} : Finset Point) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  obtain ⟨x,hx,y,hy,z,hz,n⟩ := g _ sub (by simp [ab,ac,bc])
  intro e
  apply n
  have f : area b c a = 0 := (rotate a b c).trans e
  have k : area c a b = 0 := (rotate b c a).trans f
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy hz
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl <;>
    first | assumption | (rw [reverseArea]; simp only [neg_eq_zero]; assumption) |
      (unfold area; ring)

def EmptyTri (S : Finset Point) (a b c : Point) : Prop :=
  ∀ p ∈ S, p ∈ convexHull ℝ ({a,b,c} : Set Point) → p = a ∨ p = b ∨ p = c

def Quad (Q : Finset Point) (a b c d : Point) : Prop :=
  ∀ x, x ∈ Q ↔ x = a ∨ x = b ∨ x = c ∨ x = d

theorem Quad.roll (h : Quad Q a b c d) : Quad Q b c d a := by
  intro x
  rw [h x]
  tauto

theorem extreme (h : Quad Q a b c d) (abc : 0 < area a b c) (acd : 0 < area a c d) :
    b ∉ convexHull ℝ ((Q : Set Point) \ {b}) := by
  intro mem
  have t : 0 ≤ area a c b := by
    apply convexHull_min _ (weak a c) mem
    intro x hx
    have ne : x ≠ b := hx.2
    change 0 ≤ area a c x
    rcases (h x).mp hx.1 with rfl|rfl|rfl|rfl
    · simp [area]
    · contradiction
    · simp [area, mul_comm]
    · exact acd.le
  have e : area a c b = -area a b c := by unfold area; ring
  rw [e] at t
  exact abc.not_ge (neg_nonneg.mp t)

theorem supportStrict (h : Quad Q a b c d) (abc : 0 < area a b c)
    (abd : 0 < area a b d) (mem : p ∈ convexHull ℝ (Q : Set Point))
    (n : area a b p ≠ 0) : 0 < area a b p := by
  apply lt_of_le_of_ne _ n.symm
  apply convexHull_min _ (weak a b) mem
  intro x hx
  change 0 ≤ area a b x
  rcases (h x).mp hx with rfl|rfl|rfl|rfl
  · simp [area]
  · simp [area,mul_comm]
  · exact abc.le
  · exact abd.le

theorem posDistinct (h : 0 < area a b c) : a ≠ b := by
  rintro rfl
  simp [area] at h

theorem diagonal (g : GeneralPosition (R ∪ B))
    (mono : ({a,b,c,d} : Finset Point) ⊆ R ∨ ({a,b,c,d} : Finset Point) ⊆ B)
    (abc : 0 < area a b c) (abd : 0 < area a b d)
    (acd : 0 < area a c d) (bcd : 0 < area b c d)
    (e : EmptyTri (R ∪ B) a b c) (f : EmptyTri (R ∪ B) a c d) : HasHole R B := by
  let Q : Finset Point := {a,b,c,d}
  have h : Quad Q a b c d := by intro x; simp [Q]
  have sub : Q ⊆ R ∪ B := by
    intro x hx
    exact Finset.mem_union.mpr (mono.imp (fun t => t hx) (fun t => t hx))
  have cda : 0 < area c d a := by rwa [rotate]
  have dab : 0 < area d a b := by rw [rotate,rotate]; exact abd
  have ab := posDistinct abc
  have ac := posDistinct acd
  have ad := (posDistinct dab).symm
  have bc := posDistinct bcd
  have bd : b ≠ d := posDistinct (show 0 < area b d a by rwa [rotate])
  have cd := posDistinct cda
  refine ⟨Q,by simp [Q,ab,ac,ad,bc,bd,cd],mono,?_,?_⟩
  · intro p hp
    rcases (h p).mp hp with rfl|rfl|rfl|rfl
    · exact extreme h.roll.roll.roll dab (by rw [rotate,rotate]; exact bcd)
    · exact extreme h abc acd
    · exact extreme h.roll bcd (by rw [rotate,rotate]; exact dab)
    · exact extreme h.roll.roll cda (by rw [rotate,rotate]; exact abc)
  intro p hp mem
  by_cases inside : p ∈ Q
  · exact inside
  have nz : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → area x y p ≠ 0 := by
    intro x hx y hy xy
    exact gpArea g (sub hx) (sub hy) (Finset.mem_union.mpr hp) xy
      (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  have ha : a ∈ Q := by simp [Q]
  have hb : b ∈ Q := by simp [Q]
  have hc : c ∈ Q := by simp [Q]
  have hd : d ∈ Q := by simp [Q]
  have u := supportStrict h abc abd mem (nz a ha b hb ab)
  have v := supportStrict h.roll bcd (by rwa [rotate]) mem (nz b hb c hc bc)
  have w := supportStrict h.roll.roll cda (by rwa [rotate]) mem (nz c hc d hd cd)
  have z := supportStrict h.roll.roll.roll dab (by rwa [rotate]) mem (nz d hd a ha ad.symm)
  rcases lt_or_gt_of_ne (nz a ha c hc ac) with t|t
  · have ca : 0 < area c a p := by rw [reverseArea]; exact neg_pos.mpr t
    have r := e p (Finset.mem_union.mpr hp)
      (triangle (by simp) (by simp) (by simp) abc.ne' (div_pos v abc) (div_pos ca abc) (div_pos u abc))
    rcases r with rfl|rfl|rfl <;> assumption
  · have r := f p (Finset.mem_union.mpr hp)
      (triangle (by simp) (by simp) (by simp) acd.ne' (div_pos w acd) (div_pos z acd) (div_pos t acd))
    rcases r with rfl|rfl|rfl <;> assumption

theorem swapLast (a b c : Point) : area a c b = -area a b c := by
  unfold area
  ring

theorem EmptyTri.swap (e : EmptyTri S a b c) : EmptyTri S a c b := by
  intro x hx mem
  rw [show ({a,c,b} : Set Point) = {a,b,c} by ext; simp; tauto] at mem
  have t := e _ hx mem
  tauto

/-- The four clauses for the diagonal test, including both orientations. -/
theorem forbidden (g : GeneralPosition (R ∪ B)) (no : ¬ HasHole R B)
    (mono : ({a,b,c,d} : Finset Point) ⊆ R ∨ ({a,b,c,d} : Finset Point) ⊆ B)
    (ab : a 0 < b 0) (bc : b 0 < c 0) (cd : c 0 < d 0)
    (A : area a b c ≠ 0) (C : area a c d ≠ 0)
    (D : area b c d ≠ 0) (J : area a b d ≠ 0) :
    (EmptyTri (R ∪ B) a b c → EmptyTri (R ∪ B) a c d →
      ¬ (Turn a b c ↔ Turn b c d)) ∧
    (EmptyTri (R ∪ B) a b d → EmptyTri (R ∪ B) a c d →
      (Turn a b d ↔ Turn a c d)) := by
  obtain ⟨h,k⟩ := packet a b c d ab bc cd
  unfold BetweenSigns Turn at h k
  have flip : ∀ {x : ℝ}, x ≠ 0 → ¬ 0 < x → 0 < -x :=
    by intro x n t; exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt t) n)
  have perm : ∀ x y z : Point, ({a,x,y,z} : Finset Point) = {a,b,c,d} →
      ({a,x,y,z} : Finset Point) ⊆ R ∨ ({a,x,y,z} : Finset Point) ⊆ B :=
    fun _ _ _ eq => eq.symm ▸ mono
  constructor
  · intro e f same
    unfold Turn at same
    by_cases t : 0 < area a b c
    · exact no (diagonal g mono t (by grind only) (by grind only) (same.mp t) e f)
    · have n := flip A t
      have m := flip D (by grind only)
      have o := flip C (by grind only)
      have l := flip J (by grind only)
      apply no
      apply diagonal g (perm d c b (by clear * - a b c d; ext; simp; tauto)) _ _ _ _ f.swap e.swap
      · rw [swapLast]; exact o
      · rw [swapLast]; exact l
      · rw [swapLast]; exact n
      · rw [reverseArea,rotate]; exact m
  · intro e f
    unfold Turn
    constructor
    · intro j
      by_contra nc
      have t : 0 < area a b c := by grind only
      have m := flip D (by grind only)
      apply no
      apply diagonal g (perm b d c (by clear * - a b c d; ext; simp; tauto)) j t _ _ e f.swap
      · rw [swapLast]; exact flip C nc
      · rw [swapLast]; exact m
    · intro cpos
      by_contra nj
      have t : 0 < area b c d := by grind only
      have m := flip A (by grind only)
      apply no
      apply diagonal g (perm c d b (by clear * - a b c d; ext; simp; tauto)) cpos _ _ _ f e.swap
      · rw [swapLast]; exact m
      · rw [swapLast]; exact flip J nj
      · rw [rotate]; exact t

end FourHoles.CornerGeometry
