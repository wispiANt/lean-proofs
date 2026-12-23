module
public import FourHoles.Sharp.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {A B R S : Finset Point} {a b x y : Point}

theorem secantSide (m : Misses A B) (ha : a ∈ A) (hb : b ∈ A) (ne : a ≠ b)
    (hx : x ∈ convexHull ℝ (B : Set Point)) (hy : y ∈ convexHull ℝ (B : Set Point))
    (pos : 0 < area a b x) : 0 < area a b y := by
  by_contra h
  have hn : area a b y < 0 := lt_of_le_of_ne (le_of_not_gt h) (m a ha b hb ne y hy)
  let d := area a b x - area a b y
  have dp : 0 < d := sub_pos.mpr (hn.trans pos)
  let u := -area a b y / d
  let v := area a b x / d
  have sum : u + v = 1 := by
    unfold u v
    rw [←add_div,div_eq_iff dp.ne']
    unfold d
    ring
  have mem := convex_convexHull ℝ (B : Set Point) hx hy (div_pos (neg_pos.mpr hn) dp).le
    (div_pos pos dp).le sum
  apply m a ha b hb ne _ mem
  change area a b (u • x + v • y) = 0
  have lin : area a b (u • x + v • y) = u * area a b x + v * area a b y := by
    simp only [area,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [show u = 1-v by linarith]
    ring
  rw [lin]
  unfold u v
  ring

theorem sideIff (m : Misses A B) (ha : a ∈ A) (hb : b ∈ A) (ne : a ≠ b)
    (hx : x ∈ B) (hy : y ∈ B) : Turn a b x ↔ Turn a b y :=
  let fx := subset_convexHull ℝ (B : Set Point) (show x ∈ (B : Set Point) from hx)
  let fy := subset_convexHull ℝ (B : Set Point) (show y ∈ (B : Set Point) from hy)
  ⟨secantSide m ha hb ne fx fy,secantSide m ha hb ne fy fx⟩

def Island (S A : Finset Point) :=
  A ⊆ S ∧ ∀ p ∈ S, p ∈ convexHull ℝ (A : Set Point) → p ∈ A

theorem splitIsland (m : Misses B A) (size : 2 ≤ B.card) : Island (A ∪ B) A := by
  refine ⟨Finset.subset_union_left,?_⟩
  intro p hp h
  rcases Finset.mem_union.mp hp with a|b
  · exact a
  obtain ⟨q,qb,ne⟩ := Finset.exists_mem_ne (show 1 < B.card by omega) p
  exact False.elim (m p b q qb ne.symm p h (by simp [area]))

theorem Island.trans (h : Island S A) (g : Island A B) : Island S B := by
  refine ⟨g.1.trans h.1,?_⟩
  intro p hp mem
  exact g.2 p (h.2 p hp (convexHull_mono (Finset.coe_subset.mpr g.1) mem)) mem

theorem Island.avoid (h : Island (R ∪ B) A) (no : ¬HasHole R B) :
    ¬HasHole (A ∩ R) (A ∩ B) := by
  rintro ⟨q,size,col,ext,emp⟩
  have sub : q ⊆ A := col.elim (fun c => c.trans Finset.inter_subset_left)
    (fun c => c.trans Finset.inter_subset_left)
  apply no
  refine ⟨q,size,col.imp (fun c => c.trans Finset.inter_subset_right)
    (fun c => c.trans Finset.inter_subset_right),ext,?_⟩
  intro p hp mem
  have pa := h.2 p (Finset.mem_union.mpr hp) (convexHull_mono (Finset.coe_subset.mpr sub) mem)
  exact emp p (hp.imp (fun pr => Finset.mem_inter.mpr ⟨pa,pr⟩)
    (fun pb => Finset.mem_inter.mpr ⟨pa,pb⟩)) mem

end FourHoles.CornerGeometry
