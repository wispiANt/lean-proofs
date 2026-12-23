module
public import FourHoles.Sharp.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {A B R S : Finset Point} {a b c z v p : Point}

def precedes (a b z : Point) := area a b z < 0
def Clear (A : Finset Point) (z a b : Point) :=
  ∀ p ∈ A, precedes a p z → precedes p b z → ¬Turn a p b

theorem precedes.ne (h : precedes a b z) : a ≠ b := by
  intro e
  subst b
  simp [precedes,area] at h

theorem precedes.change (h : precedes a b z) (m : Misses A B)
    (ha : a ∈ A) (hb : b ∈ A) (hz : z ∈ B) (hv : v ∈ B) : precedes a b v := by
  have t := (sideIff m hb ha h.ne.symm hz hv)
  unfold Turn at t
  rw [reverseArea,reverseArea a b v,neg_pos,neg_pos] at t
  exact t.mp h

theorem Clear.change (h : Clear A z a b) (m : Misses A B)
    (ha : a ∈ A) (hb : b ∈ A) (hz : z ∈ B) (hv : v ∈ B) : Clear A v a b := by
  intro p hp u w
  exact h p hp (u.change m ha hp hv hz) (w.change m hp hb hv hz)

theorem EmptyTri.perm (h : EmptyTri S a b c) : EmptyTri S c a b := by
  intro p hp mem
  rw [show ({c,a,b} : Set Point) = {a,b,c} by ext; simp; tauto] at mem
  have t := h _ hp mem
  tauto

theorem clearEmpty (g : GeneralPosition (A ∪ B)) (dis : Disjoint A B) (m : Misses B A)
    (ha : a ∈ A) (hb : b ∈ A) (hz : z ∈ B) (ab : precedes a b z) (h : Clear A z a b) :
    EmptyTri (A ∪ B) a b z := by
  intro p hp mem
  by_cases ea : p = a
  · exact .inl ea
  by_cases eb : p = b
  · exact .inr (.inl eb)
  by_cases ez : p = z
  · exact .inr (.inr ez)
  have az : a ≠ z := fun e => Finset.disjoint_left.mp dis ha (e.symm ▸ hz)
  have bz : b ≠ z := fun e => Finset.disjoint_left.mp dis hb (e.symm ▸ hz)
  have ua : a ∈ A ∪ B := Finset.mem_union_left _ ha
  have ub : b ∈ A ∪ B := Finset.mem_union_left _ hb
  have uz : z ∈ A ∪ B := Finset.mem_union_right _ hz
  have s := gpArea g ua ub hp ab.ne (Ne.symm ea) (Ne.symm eb)
  have l := gpArea g ua uz hp az (Ne.symm ea) (Ne.symm ez)
  have r := gpArea g uz ub hp bz.symm (Ne.symm ez) (Ne.symm eb)
  have ap : 0 < area a z p := by
    apply (edge (a := a) (b := z) (c := b) _ l).mpr
    · rw [swapLast,neg_pos]; exact ab
    · rwa [show ({a,z,b} : Set Point) = {a,b,z} by ext; simp; tauto]
  have pb : 0 < area z b p := by
    apply (edge (a := z) (b := b) (c := a) _ r).mpr
    · rw [rotate a z b,swapLast,neg_pos]; exact ab
    · rwa [show ({z,b,a} : Set Point) = {a,b,z} by ext; simp; tauto]
  exfalso
  rcases Finset.mem_union.mp hp with pa|pb'
  · have t : area a b p < 0 := lt_of_le_of_ne
      (le_of_not_gt (fun pos => (not_lt.mpr (le_of_lt ab)) ((edge mem s).mp pos))) s
    apply h p pa
    · unfold precedes; rw [swapLast]; exact neg_neg_of_pos ap
    · unfold precedes; rw [rotate z p b,swapLast]; exact neg_neg_of_pos pb
    · unfold Turn; rw [swapLast,neg_pos]; exact t
  · have t : 0 < area z p a := by rwa [rotate]
    have f : 0 < area z p b := (sideIff m hz pb' (Ne.symm ez) ha hb).mp t
    rw [swapLast,neg_pos] at f
    exact lt_asymm pb f
end FourHoles.CornerGeometry
