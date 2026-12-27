module

public import PachTardos.OneRow
public import PachTardos.Three

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}
variable {J E F : Finset (Fin n)} {u w : Word b} {r s : ℕ}
open Function
variable {j k : Fin n} {e f : ℕ}


def ordinary (b : Sizes n) (i j : Fin n) := ((binary b).erase i).erase j
def color (i j : Fin n) (x : Word b) := ((x i).val + (x j).val) % 2
def fee (i j : Fin n) (x : Word b) (e : ℕ) := if color i j x = e then 0 else 1

lemma mem_parity : x ∈ parity i j z s e ↔ dist (ordinary b i j) x z + fee i j x e ≤ s := by
  simp only [parity,mem_filter,mem_univ,true_and]
  rfl

structure Bits (b : Sizes n) (i j : Fin n) : Prop where
  left : b i = 2
  right : b j = 2
  ne : i ≠ j

lemma off_dist (hx : Off i x y) (hi : i ∉ J) : dist J z x = dist J z y := by
  unfold dist
  congr 1
  refine filter_congr fun l hl => ?_
  rw [hx l (by rintro rfl;contradiction)]

lemma change_off (x : Word b) (a : Fin (b i)) : Off i (update x i a) x :=
  fun _ h => update_of_ne h _ _

lemma same_update (hx : Off i x y) (he : x i = y i) : x = y := by
  funext j
  by_cases e : j = i
  · subst j;exact he
  exact hx j e

lemma color_lt (i j : Fin n) (x : Word b) : color i j x < 2 := Nat.mod_lt _ (by decide)

namespace Bits
variable (h : Bits b i j)
include h
lemma flip : Bits b j i := ⟨h.right,h.left,h.ne.symm⟩
lemma size : (ordinary b i j).card + 2 = (binary b).card := by
  have hi := mem_binary.mpr h.left
  have hj := mem_binary.mpr h.right
  unfold ordinary
  rw [card_erase_of_mem (mem_erase.mpr ⟨h.ne.symm,hj⟩),card_erase_of_mem hi]
  have := card_pos.mpr (show ((binary b).erase i).Nonempty from ⟨j,mem_erase.mpr ⟨h.ne.symm,hj⟩⟩)
  rw [card_erase_of_mem hi] at this
  omega

lemma insert_ord : insert i (ordinary b i j) = (binary b).erase j := by
  ext l
  by_cases e : l = i
  · simp [e,h.ne,h.left]
  simp [ordinary,e]

lemma choose_left (x : Word b) (he : e < 2) :
    ∃ v : Fin (b i), color i j (update x i v) = e := by
  have hi := h.left
  refine ⟨⟨(e+(x j).val)%2,by omega⟩,?_⟩
  simp only [color,update_self,update_of_ne h.ne.symm]
  omega

lemma opposite (hx : x i ≠ y i) (hy : x j ≠ y j) : color i j x = color i j y := by
  have h1 := h.left
  have h2 := h.right
  unfold color
  omega

lemma differ (hx : x i ≠ y i) (hy : x j = y j) : color i j x ≠ color i j y := by
  have h1 := h.left
  unfold color
  rw [hy]
  omega

lemma one_same (hc : color i j x ≠ color i j y) :
    (x i = y i ∧ x j ≠ y j) ∨ (x i ≠ y i ∧ x j = y j) := by
  by_cases e : x i = y i
  · exact .inl ⟨e,fun e' => hc (by simp [color,e,e'])⟩
  exact .inr ⟨e,by_contra fun h' => hc (h.opposite e h')⟩

lemma card_parity (z : Word b) (s : ℕ) (he : e < 2) :
    (parity i j z s e).card = (ball ((binary b).erase j) z s).card := by
  let J := ordinary b i j
  have hi : i ∉ J := by simp [J,ordinary]
  let v (x : Word b) : Fin (b i) := (h.choose_left x he).choose
  have hv (x) : color i j (update x i (v x)) = e := (h.choose_left x he).choose_spec
  let g (x : Word b) := update x i (Equiv.swap (v x) (z i) (x i))
  have ho (x) : Off i (g x) x := change_off _ _
  have hg (x) : v (g x) = v x := by
    by_contra hn
    apply h.differ (x := update (g x) i (v (g x))) (y := update x i (v x))
      (by simpa) (by simp [h.ne.symm,ho x j h.ne.symm]) ((hv _).trans (hv _).symm)
  have hinv (x) : g (g x) = x := by
    refine same_update (i := i) (fun l hl => (ho _ l hl).trans (ho _ l hl)) ?_
    change update _ i _ i = _
    rw [update_self,hg]
    simp [g]
  have hm (x : Word b) : x ∈ parity i j z s e ↔ g x ∈ ball ((binary b).erase j) z s := by
    have hc : color i j x = e ↔ x i = v x := by
      constructor
      · intro hh
        by_contra hn
        exact h.differ (y := update x i (v x)) (by simpa) (by simp [h.ne.symm]) (hh.trans (hv _).symm)
      intro hh
      have hh' := hv x
      rwa [← hh,update_eq_self] at hh'
    have hgi : g x i = z i ↔ x i = v x := by
      change update _ i _ i = _ ↔ _
      rw [update_self,Equiv.apply_eq_iff_eq_symm_apply]
      simp
    simp only [ball,mem_filter,mem_univ,true_and]
    rw [mem_parity,← h.insert_ord,dist_insert hi,
      (ho x).dist_eq hi,fee,if_congr hc rfl rfl,if_congr hgi rfl rfl]
  exact card_bij' (fun x _ => g x) (fun x _ => g x) (fun x hx => (hm x).mp hx)
    (fun x hx => (hm _).mpr (by rwa [hinv])) (fun x _ => hinv x) (fun x _ => hinv x)
end Bits
end PT.W
