module

public import PachTardos.ParityGraph

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}
variable {J E F : Finset (Fin n)} {u w : Word b} {r s : ℕ}
open Function
variable {j k : Fin n} {e f : ℕ}

variable {d : Fin (b k)} {v : Word b}

namespace Rows
variable (g : Rows t A B u i j k d J z s e f)
include g

lemma attach (hx : x ∈ A) (hs : dist J x z + fee i j x e = s) :
    ∃ y ∈ B, color i j y = f ∧ dist J y z = s ∧ x k = y k := by
  have hh := g.colors
  by_cases hc : color i j x = e
  · rw [fee,if_pos hc,add_zero] at hs
    obtain ⟨y,hy,hy',hcy,hd,fx,_⟩ :=
      g.correct_partner (show LST.Seed J s (err J x z) from ⟨err_sub,hs⟩) x x
    exact ⟨y,hy,hcy,hy',g.force_one g.cross hx hy fx hd (by omega) (by omega)⟩
  rw [fee,if_neg hc] at hs
  have hv := g.spare
  obtain ⟨D,hD,hd⟩ := room (s := s) (by omega)
    (show LST.Seed J (dist J x z) (err J x z) from ⟨err_sub,rfl⟩)
  obtain ⟨v,hvi,hvj,hvc⟩ := g.opposite_pattern x
  have he : color i j v = f := by have := color_lt i j x;omega
  obtain ⟨y,hy,hey,hi,hj,fx,_⟩ := g.paint g.right hD.1 v x x (by simp [fee,he,hD.2])
  have hy' : dist J y z = s := (congrArg card hey).trans hD.2
  exact ⟨y,hy,(matching hi hj).trans he,hy',g.force_both (z := z) g.cross hx hy fx
    (by rwa [hey]) (by omega) (by rwa [hi]) (by rwa [hj])⟩

lemma recover (v : Fin (b k)) (h : ∀ x ∈ A, dist J x z + fee i j x e = s → x k = v) :
    A = parity i j (update z k v) s e := by
  have he : e < 2 := by have := g.colors;omega
  refine eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    have hh := comp_mem (u := u) (a := d) hx
    rw [g.left,mem_parity,g.ord,dist_insert g.out,move_off.dist_eq g.out,
      move_off.fee_eq g.ik g.jk] at hh
    rw [mem_parity,g.ord,dist_insert g.out,off_dist (change_off _ _) g.out,update_self]
    by_cases hc : dist J x z + fee i j x e = s
    · rw [if_pos (h x hx hc)]
      omega
    split <;> omega
  rw [← card_compress (A := A) (z := u) (a := d),g.left,
    g.bits.card_parity _ _ he,g.bits.card_parity _ _ he,card_ball g.valid.2 _ z]

theorem common_center :
    ∃ z', A = parity i j z' s e ∧ B = parity i j z' s f := by
  obtain ⟨E,hE,hc⟩ := exists_subset_card_eq (show s ≤ J.card by have := g.spare;omega)
  obtain ⟨x,hx,he,hx'⟩ := g.correct ⟨hE,hc⟩
  have hs : dist J x z = s := (congrArg card he).trans hc
  have hb (y) (hy : y ∈ B) (hy' : dist J y z + fee i j y f = s) : y k = x k := by
    obtain ⟨w,hw,hw',hc',hwy⟩ := g.flip.attach hy hy'
    exact hwy.trans (g.connected hw hx hw' hx' hc' hs)
  refine ⟨_,g.recover (x k) ?_,g.flip.recover (x k) hb⟩
  intro v hv hv'
  obtain ⟨w,hw,hw',hc',hwv⟩ := g.attach hv hv'
  exact hwv.trans (hb w hw (by simp [hc',fee,hw']))
end Rows

theorem reverse_parity (hb : valid b) (ht : 2 ≤ t) (hw : winsPair (prob b) t (t+2*s))
    (hc : (binary b).card = t+2*s+1) (h : Bits b i j) (he : e+f = 1)
    (hag : agree t A B) (hd : d ≠ u k)
    (ha : compress u k d A = parity i j z s e) (hh : compress u k d B = parity i j z s f) :
    wordShape t A B := by
  by_cases hk : k ∈ binary b
  · have hi : i ≠ k := by
      rintro rfl
      exact frozen_left hb h (by omega) (by have := h.size;omega) hd ha
    have hj : j ≠ k := by
      rintro rfl
      rw [parity_comm] at ha
      exact frozen_left hb h.flip (by omega) (by have := h.flip.size;omega) hd ha
    have hkm : k ∈ ordinary b i j :=
      mem_erase.mpr ⟨hj.symm,mem_erase.mpr ⟨hi.symm,hk⟩⟩
    have g : Rows t A B u i j k d ((ordinary b i j).erase k) z s e f := by
      refine ⟨⟨hb,h,hi,hj,notMem_erase _ _,(insert_erase hkm).symm,?_,ht⟩,he,hag,ha,hh⟩
      rw [card_erase_of_mem hkm]
      have := h.size
      omega
    obtain ⟨v,hv,hv'⟩ := g.common_center
    exact twisted h hw hc he hv hv'
  exact twisted h hw hc he (parity_free hk h ha) (parity_free hk h hh)
end PT.W
