module

public import PachTardos.BallGraph

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}
variable {J E F : Finset (Fin n)} {u w : Word b} {r s : ℕ}

open Function

lemma card_ball (hb : ∀ j, 2 ≤ b j) (x z : Word b) (I : Finset (Fin n)) (r : ℕ) :
    (ball I x r).card = (ball I z r).card := by
  have hh : ((ball I x r).card : ℝ) = (ball I z r).card := by
    rw [ball_eq,ball_eq,card_lift hb,card_lift hb]
  exact_mod_cast hh

namespace Pair
variable (p : Pair t A B u i a J z r s)
include p

lemma exists_boundary (x : Word b) :
    ∃ y ∈ A, dist J y z = r ∧ ∀ j ∉ insert i J, y j = x j := by
  have h := p.size
  have ht := p.pos
  obtain ⟨E,he,hc⟩ := exists_subset_card_eq (show r ≤ J.card by omega)
  obtain ⟨y,hy,hy',ho⟩ := boundary p.valid p.free p.left ⟨he,hc⟩ x
  exact ⟨y,hy,(congrArg card hy').trans hc,ho⟩

lemma outer (hx : x ∈ A) : dist J x z ≤ r := by
  have h := comp_mem (u := u) (a := a) hx
  rw [p.left,ball,mem_filter,dist_insert p.free,move_off.dist_eq p.free] at h
  omega

lemma recover (d : Fin (b i)) (he : ∀ x ∈ A, dist J x z = r → x i = d) :
    A = ball (insert i J) (update z i d) r := by
  refine eq_of_subset_of_card_le ?_ (by rw [card_ball p.valid _ z,← p.left,card_compress])
  intro x hx
  have hh : dist J x (update z i d) = dist J x z := by
    unfold dist
    congr 1
    exact filter_congr fun j hj => by rw [update_of_ne (show j ≠ i by rintro rfl; exact p.free hj)]
  rw [ball,mem_filter,dist_insert p.free,hh,update_self]
  refine ⟨mem_univ _,?_⟩
  rcases (p.outer hx).eq_or_lt with h | h
  · simp [he x hx h,h]
  split <;> omega

lemma recover_both (d : Fin (b i)) (he : ∀ x ∈ A, dist J x z = r → x i = d) :
    A = ball (insert i J) (update z i d) r ∧ B = ball (insert i J) (update z i d) s := by
  refine ⟨p.recover d he,p.flip.recover d ?_⟩
  intro y hy hh
  obtain ⟨x,hx,hx',e,_⟩ := p.flip.neighbor hy hh Pattern.refl
  exact e.trans (he x hx hx')

lemma no_bits (ht : 2 ≤ t ∨ r = 0) (hf : binary b ⊆ insert i J) :
    ∃ w, A = ball (insert i J) w r ∧ B = ball (insert i J) w s := by
  obtain ⟨x,hx,hx',_⟩ := p.exists_boundary z
  refine ⟨_,p.recover_both (x i) ?_⟩
  intro y hy hh
  exact p.connected ht hy hh hx hx' fun j hj hb =>
    (hj (hf (mem_filter.mpr ⟨mem_univ _,hb⟩))).elim
end Pair

theorem reverse_ball (hb : ∀ j, 2 ≤ b j) (ht : 1 ≤ t) (h : 2 ≤ t ∨ r = 0)
    (hc : I.card = t+r+s) (hf : binary b ⊆ I) (hag : agree t A B)
    (ha : compress u i a A = ball I z r) (hd : compress u i a B = ball I z s) :
    ∃ w, A = ball I w r ∧ B = ball I w s := by
  by_cases hi : i ∈ I
  · have he := insert_erase hi
    have hsize : (I.erase i).card + 1 = t+r+s := by rw [card_erase_add_one hi,hc]
    have p : Pair t A B u i a (I.erase i) z r s :=
      ⟨hb,ht,notMem_erase _ _,hsize,hag,by rwa [he],by rwa [he]⟩
    simpa only [he] using p.no_bits h (by rwa [he])
  exact ⟨z,reverse_free hi ha,reverse_free hi hd⟩

def BallPair (t : ℕ) (A B : Row b) :=
  ∃ k I z, winsPair (prob b) t k ∧ best (prob b) I k ∧
    either A B (ball I z (lo t k)) (ball I z (hi t k))

theorem nonbinary (hb : valid b) (hf : binary b = ∅) (ht : 2 ≤ t)
    (hw : winsPair (prob b) t m) (h : agree t A B)
    (he : value A B = Q b ^ 2 * P (prob b) t m) : BallPair t A B := by
  refine W.induction (center hb.2)
    (fun X Y => value X Y = Q b ^ 2 * P (prob b) t m → BallPair t X Y) ?_ ?_ h he
  · intro X Y hc hs _ hv
    obtain ⟨k,K,hk,hK,hh⟩ := stable_balls hb ht hw hc hs hv
    exact ⟨k,K,_,hk,hK,hh⟩
  intro X Y hc j d _ ih hv
  obtain ⟨k,K,v,hk,hK,hh⟩ := ih (by rwa [value_compress])
  have hsize : K.card = t + lo t k + hi t k := by
    rw [hK.1]
    have := hk.1
    unfold hi lo
    omega
  have hs : binary b ⊆ K := by simp [hf]
  rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · obtain ⟨w,hw'⟩ := reverse_ball hb.2 (by omega) (.inl ht) hsize hs hc h1 h2
    exact ⟨k,K,w,hk,hK,.inl hw'⟩
  · obtain ⟨w,hx,hy⟩ := reverse_ball hb.2 (by omega) (.inl ht) hsize hs (symm hc) h2 h1
    exact ⟨k,K,w,hk,hK,.inr ⟨hy,hx⟩⟩
end PT.W
