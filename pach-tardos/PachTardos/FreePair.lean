module

public import PachTardos.ParityValue

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}
variable {J E F : Finset (Fin n)} {u w : Word b} {r s : ℕ}
open Function
variable {j k : Fin n} {e f : ℕ}


lemma swap_shape (h : wordShape t A B) : wordShape t B A := by
  rcases h with ⟨m,I,z,hm,hI,hh⟩ | ⟨s,i,j,z,hs,hb,hi,hj,hij,hh⟩
  · exact .inl ⟨m,I,z,hm,hI,by unfold either at *; tauto⟩
  exact .inr ⟨s,i,j,z,hs,hb,hi,hj,hij,by unfold either at *; tauto⟩

lemma free_even (hb : valid b) (ht : 2 ≤ t) (hw : winsPair (prob b) t m)
    (hI : best (prob b) I m) (hf : ¬ binary b ⊆ I) : ∃ s, m = t+2*s := by
  rcases split_length hw.1 with h | ⟨s,rfl⟩
  · exact h
  have hh := best_binary hb hI hf
  have hl : t+2*s+1 < (binary b).card :=
    hI.1.ge.trans_lt (card_lt_card ⟨hh,hf⟩)
  have hn : (binary b).card ≤ n := by simpa using (binary b).card_le_univ
  let j : Fin n := ⟨t+2*s+1,by omega⟩
  have hp := prob_capped hb
  have h := (right_test hp ht (b := j) (s := s) rfl).mp (hw.dominates.2.2 (by omega))
  rw [odds_bit hb (i := j) hl,one_pow,one_mul] at h
  exact ((H_lt hp (by omega) hw.2.1).not_ge h).elim

lemma equal_balls (hw : winsPair (prob b) t (t+2*s))
    (hI : best (prob b) I (t+2*s)) (ha : A = ball I z s) (hd : B = ball I z s) :
    wordShape t A B := by
  refine .inl ⟨_,I,z,hw,hI,.inl ⟨?_,?_⟩⟩
  · rwa [show lo t (t+2*s) = s by unfold lo;omega]
  rwa [show hi t (t+2*s) = s by unfold hi lo;omega]

namespace Pair
variable (p : Pair t A B u i a J z s s)
include p

lemma parity_of_color (h : Bits b i j) (hJ : J = ordinary b i j) (he : e < 2)
    (hc : ∀ x ∈ A, dist J x z = s → color i j x = e) :
    A = parity i j z s e := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rw [mem_parity,← hJ,fee]
    rcases (p.outer hx).eq_or_lt with hh | hh
    · simp [hc x hx hh,hh]
    split <;> omega
  rw [h.card_parity z s he,← h.insert_ord,← hJ,← p.left,card_compress]

lemma one_bit (ht : 2 ≤ t) (hw : winsPair (prob b) t (t+2*s))
    (hI : best (prob b) (insert i J) (t+2*s))
    (hj : j ∉ insert i J) (hh : binary b = insert j (insert i J)) :
    wordShape t A B := by
  have hi := p.free
  have h : Bits b i j := ⟨mem_binary.mp (by rw [hh];simp),
    mem_binary.mp (by rw [hh];simp),by rintro rfl;simp at hj⟩
  have hJ : J = ordinary b i j := by
    have he := h.insert_ord
    rw [hh,erase_insert hj] at he
    simpa [erase_insert hi] using congrArg (fun K : Finset (Fin n) => K.erase i) he.symm
  have cc (x y : Word b) (hx : x ∈ A) (hx' : dist J x z = s)
      (hy : y ∈ A) (hy' : dist J y z = s) (e : x j = y j) : x i = y i := by
    apply p.connected (.inl ht) hx hx' hy hy'
    intro l hl hbl
    have hm := mem_binary.mpr hbl
    rw [hh] at hm
    rwa [(mem_insert.mp hm).resolve_right hl]
  obtain ⟨x,hx,hx',_⟩ := p.exists_boundary z
  by_cases he : ∀ y ∈ A, dist J y z = s → y i = x i
  · obtain ⟨ha,hb'⟩ := p.recover_both _ he
    exact equal_balls hw hI ha hb'
  push Not at he
  obtain ⟨w,hw',hw'',hwi⟩ := he
  have hwj : w j ≠ x j := fun e => hwi (cc w x hw' hw'' hx hx' e)
  have hc (y : Word b) (hy : y ∈ A) (hy' : dist J y z = s) :
      color i j y = color i j x := by
    by_cases e : y j = x j
    · simp [color,e,cc y x hy hy' hx hx' e]
    have ef : y j = w j := by have := h.right;omega
    have hyw : color i j y = color i j w := by simp [color,ef,cc y w hy hy' hw' hw'' ef]
    exact hyw.trans (h.opposite hwi hwj)
  have he' := color_lt i j x
  have hd (y : Word b) (hy : y ∈ B) (hy' : dist J y z = s) :
      color i j y = 1-color i j x := by
    obtain ⟨v,hv,hv',hvi,hvo⟩ := p.flip.neighbor hy hy' Pattern.refl
    have hn : color i j v ≠ color i j y := by
      simpa [color,Nat.add_comm] using h.flip.differ (hvo j hj) hvi.symm
    rw [hc v hv hv'] at hn
    have := color_lt i j y
    omega
  have hsize : (binary b).card = t+2*s+1 := by rw [hh,card_insert_of_notMem hj,hI.1]
  exact twisted h hw hsize (by omega) (p.parity_of_color h hJ he' hc)
    (p.flip.parity_of_color h hJ (by omega) hd)
end Pair

lemma reverse_listed_ball (hb : valid b) (ht : 2 ≤ t) (hw : winsPair (prob b) t m)
    (hI : best (prob b) I m) (h : agree t A B)
    (ha : compress u i a A = ball I z (lo t m)) (hd : compress u i a B = ball I z (hi t m)) :
    wordShape t A B := by
  by_cases hf : binary b ⊆ I
  · obtain ⟨v,hv⟩ := reverse_ball hb.2 (by omega) (.inl ht)
      (by rw [hI.1];have := hw.1;unfold hi lo;omega) hf h ha hd
    exact .inl ⟨_,I,v,hw,hI,.inl hv⟩
  obtain ⟨s,rfl⟩ := free_even hb ht hw hI hf
  rw [show lo t (t+2*s) = s by unfold lo;omega] at ha
  rw [show hi t (t+2*s) = s by unfold hi lo;omega] at hd
  by_cases hi : i ∈ I
  · obtain ⟨j,hj,hj'⟩ := not_subset.mp hf
    have he := free_unique hb hI (free_limit hb ht (hw.single (prob_capped hb))) hj hj'
    have p : Pair t A B u i a (I.erase i) z s s :=
      ⟨hb.2,by omega,notMem_erase _ _,by rw [card_erase_add_one hi,hI.1];omega,h,
        by rwa [insert_erase hi],by rwa [insert_erase hi]⟩
    exact p.one_bit ht hw (by rwa [insert_erase hi]) (j := j) (by rwa [insert_erase hi])
      (by rwa [insert_erase hi])
  exact equal_balls hw hI (reverse_free hi ha) (reverse_free hi hd)
end PT.W
