module

public import PachTardos.Flat
public import PachTardos.Segment

@[expose] public section

namespace PT.Height
open Finset PT.Rank
variable {α : Type*} [DecidableEq α] {C J : Finset α} {i b : α}
  {K k : ℤ} {f : Face α} {w : α → ℝ}

lemma plus_left (hc : b ∉ C) (hb : b ∉ J) :
    plus b (rowL C (insert b J) f) = rowL C J (fun Z => f (insert b Z)) := by
  ext E
  rw [plus,mem_filter,rowL_iff,rowL_iff,union_insert]
  by_cases hn : b ∈ E
  · have h : ¬ E ⊆ C ∪ J := fun hh => (show b ∉ C ∪ J by simp [hc,hb]) (hh hn)
    simp [hn,h]
  have h2 : insert b J \ E = insert b (J \ E) := by
    ext x
    by_cases h : x = b <;> simp [h,hn]
  have h3 : E ⊆ insert b (C ∪ J) ↔ E ⊆ C ∪ J :=
    ⟨fun h x hx => (mem_insert.mp (h hx)).resolve_left
      (fun e => hn (e ▸ hx)),fun h => h.trans (subset_insert _ _)⟩
  simp [h2,h3,hn]

lemma plus_right (hc : b ∉ C) (hb : b ∉ J) :
    plus b (rowR C (insert b J) K f) = rowR C J K f := by
  ext E
  rw [plus,mem_filter,rowR_iff,rowR_iff,union_insert]
  by_cases hn : b ∈ E
  · have h : ¬ E ⊆ C ∪ J := fun hh => (show b ∉ C ∪ J by simp [hc,hb]) (hh hn)
    simp [hn,h]
  have h2 : insert b J ∩ E = J ∩ E := by
    ext x
    by_cases h : x = b <;> simp [h,hn]
  have h3 : E ⊆ insert b (C ∪ J) ↔ E ⊆ C ∪ J :=
    ⟨fun h x hx => (mem_insert.mp (h hx)).resolve_left
      (fun e => hn (e ▸ hx)),fun h => h.trans (subset_insert _ _)⟩
  simp [h2,h3,hn]

lemma singleton_left (hi : i ∉ C) (f : Face α) :
    weight w (rowL C {i} f) = w i * cutMass w C (f ∅) + cutMass w C (f {i}) := by
  have hd : Disjoint C (insert i ∅) := by simp [hi]
  simpa [massL,wt] using faceL (w := w) hd (notMem_empty _) f

lemma singleton_right (hi : i ∉ C) (f : Face α) :
    weight w (rowR C {i} K f) = w i * cutMass w C (K-f {i}) + cutMass w C (K-f ∅) := by
  have hd : Disjoint C (insert i ∅) := by simp [hi]
  simpa [massR,wt] using faceR (K := K) (w := w) hd (notMem_empty _) f

lemma impossible_ratio {x y A B : ℝ} (ha : 1 ≤ A) (hab : A ≤ B) (hB : 2 ≤ B)
    (hp : 0 < x+B*y) (h1 : x ≤ (1+A)*y) (h2 : B^2*y ≤ x) : False := by
  have h3 : 0 < y := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ B by linarith) hn
    have hh' := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+A by linarith) hn
    linarith
  exact (not_lt_of_ge (h2.trans h1)) (mul_lt_mul_of_pos_right (by nlinarith) h3)

theorem two_tail (hc : b ∉ C) (hi : i ∉ C) (hne : i ≠ b)
    (hw : ∀ x ∈ C, 1 ≤ w x) (ha : 1 ≤ w i) (hab : w i ≤ w b) (hb : 2 ≤ w b)
    (hg : Good {b} K C.card f (fun Z => f (insert i Z)))
    (hs : Shift {b} f (fun Z => f (insert i Z)))
    (hf : ∃ Z ⊆ ({b} : Finset α), flat f (fun Z => f (insert i Z)) k Z)
    (hp : 0 < weight w (rowL C {i,b} f)) (hq : 0 < weight w (rowR C {i,b} K f))
    (h1 : w b ^ 2 * weight w (minus b (rowL C {i,b} f)) ≤ weight w (plus b (rowL C {i,b} f)))
    (h2 : w b ^ 2 * weight w (minus b (rowR C {i,b} K f)) ≤ weight w (plus b (rowR C {i,b} K f))) :
    False := by
  have hbi : b ∉ ({i} : Finset α) := by simp [Ne.symm hne]
  have hm := hs ∅ (empty_subset _) b (mem_singleton_self _)
  have hl := hg.low ∅ (empty_subset _) b (mem_singleton_self _)
  have hu := hg.high ∅ (empty_subset _) b (mem_singleton_self _)
  obtain ⟨Z,hz,hz1,hz2⟩ := hf
  rw [split_weight w b] at hp hq
  have hpair : ({i,b} : Finset α) = {b,i} := by ext; simp [or_comm]
  rw [hpair] at hp hq h1 h2
  rw [minus_left hc hbi,plus_left hc hbi,singleton_left hi,singleton_left hi] at hp h1
  rw [minus_right hc hbi,plus_right hc hbi,singleton_right hi,singleton_right hi] at hq h2
  simp only [← hpair] at hp hq h1 h2
  have hw0 := cut_nn (w := w) hw (f ∅)
  have hw1 := cut_nn (w := w) hw (K-f {i,b})
  have hi0 : 0 ≤ w i := by linarith
  rcases Finset.subset_singleton_iff.mp hz with rfl | rfl
  all_goals simp only [show ∀ x : α, insert x (∅ : Finset α) = {x} from fun _ => rfl] at hm hl hu hp hq h1 h2 hz1 hz2
  · have he : f {b} = k := by omega
    apply impossible_ratio ha hab hb hq _ h2
    rw [he,show f {i} = k from hz2,hz1]
    nlinarith only [mul_nonneg hi0 hw1,mul_nonneg (sq_nonneg (w i)) hw1]
  · have he : f {i} = k := by omega
    apply impossible_ratio ha hab hb hp _ h1
    rw [he,show f {i,b} = k from hz2,hz1]
    nlinarith only [mul_nonneg hi0 hw0,mul_nonneg (sq_nonneg (w i)) hw0]
end PT.Height
