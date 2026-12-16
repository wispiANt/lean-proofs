module

public import Dow.Basic

@[expose] public section

/-! Finding a gap using just the backward window estimate. -/

open Finset
namespace Dow.Cut
variable {p : ℕ} [NeZero p] {X Y : Finset (ZMod p)} {L q : ℕ}

/-- The average population of a window of L sites is L |Y| / p. -/
private theorem populous (hd : 2*q*p < L * #Y) :
    ∃ s : ZMod p, 2*q < #((range L).filter fun i : ℕ => s + (i : ZMod p) ∈ Y) := by
  have hs (i : ℕ) :
      #(univ.filter fun s : ZMod p => s + (i : ZMod p) ∈ Y) = #Y := by
    apply card_bij' (fun s _ => s + (i : ZMod p)) (fun y _ => y - (i : ZMod p)) <;> simp
  by_contra! h
  have ht := sum_le_sum (s := univ) (fun s _ => h s)
  have he : (∑ s : ZMod p, #((range L).filter fun i : ℕ => s + (i : ZMod p) ∈ Y)) =
      ∑ i ∈ range L, #(univ.filter fun s : ZMod p => s + (i : ZMod p) ∈ Y) := by
    have aux {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] :
        #(s.filter P) = ∑ i ∈ s, if P i then 1 else 0 := by simp
    simp only [aux]
    rw [sum_comm]
  rw [he] at ht
  simp only [hs,sum_const,smul_eq_mul,card_range,card_univ,ZMod.card] at ht
  rw [mul_comm p] at ht
  omega

/-- If there were no gap, the last X in a window and the first X
after it would cover that window by two backward neighborhoods. -/
private theorem gap (hd : 2*q*p < L * #Y)
    (hr : ∀ (s : ZMod p) (j : ℕ), s + (j : ZMod p) ∈ X →
      #((Icc (j-L) j).filter fun i : ℕ => s + (i : ZMod p) ∈ Y) ≤ q) :
    ∃ a : ZMod p, ∀ i : ℕ, i < L → a + (i : ZMod p) ∉ X := by
  obtain ⟨s,hs⟩ := populous hd
  by_contra! hn
  obtain ⟨i,hi,hmax⟩ := ((range L).filter fun j : ℕ => s + (j : ZMod p) ∈ X).exists_max_image id
    (by obtain ⟨i,hi,hi'⟩ := hn s; exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hi'⟩⟩)
  obtain ⟨hi,hix⟩ := mem_filter.mp hi
  rw [mem_range] at hi
  obtain ⟨k,hk,hkx⟩ := hn (s + ((i+1 : ℕ) : ZMod p))
  let j := i+1+k
  have hjx : s + (j : ZMod p) ∈ X := by
    simpa only [j,Nat.cast_add,add_assoc] using hkx
  have hj : L ≤ j := by
    by_contra! hj
    have : j ≤ i := hmax j (mem_filter.mpr ⟨mem_range.mpr hj,hjx⟩)
    dsimp [j] at this
    omega
  let W := fun t : ℕ => (Icc (t-L) t).filter fun u : ℕ => s + (u : ZMod p) ∈ Y
  have hsub : ((range L).filter fun u : ℕ => s + (u : ZMod p) ∈ Y) ⊆ W i ∪ W j := by
    intro u hu
    simp only [mem_filter,mem_range] at hu
    simp only [W,mem_union,mem_filter,mem_Icc,hu.2,and_true]
    dsimp [j] at *
    omega
  have := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (hr s i hix) (hr s j hjx)))
  omega

/-- Rotate so that the first member of X has coordinate L. -/
theorem rotate (hx : X.Nonempty) (hd : 2*q*p < L * #Y)
    (hr : ∀ (s : ZMod p) (j : ℕ), s + (j : ZMod p) ∈ X →
      #((Icc (j-L) j).filter fun i : ℕ => s + (i : ZMod p) ∈ Y) ≤ q) :
    ∃ b : ZMod p, L ∈ X.image (fun x => (x - b).val) ∧
      ∀ x ∈ X, L ≤ (x - b).val := by
  obtain ⟨a,ha⟩ := gap hd hr
  obtain ⟨x,hx,hmin⟩ := X.exists_min_image (fun z => (z-a).val) hx
  have hl : L ≤ (x-a).val := by
    by_contra! h
    exact ha _ h (by simpa using hx)
  let t := (x-a).val - L
  have hv (z : ZMod p) (hz : z ∈ X) :
      (z - (a + (t : ZMod p))).val = (z-a).val - t := by
    have ht : t ≤ (z-a).val := (Nat.sub_le _ _).trans (hmin z hz)
    have he : z - (a + (t : ZMod p)) = (((z-a).val - t : ℕ) : ZMod p) := by
      rw [Nat.cast_sub ht, ZMod.natCast_zmod_val, sub_add_eq_sub_sub]
    rw [he, ZMod.val_natCast_of_lt ((Nat.sub_le _ _).trans_lt (ZMod.val_lt _))]
  refine ⟨a+t,mem_image.mpr ⟨x,hx,?_⟩,?_⟩
  · rw [hv _ hx]; dsimp [t]; omega
  · intro z hz
    rw [hv _ hz]
    have := hmin z hz
    dsimp [t]
    omega

end Dow.Cut
