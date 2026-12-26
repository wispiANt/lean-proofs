module

public import CancellativeFive.Cloning

@[expose] public section

namespace CancellativeFive
open Finset Weighted

variable {n : ℕ} {H : Finset (Finset (Fin n))}

/-- Consolidate one nonadjacent pair without decreasing the objective. -/
private theorem consolidate {a : Fin n → ℕ} (ha : Adm n H a)
    {i j : Fin n} (hi : i ∈ nsupp a) (hj : j ∈ nsupp a) (hij : i ≠ j)
    (h : Together H i j)
    (hd : dpoly H (fun k => a k) j ≤ dpoly H (fun k => a k) i) :
    ∃ b, Adm n H b ∧ ival H a ≤ ival H b ∧ nsupp b = (nsupp a).erase j := by
  let b := fun k => if k = i then a i + a j else if k = j then 0 else a k
  let y := fun k => (a k : ℝ)
  have castb : (fun k => (b k : ℝ)) = shift y i j (a j) := by
    funext k
    unfold shift
    simp only [b, y]
    split_ifs <;> push_cast <;> ring
  refine ⟨b, adm_of_cast ha.1 ha.2 ?_, ?_, ?_⟩
  · simpa only [← castb, y] using sum_shift y hij (a j)
  · have hn : ∀ E ∈ H, ¬ (i ∈ E ∧ j ∈ E) := fun E he hh => hij (h E he hh.1 hh.2)
    have v := poly_shift (x := y) hij hn (a j)
    rw [← castb, poly_cast, poly_cast] at v
    have : (ival H a : ℝ) ≤ ival H b := by
      rw [v]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hd))
    exact_mod_cast this
  · have ai := (mem_filter.mp hi).2
    have aj := (mem_filter.mp hj).2
    ext k
    simp only [nsupp, mem_filter, mem_univ, true_and, mem_erase, b]
    split_ifs <;> simp_all

theorem representatives (hs : StrictAt n) (hc : Valid H) (he : H.card = P n) :
    ∃ S : Finset (Fin n), S.card ≤ 5 ∧ ∀ v, ∃ i ∈ S, Together H v i := by
  classical
  let good := fun a => Adm n H a ∧ P n ≤ ival H a ∧ ∀ v, ∃ i ∈ nsupp a, Together H v i
  have start : good (fun _ => 1) :=
    ⟨⟨hc, by simp⟩, by simp [ival, he], fun v => ⟨v, by simp [nsupp], fun _ _ _ _ => rfl⟩⟩
  let p := fun m => ∃ a, good a ∧ (nsupp a).card = m
  have ex : ∃ m, p m := ⟨_,_,start,rfl⟩
  obtain ⟨a,⟨ha,hv,rep⟩,hm⟩ := Nat.find_spec ex
  refine ⟨nsupp a,support_le_five hs ha hv ?_,rep⟩
  have bad (i j) (hi : i ∈ nsupp a) (hj : j ∈ nsupp a) (hij : i ≠ j)
      (h : Together H i j)
      (hd : dpoly H (fun k => a k) j ≤ dpoly H (fun k => a k) i) : False := by
    obtain ⟨b,hb,hv',hb'⟩ := consolidate ha hi hj hij h hd
    have gb : good b := by
      refine ⟨hb,hv.trans hv',fun v => ?_⟩
      rw [hb']
      obtain ⟨k,hk,hvk⟩ := rep v
      by_cases e : k = j
      · subst k
        exact ⟨i,mem_erase.mpr ⟨hij,hi⟩,Together.trans hs hc he hvk h.symm⟩
      exact ⟨k,mem_erase.mpr ⟨e,hk⟩,hvk⟩
    have lt := Nat.find_min' ex (show p (nsupp b).card from ⟨b,gb,rfl⟩)
    rw [hb', ← hm] at lt
    exact (card_erase_lt_of_mem hj).not_ge lt
  intro i hi j hj hij
  by_contra h
  have h' : Together H i j := fun E he' h1 h2 => False.elim (h ⟨E,he',h1,h2⟩)
  rcases le_total (dpoly H (fun k => a k) j) (dpoly H (fun k => a k) i) with l|l
  · exact bad i j hi hj hij h' l
  · exact bad j i hj hi hij.symm h'.symm l

end CancellativeFive
