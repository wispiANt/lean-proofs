module

public import Myers.PaymentRank
public import Myers.WordGreedy

@[expose] public section

/-! Lifting witnesses to the original word. In particular, an early
point of the retained word is genuinely early in the original list. -/
namespace Myers.Payment
open Word (Selected triples)
variable {α : Type*} [LinearOrder α] {k : α → Bool} {M : ℕ}

theorem selected_suffix {l a : List α} (hs : Selected M k l) (ha : a.IsSuffix l) :
    Selected M k a := by
  obtain ⟨c,rfl⟩ := ha
  exact fun b x d he => hs (c++b) x d (by simp [he])

theorem selected_short {l : List α} (hs : Selected M k l) (hl : (l.filter k).length ≤ 1) :
    l.filter k = l := by
  induction l with
  | nil => rfl
  | cons x a ih =>
    have ht := selected_suffix hs (List.suffix_cons x a)
    have ha : (a.filter k).length ≤ 1 := by
      exact ((List.sublist_cons_self x a).filter k).length_le.trans hl
    have he : triples x (a.filter k) = 0 := by
      cases h : a.filter k with
      | nil => rfl
      | cons y l =>
        rw [h, List.length_cons] at ha
        have hh := List.length_eq_zero_iff.mp (show l.length = 0 by omega)
        simp [hh, triples, Word.contribution]
    have hk := (hs [] x a rfl).mpr (he.le.trans (Nat.zero_le _))
    rw [List.filter_cons_of_pos hk, ih ht ha]

omit [LinearOrder α] in
private theorem lift_cons (l c : List α) (x : α) (d : List α)
    (he : l.filter k = c ++ x :: d) :
    ∃ b a, l = b ++ x :: a ∧ a.filter k = d := by
  induction l generalizing c with
  | nil => simp at he
  | cons y l ih =>
    have aux (c : List α) (h : l.filter k = c ++ x :: d) :
        ∃ b a, y::l = b ++ x :: a ∧ a.filter k = d := by
      obtain ⟨b,a,hb,ha⟩ := ih c h
      exact ⟨y::b,a,by simp [hb],ha⟩
    cases hy : k y with
    | false => exact aux c (by simpa [hy] using he)
    | true =>
      rw [List.filter_cons_of_pos hy] at he
      cases c with
      | nil =>
        obtain ⟨rfl,hl⟩ := List.cons.inj he
        exact ⟨[],l,rfl,hl⟩
      | cons z c => exact aux c (List.cons.inj he).2

omit [LinearOrder α] in
private theorem split_short (l : List α) (j : ℕ) (z : α) (hz : z ∈ l.reverse.take j) :
    ∃ c a, l = c ++ z :: a ∧ a.length < j := by
  obtain ⟨a,b,ha⟩ := List.append_of_mem hz
  have hl : (l.reverse.take j).length ≤ j := List.length_take_le _ _
  rw [ha, List.length_append, List.length_cons] at hl
  have he := List.take_append_drop j l.reverse
  rw [ha] at he
  have hf := congrArg List.reverse he
  exact ⟨(l.reverse.drop j).reverse ++ b.reverse, a.reverse,
    by simpa using hf.symm, by simp; omega⟩

theorem selected_witness (r : α → α → Bool) (x : α) {j : ℕ} (hj : j ≤ 2)
    {l : List α} (hs : Selected M k l) (hw : witness r x j (l.filter k) = true) :
    ∃ c y b z a, l = c ++ y :: (b ++ z :: a) ∧ a.length < j ∧ r x y ∧ r y z := by
  obtain ⟨c,y,d,he,hy,z,hz,hr⟩ := (witness_spec _ _ _ _).mp hw
  obtain ⟨c',d',he',hd⟩ := lift_cons _ _ _ _ he
  obtain ⟨b,a,hb,ha⟩ := split_short d j z hz
  obtain ⟨b',a',hb',ha'⟩ := lift_cons _ _ _ _ (hd.trans hb)
  have ht : a'.IsSuffix l := ⟨c' ++ [y] ++ b' ++ [z], by simp [he',hb']⟩
  have hshort := selected_short (selected_suffix hs ht) (by rw [ha']; omega)
  exact ⟨c',y,b',z,a',by rw [he',hb'], by rwa [← hshort,ha'],hy,hr⟩

end Myers.Payment
