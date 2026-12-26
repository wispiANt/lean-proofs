module

public import FranklWangUniform.Draw

@[expose] public section

namespace FranklWangUniform.Local.DrawSpace
open Finset Deletion
open scoped Classical
noncomputable section
variable {n : ℕ} {p : EndpointParameters} {Q S : Finset (Fin n)} {v : Fin n}
  {F : Family n} (s : DrawSpace p Q)
include s

def delta (s : DrawSpace p Q) (v : Fin n) (F : Family n) (G : Draw n → Family n)
    (j : ℕ) (S : Finset (Fin n)) :=
  wt p Q.card j S.card * s.mean (fun d => bit (S ∈ G d)) -
    (wt p (Q.card+1) j S.card * bit (S ∈ F) +
     wt p (Q.card+1) j (S.card+1) * bit (insert v S ∈ F))

omit s in
theorem mass_sum (p : EndpointParameters) (hf : F ⊆ Q.powerset) (j : ℕ) :
    mass p Q.card j F = ∑ S ∈ Q.powerset, wt p Q.card j S.card * bit (S ∈ F) := by
  simp [bit,inter_eq_right.mpr hf,mass]

theorem delta_sum (hv : v ∉ Q) (hf : F ⊆ (insert v Q).powerset)
    {G : Draw n → Family n} (hg : ∀ d, G d ⊆ Q.powerset) (j : ℕ) :
    s.mean (fun d => mass p Q.card j (G d)) - mass p (Q.card+1) j F =
      ∑ S ∈ Q.powerset, s.delta v F G j S := by
  have h := mass_sum p hf j
  rw [card_insert_of_notMem hv,split_sum _ hv] at h
  simp_rw [mass_sum p (hg _) j,h]
  rw [s.mean_sum _ (fun S d => wt p Q.card j S.card * bit (S ∈ G d)),← sum_sub_distrib]
  apply sum_congr rfl
  intro S hS
  rw [s.mean_mul,card_insert_of_notMem (show v ∉ S from fun e => hv (mem_powerset.mp hS e))]
  rfl

theorem delta_update (hs : S ⊆ Q) (hm : IncreasingOn (insert v Q) F) (j : ℕ) :
    s.delta v F (update p Q F v) j S =
      if Pivotal F v S then changeAt p Q.card S.card j else 0 := by
  rw [delta]
  by_cases h : S ∈ F
  · have hi := hm _ h _ (insert_subset_insert v hs) (subset_insert v S)
    have hn : ¬Pivotal F v S := fun e => e.1 h
    simp only [update_mem hs,h,true_or,bit_true hi,bit_true trivial,s.mean_const,
      ite_eq_right hn,mul_one,wt_split s.upper,sub_self]
  by_cases hi : insert v S ∈ F
  · have hp : Pivotal F v S := ⟨h,hi⟩
    simp only [update_mem hs,h,hp,false_or,true_and,bit_false (not_false),
      bit_true hi,mul_zero,zero_add,mul_one,s.mean_single hs,ite_true,
      wt_present s.upper,changeAt,mul_sub]
  have hn : ¬Pivotal F v S := fun e => hi e.2
  simp [update_mem hs,h,hi,hn,s.mean_const,bit]

theorem single_ge {r : ℕ} : portion p Q.card p.l r ≤ promotion p Q.card r := by
  rw [promotion]
  split
  · next h =>
    have := s.lower
    rw [← h.1,middle_portion h.2 le_rfl p.l_lt_d]
    exact (middle_prob (by omega : 2 ≤ r) h.2).2.1.le
  exact le_rfl

theorem multiple_ge {r : ℕ} (hs : S ⊆ Q) (hc : S.card = r+1) :
    -(2*charge p Q.card r) ≤ wt p Q.card (p.l+1) S.card *
      (s.mean (fun d => bit (Promote p Q r S d)) - portion p Q.card p.l r) := by
  have := s.lower
  by_cases h : 2*r = Q.card ∧ r < p.l
  · rw [s.mean_middle h.1 h.2 hs,charge,ite_eq_left h,hc,
      show Q.card-(r+1) = r-1 by omega,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,
      ← h.1,middle_portion h.2 le_rfl p.l_lt_d,prob]
    exact le_of_eq (by ring)
  have e : s.mean (fun d => bit (Promote p Q r S d)) = portion p Q.card p.l r := by
    by_cases he : 2*r = Q.card
    · have hl : p.l ≤ r := by omega
      simp_rw [bit_false (middle_drop he hl S _)]
      rw [s.mean_const,portion,promotionCount,Nat.sub_eq_zero_of_le hl]
      simp
    exact s.mean_distinct (by have := card_le_card hs; omega) he _
  simp [e,charge,h]

omit s in
theorem robust_mem : S ∈ robust F ↔ S ∈ F ∧ ∀ w ∈ S, S.erase w ∈ F := mem_filter

omit s in
theorem robust_old (hs : S ⊆ Q) (h : S ∈ robust F) (p : EndpointParameters)
    (v : Fin n) (d : Draw n) : S ∈ robust (update p Q F v d) := by
  obtain ⟨h,h'⟩ := robust_mem.mp h
  exact robust_mem.mpr ⟨(update_mem hs _).mpr (.inl h),fun w hw =>
    (update_mem ((erase_subset _ _).trans hs) _).mpr (.inl (h' w hw))⟩

def bill (p : EndpointParameters) (m : ℕ) (v : Fin n) (F : Family n) (S : Finset (Fin n)) :=
  ∑ w ∈ S, if Pivotal F v (S.erase w) then charge p m (S.erase w).card else 0

theorem bill_nonneg (v : Fin n) (F : Family n) (S : Finset (Fin n)) :
    0 ≤ bill p Q.card v F S := by
  apply sum_nonneg
  intro w _
  split
  · exact charge_nonneg s.lower _ _
  exact le_rfl

theorem bonus_pivot (hv : v ∉ Q) (hs : S ⊆ Q) (h : S ∉ robust F)
    (hi : insert v S ∈ robust F) :
    -bill p Q.card v F S ≤ s.delta v (robust F) (fun d => robust (update p Q F v d))
      (p.l+1) S := by
  have hn : v ∉ S := fun e => hv (hs e)
  have hF := (robust_mem.mp hi).2 v (mem_insert_self _ _)
  rw [erase_insert hn] at hF
  let B := S.filter fun w => Pivotal F v (S.erase w)
  have bad (w) (hw : w ∈ S) (he : S.erase w ∉ F) : w ∈ B := by
    have hh := (robust_mem.mp hi).2 w (mem_insert_of_mem hw)
    rw [erase_insert_of_ne (show v ≠ w by rintro rfl; contradiction)] at hh
    exact mem_filter.mpr ⟨hw,he,hh⟩
  have hb : B.Nonempty := by
    by_contra h'
    exact h (robust_mem.mpr ⟨hF,fun w hw => by_contra fun he => h' ⟨w,bad w hw he⟩⟩)
  obtain ⟨w,hw⟩ := hb
  have hwS := (mem_filter.mp hw).1
  let r := S.card-1
  have hc : S.card = r+1 := by have := card_pos.mpr (show S.Nonempty from ⟨w,hwS⟩); omega
  have her (x) (hx : x ∈ S) : (S.erase x).card = r := card_erase_of_mem hx
  have suffices' (U : Finset (Fin n)) (hu : ∀ x ∈ B, S.erase x ⊆ U) :
      s.mean (fun d => bit (Promote p Q r U d)) ≤
        s.mean (fun d => bit (S ∈ robust (update p Q F v d))) := by
    apply s.mean_mono
    intro d _
    by_cases e : Promote p Q r U d
    · rw [bit_true e,bit_true]
      refine robust_mem.mpr ⟨(update_mem hs _).mpr (.inl hF),?_⟩
      intro x hx
      rw [update_mem ((erase_subset _ _).trans hs)]
      by_cases he : S.erase x ∈ F
      · exact .inl he
      have hxB := bad x hx he
      refine .inr ⟨(mem_filter.mp hxB).2,?_⟩
      rw [her x hx]
      rcases e with e|⟨a,b,y,hy,hy'⟩
      · exact .inl e
      exact .inr ⟨a,b,y,hy,fun hy'' => hy' (hu x hxB hy'')⟩
    rw [bit_false e,bit]
    split <;> norm_num
  rw [delta,bit_false h,bit_true hi,mul_zero,zero_add,mul_one,wt_present s.upper,
    ← mul_sub,show portion p Q.card (p.l+1) S.card = portion p Q.card p.l r by
      simp [hc,portion,promotionCount]]
  have hw' := wt_nonneg p Q.card (p.l+1) S.card
  by_cases h1 : B.card = 1
  · have he := card_eq_one.mp h1
    have eu : ∀ x ∈ B, S.erase x ⊆ S.erase w := by
      obtain ⟨a,ha⟩ := he
      simp only [ha,mem_singleton] at hw ⊢
      subst w
      exact fun x e => e ▸ Subset.rfl
    have m := suffices' _ eu
    rw [← her w hwS,s.mean_single ((erase_subset _ _).trans hs),her w hwS] at m
    exact (neg_nonpos.mpr (s.bill_nonneg _ _ _)).trans
      (mul_nonneg hw' (sub_nonneg.mpr (s.single_ge.trans m)))
  have eb : bill p Q.card v F S = (B.card : ℚ)*charge p Q.card r := by
    rw [bill,← sum_filter]
    change (∑ x ∈ B, charge p Q.card (S.erase x).card) = _
    rw [sum_congr rfl (g := fun _ => charge p Q.card r)
      (fun x hx => by rw [her x (mem_filter.mp hx).1]),sum_const,nsmul_eq_mul]
  rw [eb]
  have h2 : (2 : ℚ) ≤ B.card := by exact_mod_cast (by have := card_pos.mpr ⟨w,hw⟩; omega : 2 ≤ B.card)
  exact (neg_le_neg (mul_le_mul_of_nonneg_right h2 (charge_nonneg s.lower p r))).trans
    ((s.multiple_ge hs hc).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub (suffices' S (fun _ _ => erase_subset _ _)) le_rfl) hw'))

theorem bonus_delta (hv : v ∉ Q) (hs : S ⊆ Q) (F : Family n) :
    -bill p Q.card v F S ≤ s.delta v (robust F) (fun d => robust (update p Q F v d))
      (p.l+1) S := by
  by_cases h : S ∈ robust F
  · apply (neg_nonpos.mpr (s.bill_nonneg _ _ _)).trans
    rw [delta,bit_true h]
    simp_rw [bit_true (robust_old hs h p v _),s.mean_const,mul_one]
    rw [sub_nonneg,← wt_split s.upper (p.l+1) S.card]
    exact add_le_add le_rfl (mul_le_of_le_one_right (wt_nonneg _ _ _ _) (by
      rw [bit]; split <;> norm_num))
  by_cases hi : insert v S ∈ robust F
  · exact s.bonus_pivot hv hs h hi
  rw [delta,bit_false h,bit_false hi,mul_zero,mul_zero,add_zero,sub_zero]
  apply (neg_nonpos.mpr (s.bill_nonneg _ _ _)).trans
  apply mul_nonneg (wt_nonneg _ _ _ _)
  apply (s.mean_const 0).symm.le.trans
  apply s.mean_mono
  intro d _
  rw [bit]
  split <;> norm_num

end
end FranklWangUniform.Local.DrawSpace
