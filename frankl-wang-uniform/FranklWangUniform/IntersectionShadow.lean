module

public import FranklWangUniform.Averages

@[expose] public section

namespace FranklWangUniform.Shadow
open Finset
variable {n : ℕ} {D : Finset (Fin n)} {F : Family n} {r s t : ℕ}

def rank (D : Finset (Fin n)) (F : Family n) (r : ℕ) := F ∩ D.powersetCard r
def Down (F : Family n) := ∀ A ∈ F, ∀ B ⊆ A, B ∈ F
def Right (D : Finset (Fin n)) (F : Family n) (r : ℕ) :=
  ∀ A ∈ rank D F r, ∀ x ∈ A, ∀ y ∈ D, x < y → y ∉ A → insert y (A.erase x) ∈ F

theorem ordinary (hf : Down F) (hs : s ≤ r) (hr : r ≤ D.card) :
    (rank D F r).card * D.card.choose s ≤ (rank D F s).card * D.card.choose r := by
  induction r, hs using Nat.le_induction with
  | base => exact le_rfl
  | succ r hs ih =>
    have h : (rank D F (r+1)).card * (r+1) ≤ (rank D F r).card * (D.card-r) := by
      unfold rank
      rw [← deletion_count]
      have e (Y) (hy : Y ∈ F ∩ D.powersetCard (r+1)) :
          (Y.filter fun v => Y.erase v ∈ F).card = r+1 := by
        rw [filter_true_of_mem (fun v _ => hf _ (mem_inter.mp hy).1 _ (erase_subset _ _))]
        exact (mem_powersetCard.mp (mem_inter.mp hy).2).2
      refine le_trans ?_ (sum_le_sum_of_subset (f := fun Y => (Y.filter fun v => Y.erase v ∈ F).card)
        (inter_subset_right (s₁ := F) (s₂ := D.powersetCard (r+1))))
      rw [sum_congr rfl e,sum_const,smul_eq_mul]
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
    rw [mul_right_comm,mul_assoc _ (D.card.choose (r+1)),Nat.choose_succ_right_eq,
      ← mul_assoc]
    exact (Nat.mul_le_mul_right _ h).trans (by
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ (ih (by omega)))

def link (F : Family n) (v : Fin n) := univ.filter fun A : Finset (Fin n) => insert v A ∈ F

@[simp] theorem mem_link {v : Fin n} {A : Finset (Fin n)} :
    A ∈ link F v ↔ insert v A ∈ F := by simp [link]

theorem rank_split {v : Fin n} (hv : v ∈ D) (hr : 0 < r) :
    (rank D F r).card = (rank (D.erase v) F r).card +
      (rank (D.erase v) (link F v) (r-1)).card := by
  have a : (rank D F r).filter (v ∉ ·) = rank (D.erase v) F r := by
    ext A
    simp only [rank,mem_filter,mem_inter,mem_powersetCard,subset_erase]
    tauto
  have b : ((rank D F r).filter (v ∈ ·)).card =
      (rank (D.erase v) (link F v) (r-1)).card := by
    refine card_bij' (fun A _ => A.erase v) (fun A _ => insert v A) ?_ ?_ ?_ ?_
    · intro A ha
      obtain ⟨ha,hvA⟩ := mem_filter.mp ha
      obtain ⟨hf,hm⟩ := mem_inter.mp ha
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hm
      exact mem_inter.mpr ⟨mem_link.mpr (by rwa [insert_erase hvA]),mem_powersetCard.mpr
        ⟨erase_subset_erase _ hs,by rw [card_erase_of_mem hvA,hc]⟩⟩
    · intro A ha
      obtain ⟨hf,hm⟩ := mem_inter.mp ha
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hm
      have hn : v ∉ A := fun h => notMem_erase _ _ (hs h)
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_link.mp hf,mem_powersetCard.mpr
        ⟨insert_subset hv (hs.trans (erase_subset _ _)),by rw [card_insert_of_notMem hn,hc]; omega⟩⟩,
        mem_insert_self _ _⟩
    · intro A ha
      exact insert_erase (mem_filter.mp ha).2
    · intro A ha
      exact erase_insert (fun h => notMem_erase _ _ ((mem_powersetCard.mp (mem_inter.mp ha).2).1 h))
  rw [← a,← b,add_comm,card_filter_add_card_filter_not]

theorem link_intersection (h : Right D F r) (hi : PairwiseIntersecting t (rank D F r))
    (hm : 2*r < D.card+t) (hr : 0 < r) (hn : D.Nonempty) :
    PairwiseIntersecting t (rank (D.erase (D.min' hn)) (link F (D.min' hn)) (r-1)) := by
  let v := D.min' hn
  have hv : v ∈ D := min'_mem _ _
  have lift (A) (ha : A ∈ rank (D.erase v) (link F v) (r-1)) :
      insert v A ∈ rank D F r ∧ v ∉ A ∧ A.card = r-1 ∧ A ⊆ D := by
    obtain ⟨hf,hm⟩ := mem_inter.mp ha
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hm
    obtain ⟨hs,hn⟩ := subset_erase.mp hs
    exact ⟨mem_inter.mpr ⟨mem_link.mp hf,mem_powersetCard.mpr ⟨insert_subset hv hs,by
      rw [card_insert_of_notMem hn,hc]; omega⟩⟩,hn,hc,hs⟩
  intro A ha B hb
  obtain ⟨hA,hvA,ca,sa⟩ := lift A ha
  obtain ⟨hB,hvB,cb,sb⟩ := lift B hb
  have le := hi _ hA _ hB
  have eq : insert v A ∩ insert v B = insert v (A ∩ B) := by ext; simp; tauto
  rw [eq,card_insert_of_notMem (fun h => hvA (mem_inter.mp h).1)] at le
  have ex : ∃ y ∈ D, y ∉ insert v (A ∪ B) := by
    by_contra! he
    have hc := card_le_card (show D ⊆ insert v (A ∪ B) from fun _ h => he _ h)
    rw [card_insert_of_notMem (by simp [hvA,hvB]),card_union,ca,cb] at hc
    have := card_le_card (inter_subset_left (s₁ := A) (s₂ := B))
    omega
  obtain ⟨y,hy,hn'⟩ := ex
  simp only [mem_insert,mem_union,not_or] at hn'
  have lt : v < y := lt_of_le_of_ne (min'_le D _ hy) (Ne.symm hn'.1)
  have hf := h _ hA v (mem_insert_self _ _) y hy lt (by simp [hn'.1,hn'.2.1])
  rw [erase_insert hvA] at hf
  have hc : insert y A ∈ rank D F r := mem_inter.mpr
    ⟨hf,mem_powersetCard.mpr ⟨insert_subset hy sa,by rw [card_insert_of_notMem hn'.2.1,ca]; omega⟩⟩
  have e : insert y A ∩ insert v B = A ∩ B := by
    ext z
    simp only [mem_insert,mem_inter]
    grind
  rw [← e]
  exact hi _ hc _ hB

theorem link_right {v : Fin n} (hv : v ∈ D) (hr : 0 < r) (h : Right D F r) :
    Right (D.erase v) (link F v) (r-1) := by
  intro A ha x hx y hy lt hn
  obtain ⟨hf,hm⟩ := mem_inter.mp ha
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hm
  obtain ⟨hs,hnv⟩ := subset_erase.mp hs
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  have he : x ≠ v := by intro he; exact hnv (he ▸ hx)
  have ha' : insert v A ∈ rank D F r := mem_inter.mpr
    ⟨mem_link.mp hf,mem_powersetCard.mpr ⟨insert_subset hv hs, by
      rw [card_insert_of_notMem hnv,hc]; omega⟩⟩
  have H := h _ ha' x (mem_insert_of_mem hx) y hy lt (by simp [hne,hn])
  rw [erase_insert_of_ne he.symm,insert_comm] at H
  exact mem_link.mpr H

private theorem scale (m a : ℕ) (ha : 0 < a) (hm : a < m) :
    m.choose a * (a*(m-a)) = (m-2).choose (a-1) * (m*(m-1)) := by
  have e := Nat.add_one_mul_choose_eq (m-1) (a-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m),Nat.sub_add_cancel ha] at e
  have g := Nat.add_one_mul_choose_eq (m-2) (m-a-1)
  rw [show m-2+1 = m-1 by omega,Nat.sub_add_cancel (by omega : 1 ≤ m-a),
    Nat.choose_symm_of_eq_add (show m-2 = m-a-1+(a-1) by omega),
    Nat.choose_symm_of_eq_add (show m-1 = m-a+(a-1) by omega)] at g
  rw [← mul_assoc,← e,mul_assoc,← g]
  ring

private theorem link_compare {m a b : ℕ} (hr : 0 < r) (hrm : r < m) (hs : s ≤ r)
    (hs' : m-r ≤ s)
    (h : a * (m-2).choose (s-1) ≤ b * (m-2).choose (r-1)) :
    a * m.choose s ≤ b * m.choose r := by
  have he : r*(m-r) ≤ s*(m-s) := by
    have h1 : 0 ≤ (r-s)*(s-(m-r)) := Nat.zero_le _
    zify [hs,hs',hrm.le,hs.trans hrm.le] at h1 ⊢
    nlinarith
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hr (Nat.sub_pos_of_lt hrm))
  refine (Nat.mul_le_mul_left _ he).trans ?_
  rw [mul_assoc,scale _ _ (by omega) (by omega),mul_assoc b,scale _ _ hr hrm,
    ← mul_assoc a,← mul_assoc b]
  exact Nat.mul_le_mul_right _ h

private theorem full_intersection (hf : Down F)
    (hi : PairwiseIntersecting r (rank D F r)) :
    (rank D F r).card * r.choose s ≤ (rank D F s).card := by
  by_cases h : (rank D F r).Nonempty
  · obtain ⟨A,ha⟩ := h
    have sub : rank D F r ⊆ {A} := by
      intro B hb
      have e := hi A ha B hb
      have ca := (mem_powersetCard.mp (mem_inter.mp ha).2).2
      have cb := (mem_powersetCard.mp (mem_inter.mp hb).2).2
      have a := eq_of_subset_of_card_le inter_subset_left (ca.trans_le e)
      have b := eq_of_subset_of_card_le inter_subset_right (cb.trans_le e)
      exact mem_singleton.mpr (b.symm.trans a)
    obtain ⟨hA,hm⟩ := mem_inter.mp ha
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp hm
    refine (Nat.mul_le_mul_right _ (card_le_card sub)).trans ?_
    rw [card_singleton,one_mul,← ca,← card_powersetCard]
    apply card_le_card
    intro B hb
    obtain ⟨sb,cb⟩ := mem_powersetCard.mp hb
    exact mem_inter.mpr ⟨hf A hA B sb,mem_powersetCard.mpr ⟨sb.trans sa,cb⟩⟩
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- Katona's intersection shadow inequality for right-shifted families, on an arbitrary ordered
ground subset. Rank s is allowed to contain additional sets. -/
theorem katona {D : Finset (Fin n)} {F : Family n} {r s t : ℕ} (hf : Down F) (h : Right D F r) (hi : PairwiseIntersecting t (rank D F r))
    (ht : 1 ≤ t) (htr : t ≤ r) (hm : 2*r-t ≤ D.card) (hs : r-t ≤ s) (hsr : s ≤ r) :
    (rank D F r).card * (2*r-t).choose s ≤ (rank D F s).card * (2*r-t).choose r := by
  by_cases he : t = r
  · subst t
    rw [show 2*r-r = r by omega,Nat.choose_self,mul_one]
    exact full_intersection hf hi
  by_cases heq : D.card = 2*r-t
  · rw [← heq]
    exact ordinary hf hsr (by omega)
  have hn := card_pos.mp (show 0 < D.card by omega)
  let v := D.min' hn
  have hv : v ∈ D := min'_mem _ _
  have hcard : (D.erase v).card = D.card-1 := card_erase_of_mem hv
  have sub : rank (D.erase v) F r ⊆ rank D F r := by
    intro A ha
    obtain ⟨ha,hm⟩ := mem_inter.mp ha
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp hm
    exact mem_inter.mpr ⟨ha,mem_powersetCard.mpr ⟨sa.trans (erase_subset _ _),ca⟩⟩
  have h₀ := katona (D := D.erase v) (s := s) (r := r) (t := t) hf
    (fun A ha x hx y hy => h A (sub ha) x hx y (mem_of_mem_erase hy))
    (fun A ha B hb => hi A (sub ha) B (sub hb)) ht htr (by omega) hs hsr
  have dl : Down (link F v) := fun A hA B hB =>
    mem_link.mpr (hf _ (mem_link.mp hA) _ (insert_subset_insert _ hB))
  have h₁ := katona (D := D.erase v) (s := s-1) (r := r-1) (t := t) dl
    (link_right hv (by omega) h) (link_intersection h hi (by omega) (by omega) hn)
    ht (by omega) (by omega) (by omega) (by omega)
  rw [show 2*(r-1)-t = (2*r-t)-2 by omega] at h₁
  rw [rank_split hv (by omega : 0 < r),rank_split hv (by omega : 0 < s),add_mul,add_mul]
  exact Nat.add_le_add h₀ (link_compare (by omega) (by omega) hsr (by omega) h₁)
termination_by D.card
decreasing_by all_goals exact card_erase_lt_of_mem hv

end FranklWangUniform.Shadow
