module

public import PachTardos.Initial

@[expose] public section

namespace PT.Height
open Finset PT.Rank
variable {α : Type*} [LinearOrder α] {C T I J : Finset α}
  {A D : Finset (Finset α)} {w : α → ℝ} {r : ℕ} {i : α}

/-- Omission shifts move right. -/
def shifted (I : Finset α) (A : Finset (Finset α)) :=
  ∀ E ∈ A, ∀ x ∈ E, ∀ y ∈ I, x < y → y ∉ E → insert y (E.erase x) ∈ A

def before (C T : Finset α) := ∀ x ∈ C, ∀ y ∈ T, x < y

lemma shifted_moves (hs : shifted (C ∪ T) A) (ho : before C T) : moves C T A := by
  intro E he x hx y hy
  obtain ⟨hc,hx⟩ := mem_inter.mp hx
  obtain ⟨ht,hy⟩ := mem_sdiff.mp hy
  exact hs E he x hx y (mem_union_right _ ht) (ho x hc y ht) hy

lemma shifted_tail (h : Disjoint C (insert i J)) (hi : ∀ y ∈ J, i < y)
    (hs : shifted (C ∪ insert i J) D) :
    tailShift J i (D.image (right C (insert i J))) := by
  intro a ha he x hx hn
  obtain ⟨E,hE,rfl⟩ := mem_image.mp ha
  have hxi : x ∈ insert i J := mem_insert_of_mem hx
  have hiE := (mem_inter.mp he).2
  have hxE : x ∉ E := fun hh => hn (mem_inter.mpr ⟨hxi,hh⟩)
  have hnew := hs E hE i hiE x (mem_union_right _ hxi) (hi x hx) hxE
  have hc : i ∉ C := fun hh => disjoint_left.mp h hh (mem_insert_self _ _)
  have hc' : x ∉ C := fun hh => disjoint_left.mp h hh hxi
  have h1 : C ∩ insert x (E.erase i) = C ∩ E := by
    ext z
    by_cases hz : z = x
    · simp [hz,hc']
    by_cases hz' : z = i
    · simp [hz',hc]
    simp [hz,hz']
  have h2 : insert i J ∩ insert x (E.erase i) = insert x ((insert i J ∩ E).erase i) := by
    ext z
    by_cases hz : z = x
    · simp [hz,hx]
    · simp [hz,and_left_comm]
  exact mem_image.mpr ⟨_,hnew,by simp only [right,h1,h2]⟩

lemma terminal_shift (hs : shifted I A) (ha : A ⊆ I.powerset)
    {b : α} (hb : b ∈ I) (hm : ∀ x ∈ I, x ≤ b) :
    ∀ E ∈ A, ∀ x ∈ E, b ∉ E → insert b (E.erase x) ∈ A := by
  intro E he x hx hn
  exact hs E he x hx b hb (lt_of_le_of_ne (hm x (mem_powerset.mp (ha he) hx))
    (fun e => hn (e ▸ hx))) hn

structure ActivePair (w : α → ℝ) (I : Finset α) (r : ℕ) (A D : Finset (Finset α)) : Prop where
  unit : ∀ i ∈ I, 1 ≤ w i
  integral : ∀ i ∈ I, ∃ n : ℕ, w i = n
  order : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → w i ≤ w j
  biased : ∃ i ∈ I, 1 < w i
  left : A ⊆ I.powerset
  right : D ⊆ I.powerset
  feasible : admissible r A D
  optimal : Rank.best w I r A D
  positive : 0 < weight w A
  positive' : 0 < weight w D
  shifts : shifted I A
  shifts' : shifted I D
  all : ∀ i ∈ I, active i A ∧ active i D

lemma ActivePair.symm (h : ActivePair w I r A D) : ActivePair w I r D A :=
  ⟨h.unit,h.integral,h.order,h.biased,h.right,h.left,
    fun E he F hf => by rw [union_comm];exact h.feasible F hf E he,
    RankBest_symm h.optimal,h.positive',h.positive,h.shifts',h.shifts,
    fun i hi => (h.all i hi).symm⟩

lemma ActivePair.down (h : ActivePair w I r A D) : downset A :=
  downward h.unit h.left h.right h.optimal h.feasible h.positive'

lemma ActivePair.integer_sum (h : ActivePair w I r A D) (hs : C ⊆ I) :
    ∃ n : ℕ, (∑ i ∈ C, w i) = n := by
  induction C using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i C hi ih =>
    obtain ⟨a,ha⟩ := h.integral _ (hs (mem_insert_self _ _))
    obtain ⟨n,hn⟩ := ih (fun _ hx => hs (mem_insert_of_mem hx))
    exact ⟨a+n,by rw [sum_insert hi,ha,hn,Nat.cast_add]⟩

lemma extend_min (h : ActivePair w (C ∪ insert i J) r A D)
    (ho : before C (insert i J)) (hi : ∀ y ∈ J, i < y)
    (hk : (insert i J).card ≤ r) (hr : r < (C ∪ insert i J).card)
    (hs : symmetric C (insert i J) A) :
    symmetric (insert i C) J A ∧ symmetric (insert i C) J D := by
  have hd : Disjoint C (insert i J) :=
    disjoint_left.mpr fun x hx hx' => (ho x hx x hx').false
  have hn : i ∉ J := fun hh => (hi i hh).false
  rw [card_union_of_disjoint hd] at hr
  obtain ⟨W,hW⟩ := h.integer_sum (show C ⊆ C ∪ insert i J from subset_union_left)
  have hix : i ∈ C ∪ insert i J := mem_union_right _ (mem_insert_self _ _)
  let K := (r:ℤ) - (insert i J).card
  have he : (r:ℤ) = K + (insert i J).card := by unfold K;omega
  refine extend_core hd hn (by unfold K;omega) (by unfold K;omega) he h.unit hW
    h.left h.right hs h.feasible
    (mutual_maximal h.unit h.left h.right h.optimal h.feasible h.positive h.positive' he)
    (shifted_moves h.shifts ho) (shifted_tail hd hi h.shifts')
    h.down h.symm.down h.optimal h.positive h.positive' (h.all i hix).1 (h.all i hix).2 ?_
  intro hj
  let b := J.max' hj
  have hb : b ∈ J := max'_mem _ _
  have hb' : b ∈ C ∪ insert i J := mem_union_right _ (mem_insert_of_mem hb)
  have hm (x) (hx : x ∈ C ∪ insert i J) : x ≤ b := by
    rcases mem_union.mp hx with h1 | h2
    · exact (ho x h1 b (mem_insert_of_mem hb)).le
    rcases mem_insert.mp h2 with rfl | h2
    · exact (hi _ hb).le
    · exact le_max' _ _ h2
  obtain ⟨B,hB⟩ := h.integral b hb'
  have hle (x) (hx : x ∈ C ∪ insert i J) := (h.order x hx b hb' (hm x hx)).trans hB.le
  obtain ⟨x,hx,h1⟩ := h.biased
  have hh : 1 < B := by exact_mod_cast h1.trans_le (hle x hx)
  exact ⟨b,hb,B,hh,hB,hle,(h.all b hb').1,(h.all b hb').2,
    terminal_shift h.shifts h.left hb' hm,terminal_shift h.shifts' h.right hb' hm⟩

lemma whole_symmetry (h : ActivePair w I r A D) (hr : r < I.card)
    (he : I = C ∪ T) (ho : before C T) (hk : T.card ≤ r)
    (hs : symmetric C T A) :
    symmetric I ∅ A := by
  induction T using Finset.strongInductionOn generalizing C with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with ht | ht
    · subst T
      rw [union_empty] at he
      rwa [he]
    let i := T.min' ht
    have hi : i ∈ T := min'_mem _ _
    have hmin (x) (hx : x ∈ T.erase i) : i < x :=
      lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase hx)) (Ne.symm (mem_erase.mp hx).1)
    have he' : I = C ∪ insert i (T.erase i) := by rw [insert_erase hi,he]
    have h' : ActivePair w (C ∪ insert i (T.erase i)) r A D := he' ▸ h
    have hx := extend_min h' (by rwa [insert_erase hi]) hmin (by rwa [insert_erase hi])
      (by rwa [← he']) (by rwa [insert_erase hi])
    refine ih (T.erase i) (erase_ssubset hi) (C := insert i C) ?_ ?_ ?_ hx.1
    · rw [insert_union,← union_insert,← he']
    · intro x hx y hy
      rcases mem_insert.mp hx with rfl | hx
      · exact hmin y hy
      · exact ho x hx y (mem_of_mem_erase hy)
    · exact (card_le_card (erase_subset _ _)).trans hk

lemma initial_block (I : Finset α) (r : ℕ) (hr : r ≤ I.card) :
    ∃ C T, I = C ∪ T ∧ before C T ∧ T.card = r := by
  induction r generalizing I with
  | zero => exact ⟨I,∅,by simp,fun _ _ _ h => (notMem_empty _ h).elim,rfl⟩
  | succ r ih =>
    have hn := card_pos.mp (show 0 < I.card by omega)
    let x := I.max' hn
    have hx : x ∈ I := max'_mem _ _
    obtain ⟨C,T,he,ho,ht⟩ := ih (I.erase x) (by rw [card_erase_of_mem hx];omega)
    have hxi : x ∉ T := fun hh => notMem_erase x I (he.symm ▸ mem_union_right C hh)
    refine ⟨C,insert x T,?_,?_,by rw [card_insert_of_notMem hxi,ht]⟩
    · rw [union_insert,← he,insert_erase hx]
    · intro i hi j hj
      rcases mem_insert.mp hj with rfl | hj
      · have him : i ∈ I.erase x := by rw [he]; exact mem_union_left _ hi
        exact lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase him)) (mem_erase.mp him).1
      · exact ho i hi j hj

theorem ActivePair.symmetric (h : ActivePair w I r A D) (hr : r < I.card) :
    Height.symmetric I ∅ A ∧ Height.symmetric I ∅ D := by
  obtain ⟨C,T,he,ho,hk⟩ := initial_block I r hr.le
  have hd : Disjoint C T := disjoint_left.mpr fun x hx hx' => (ho x hx x hx').false
  subst I r
  exact ⟨whole_symmetry h hr rfl ho le_rfl
      (initial_symmetric hd h.unit h.left h.right (shifted_moves h.shifts ho)
        h.feasible h.optimal h.positive'),
    whole_symmetry h.symm hr rfl ho le_rfl
      (initial_symmetric hd h.unit h.right h.left (shifted_moves h.shifts' ho)
        h.symm.feasible h.symm.optimal h.positive)⟩
end PT.Height
