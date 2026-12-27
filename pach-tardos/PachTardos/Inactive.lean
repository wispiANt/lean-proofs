module

public import PachTardos.Balance

@[expose] public section

namespace PT.Height
open Finset PT.Rank
variable {α : Type*} [LinearOrder α] {I : Finset α} {w : α → ℝ}
  {A D : Finset (Finset α)} {r : ℕ} {b : α}

lemma inactive_iff (hd : downset A) : ¬active b A ↔ plus b A = minus b A := by
  constructor
  · intro hn
    exact Subset.antisymm (fun E he => by
      by_contra hh
      exact hn ⟨E,mem_sdiff.mpr ⟨he,hh⟩⟩) (sub_minus hd)
  · intro he
    simp [active,he]

lemma active_other (hw : ∀ x ∈ I, 1 ≤ w x)
    (ha : A ⊆ I.powerset) (hd : D ⊆ I.powerset)
    (ho : Rank.best w I r A D) (ht : admissible r A D)
    (hp : 0 < weight w D) (hb : b ∈ I) (hx : active b A) : active b D := by
  by_contra hn
  obtain ⟨E,he⟩ := hx
  obtain ⟨he,hn'⟩ := mem_sdiff.mp he
  obtain ⟨he,hb'⟩ := mem_filter.mp he
  apply hn'
  refine minus_iff.mpr ⟨hb',augment hw ha hd ho ht hp
    (insert_subset hb (mem_powerset.mp (ha he))) ?_⟩
  intro F hf
  have hF : insert b F ∈ D := by
    by_cases h : b ∈ F
    · rwa [insert_eq_of_mem h]
    by_contra hh
    exact hn ⟨F,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hf,h⟩,fun hh' => hh (minus_iff.mp hh').2⟩⟩
  rw [insert_union,← union_insert]
  exact ht E he _ hF

lemma active_earlier (hs : shifted I A) (hd : downset A) (hb : b ∈ I) (hx : active b A)
    {i : α} (hi : i ≤ b) : active i A := by
  rcases hi.eq_or_lt with rfl | hi'
  · exact hx
  by_contra hn
  have hignore := (inactive_iff hd).mp hn
  obtain ⟨E,he⟩ := hx
  obtain ⟨he,hn'⟩ := mem_sdiff.mp he
  obtain ⟨he,hb'⟩ := mem_filter.mp he
  have hh : insert i E ∈ A := by
    by_cases h : i ∈ E
    · rwa [insert_eq_of_mem h]
    have hplus : E ∈ plus i A := mem_filter.mpr ⟨he,h⟩
    rw [hignore] at hplus
    exact (minus_iff.mp hplus).2
  have hnew := hs _ hh i (mem_insert_self _ _) b hb hi' (by simp [hb',hi'.ne'])
  apply hn'
  refine minus_iff.mpr ⟨hb',?_⟩
  by_cases h : i ∈ E
  · have hplus : insert b (E.erase i) ∈ plus i A := by
      rw [insert_eq_of_mem h] at hnew
      exact mem_filter.mpr ⟨hnew,by simp [hi'.ne]⟩
    rw [hignore] at hplus
    have hmem := (minus_iff.mp hplus).2
    rwa [insert_comm,insert_erase h] at hmem
  · rwa [erase_insert h] at hnew

lemma drop_feasible (ht : admissible r A D) (hd : downset A) (hn : ¬active b A) :
    admissible (r-1) (plus b A) (plus b D) := by
  intro E he F hf
  rw [(inactive_iff hd).mp hn] at he
  obtain ⟨h1,he⟩ := minus_iff.mp he
  obtain ⟨hf,h2⟩ := mem_filter.mp hf
  have h := ht _ he F hf
  rw [insert_union,card_insert_of_notMem (by simp [h1,h2])] at h
  omega

lemma drop_best (hb : b ∉ I) (hw : 1 ≤ w b) (hr : 0 < r)
    (ho : Rank.best w (insert b I) r A D)
    (ha : downset A) (hd : downset D) (hn : ¬active b A) (hn' : ¬active b D) :
    Rank.best w I (r-1) (plus b A) (plus b D) := by
  intro X Y hx hy ht
  have hX : ∀ E ∈ X, E ⊆ I := fun _ he => mem_powerset.mp (hx he)
  have hY : ∀ E ∈ Y, E ⊆ I := fun _ he => mem_powerset.mp (hy he)
  have hlt : ∀ E ∈ X, ∀ F ∈ Y, (E ∪ F).card < r :=
    fun E he F hf => by have := ht E he F hf; omega
  have hp : Pair I r X X Y Y :=
    ⟨hX,hY,Subset.refl _,Subset.refl _,fun E he F hf => (hlt E he F hf).le,hlt,hlt⟩
  have h := split_best hb ho _ _ _ _ hp
  rw [← (inactive_iff ha).mp hn,← (inactive_iff hd).mp hn'] at h
  unfold mass₂ at h
  apply le_of_mul_le_mul_left _ (show 0 < (1+w b)^2 by nlinarith)
  linarith only [h]

lemma drop_shifted (hs : shifted (insert b I) A) (hb : b ∉ I) :
    shifted I (plus b A) := by
  intro E he x hx y hy hlt hn
  obtain ⟨he,hh⟩ := mem_filter.mp he
  have hne : b ≠ y := fun h => hb (h ▸ hy)
  exact mem_filter.mpr ⟨hs _ he x hx y (mem_insert_of_mem hy) hlt hn,
    by simp [hne,hh]⟩
end PT.Height

namespace PT.Height
open Finset PT.Rank
variable {α : Type*} [LinearOrder α] {I J : Finset α} {w : α → ℝ}
  {A D : Finset (Finset α)} {t a : ℕ} {b : α}

def cylinder (I J : Finset α) (a : ℕ) :=
  I.powerset.filter fun E => (J ∩ E).card ≤ a

lemma cylinder_self (I : Finset α) (a : ℕ) : cylinder I I a = cap I a := by
  unfold cylinder cap
  exact filter_congr fun E he => by rw [inter_eq_right.mpr (mem_powerset.mp he)]

lemma lift_cylinder (hb : b ∉ I) (hs : J ⊆ I)
    (hd : downset A) (hn : ¬active b A)
    (h : plus b A = cylinder I J a) : A = cylinder (insert b I) J a := by
  ext E
  have h1 : E ∈ A ↔ E.erase b ∈ plus b A := by
    constructor
    · intro he
      exact mem_filter.mpr ⟨hd _ he _ (erase_subset _ _),notMem_erase _ _⟩
    · intro he
      rw [(inactive_iff hd).mp hn] at he
      exact hd _ (minus_iff.mp he).2 _
        (fun x hx => by by_cases e : x = b
                        · simp [e]
                        · exact mem_insert_of_mem (mem_erase.mpr ⟨e,hx⟩))
  have h2 : J ∩ E.erase b = J ∩ E := by
    ext x
    by_cases e : x = b
    · simp [e,show b ∉ J from fun hh => hb (hs hh)]
    · simp [e]
  rw [h1,h,cylinder,cylinder,mem_filter,mem_filter,mem_powerset,mem_powerset,h2]
  exact and_congr_left' (by
    constructor
    · intro he x hx
      by_cases e : x = b
      · simp [e]
      · exact mem_insert_of_mem (he (mem_erase.mpr ⟨e,hx⟩))
    · intro he x hx
      exact (mem_insert.mp (he (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1)

structure OrderedPair (w : α → ℝ) (I : Finset α) (t : ℕ) (A D : Finset (Finset α)) : Prop where
  unit : ∀ i ∈ I, 1 ≤ w i
  integral : ∀ i ∈ I, ∃ n : ℕ, w i = n
  order : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → w i ≤ w j
  left : A ⊆ I.powerset
  right : D ⊆ I.powerset
  feasible : admissible (I.card-t) A D
  optimal : Rank.best w I (I.card-t) A D
  positive : 0 < weight w A
  positive' : 0 < weight w D
  shifts : shifted I A
  shifts' : shifted I D

lemma OrderedPair.symm (h : OrderedPair w I t A D) : OrderedPair w I t D A :=
  ⟨h.unit,h.integral,h.order,h.right,h.left,
    fun E he F hf => by rw [union_comm];exact h.feasible F hf E he,
    RankBest_symm h.optimal,h.positive',h.positive,h.shifts',h.shifts⟩

lemma OrderedPair.down (h : OrderedPair w I t A D) : downset A :=
  downward h.unit h.left h.right h.optimal h.feasible h.positive'

lemma OrderedPair.drop (h : OrderedPair w (insert b I) t A D)
    (hb : b ∉ I) (hn : ¬active b A) (hm : ¬active b D) :
    t ≤ I.card ∧ OrderedPair w I t (plus b A) (plus b D) := by
  have h0 := h.unit b (mem_insert_self _ _)
  have hp := h.positive
  have hq := h.positive'
  rw [split_weight w b,← (inactive_iff h.down).mp hn] at hp
  rw [split_weight w b,← (inactive_iff h.symm.down).mp hm] at hq
  have h1 : 0 < weight w (plus b A) := by
    by_contra! hh
    nlinarith only [hp,hh,mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans h0) hh]
  have h2 : 0 < weight w (plus b D) := by
    by_contra! hh
    nlinarith only [hq,hh,mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans h0) hh]
  have hne (X : Finset (Finset α)) (hx : 0 < weight w X) : X.Nonempty := by
    by_contra hn
    simp [weight,not_nonempty_iff_eq_empty.mp hn] at hx
  obtain ⟨E,he⟩ := hne _ h1
  obtain ⟨F,hf⟩ := hne _ h2
  have hlt := (split_pair h.left h.right h.down h.symm.down h.feasible).strictLeft E
    ((inactive_iff h.down).mp hn ▸ he) F hf
  have hr : 0 < (insert b I).card-t := Nat.zero_lt_of_lt hlt
  have hc := card_insert_of_notMem hb
  have ht : (insert b I).card-t-1 = I.card-t := by omega
  refine ⟨by omega,fun i hi => h.unit i (mem_insert_of_mem hi),
    fun i hi => h.integral i (mem_insert_of_mem hi),
    fun i hi j hj => h.order i (mem_insert_of_mem hi) j (mem_insert_of_mem hj),
    fun _ he => mem_powerset.mpr (plus_ground h.left _ he),
    fun _ he => mem_powerset.mpr (plus_ground h.right _ he),
    ht ▸ drop_feasible h.feasible h.down hn,
    ht ▸ drop_best hb h0 hr h.optimal h.down h.symm.down hn hm,h1,h2,
    drop_shifted h.shifts hb,drop_shifted h.shifts' hb⟩
end PT.Height

namespace PT.Height
open Finset PT.Rank
variable {α : Type*} [LinearOrder α] {I : Finset α} {w : α → ℝ}
  {A D : Finset (Finset α)} {t : ℕ}

def balanced (I : Finset α) (t : ℕ) (A D : Finset (Finset α)) : Prop :=
  let r := I.card-t
  (A = cap I (r/2) ∧ D = cap I (r-r/2)) ∨
  (D = cap I (r/2) ∧ A = cap I (r-r/2))

def listed (I : Finset α) (t : ℕ) (A D : Finset (Finset α)) : Prop :=
  ∃ J ⊆ I, t ≤ J.card ∧ before J (I \ J) ∧
    let r := J.card-t
    (A = cylinder I J (r/2) ∧ D = cylinder I J (r-r/2)) ∨
    (D = cylinder I J (r/2) ∧ A = cylinder I J (r-r/2))

lemma listed_self (ht : t ≤ I.card) (h : balanced I t A D) : listed I t A D := by
  refine ⟨I,Subset.refl _,ht,?_,?_⟩
  · intro i hi j hj
    exact ((mem_sdiff.mp hj).2 (mem_sdiff.mp hj).1).elim
  · simpa only [cylinder_self, balanced] using h

lemma ordered_classification
    (fair : ∀ {J X Y}, OrderedPair w J t X Y → t ≤ J.card →
      (∀ i ∈ J, w i = 1) → (∀ i ∈ J, active i X ∧ active i Y) → balanced J t X Y)
    (ht : 2 ≤ t) (hn : t ≤ I.card) (h : OrderedPair w I t A D) : listed I t A D := by
  induction I using Finset.strongInductionOn generalizing A D with
  | _ I ih =>
    have hne : I.Nonempty := card_pos.mp (by omega)
    let b := I.max' hne
    have hb : b ∈ I := max'_mem _ _
    have hmax (i) (hi : i ∈ I) : i ≤ b := le_max' _ _ hi
    by_cases hx : active b A
    · have hy := active_other h.unit h.left h.right h.optimal h.feasible h.positive' hb hx
      have hall (i) (hi : i ∈ I) : active i A ∧ active i D :=
        ⟨active_earlier h.shifts h.down hb hx (hmax i hi),
          active_earlier h.shifts' h.symm.down hb hy (hmax i hi)⟩
      apply listed_self hn
      by_cases h1 : ∀ i ∈ I, w i = 1
      · exact fair h hn h1 hall
      push Not at h1
      obtain ⟨i,hi,hn'⟩ := h1
      have h' : ActivePair w I (I.card-t) A D :=
        ⟨h.unit,h.integral,h.order,⟨i,hi,lt_of_le_of_ne (h.unit i hi) (Ne.symm hn')⟩,
          h.left,h.right,h.feasible,h.optimal,h.positive,h.positive',h.shifts,h.shifts',hall⟩
      exact h'.cuts (by omega)
    · have hy : ¬active b D := fun hy => hx (active_other h.unit h.right h.left
        h.symm.optimal h.symm.feasible h.positive hb hy)
      have h' : OrderedPair w (insert b (I.erase b)) t A D := by rwa [insert_erase hb]
      obtain ⟨ht',hdrop⟩ := h'.drop (notMem_erase _ _) hx hy
      obtain ⟨J,hj,hjt,hord,hc⟩ := ih (I.erase b) (erase_ssubset hb) ht' hdrop
      have hbefore : before J (I \ J) := by
        intro x hx y hy
        have hxi := mem_erase.mp (hj hx)
        by_cases he : y = b
        · rw [he]
          exact lt_of_le_of_ne (hmax x hxi.2) hxi.1
        exact hord x hx y (mem_sdiff.mpr
          ⟨mem_erase.mpr ⟨he,(mem_sdiff.mp hy).1⟩,(mem_sdiff.mp hy).2⟩)
      refine ⟨J,hj.trans (erase_subset _ _),hjt,hbefore,?_⟩
      have hA (a) (he : plus b A = cylinder (I.erase b) J a) :
          A = cylinder I J a := by
        simpa only [insert_erase hb] using lift_cylinder (notMem_erase _ _) hj h.down hx he
      have hD (a) (he : plus b D = cylinder (I.erase b) J a) :
          D = cylinder I J a := by
        simpa only [insert_erase hb] using lift_cylinder (notMem_erase _ _) hj h.symm.down hy he
      rcases hc with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact Or.inl ⟨hA _ h1,hD _ h2⟩
      · exact Or.inr ⟨hD _ h1,hA _ h2⟩
end PT.Height
