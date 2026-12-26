module

public import CrossUniform.Insertion
public import CrossUniform.Averaging
public import CrossUniform.Weights

@[expose] public section

namespace CrossUniform.Orders
open Finset

/-- Uniform insertion codes. The last coordinate picks the slot,
counted from zero, of the first label. -/
def Code : ℕ → Type
  | 0 => Unit
  | m+1 => Code m × ℕ

def space : (m : ℕ) → Finset (Code m)
  | 0 => {()}
  | m+1 => (space m) ×ˢ range (m+1)

variable {α : Type} [DecidableEq α]

def rest (L : ℕ → α) (i : ℕ) := L (i+1)

def pref : (m : ℕ) → (ℕ → α) → Code m → ℕ → Finset α
  | 0, _, _, _ => ∅
  | m+1, L, (o,p), i =>
    if p < i then insert (L 0) (pref m (rest L) o (i-1)) else pref m (rest L) o i

variable {m : ℕ} {L : ℕ → α}

theorem grow (o : Code m) (ho : o ∈ space m) (i : ℕ) (hi : i < m) :
    ∃ j < m, pref m L o (i+1) = insert (L j) (pref m L o i) := by
  induction m generalizing i L with
  | zero => omega
  | succ m ih =>
    obtain ⟨o,p⟩ := o
    change (o,p) ∈ (space m ×ˢ range (m+1) : Finset (Code m × ℕ)) at ho
    simp only [mem_product,mem_range] at ho
    rcases lt_trichotomy p i with h|h|h
    · obtain ⟨j,hj,he⟩ := ih (L := rest L) o ho.1 (i-1) (by omega)
      rw [show i-1+1 = i by omega] at he
      refine ⟨j+1,by omega,?_⟩
      simp only [pref,ite_eq_left h,ite_eq_left (by omega : p < i+1),Nat.add_sub_cancel,he,rest]
      rw [insert_comm]
    · subst p; exact ⟨0,by omega,by simp [pref]⟩
    · by_cases hp : p < m+1
      · obtain ⟨j,hj,he⟩ := ih (L := rest L) o ho.1 i (by omega)
        exact ⟨j+1,by omega,by simpa [pref,h.not_gt,show ¬ p < i+1 by omega,rest] using he⟩
      · omega

theorem pref_zero (m : ℕ) (L : ℕ → α) (o : Code m) : pref m L o 0 = ∅ := by
  induction m generalizing L with
  | zero => rfl
  | succ m ih =>
    obtain ⟨o,p⟩ := o
    simp [pref,ih]

theorem pref_full (m : ℕ) (L : ℕ → α) (o : Code m) (ho : o ∈ space m) :
    pref m L o m = (range m).image L := by
  induction m generalizing L with
  | zero => simp [pref]
  | succ m ih =>
    obtain ⟨o,p⟩ := o
    change (o,p) ∈ (space m ×ˢ range (m+1) : Finset (Code m × ℕ)) at ho
    simp only [mem_product,mem_range] at ho
    rw [pref,ite_eq_left ho.2,Nat.add_sub_cancel,ih _ _ ho.1]
    ext x
    simp only [mem_insert,mem_image,mem_range,rest]
    constructor
    · rintro (rfl|⟨i,hi,rfl⟩)
      · exact ⟨0,by omega,rfl⟩
      · exact ⟨i+1,by omega,rfl⟩
    · rintro ⟨_|i,hi,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i,by omega,rfl⟩

def Distinct (m : ℕ) (L : ℕ → α) := ∀ i < m, ∀ j < m, L i = L j → i = j

omit [DecidableEq α] in
theorem Distinct.rest' (hl : Distinct (m+1) L) : Distinct m (rest L) :=
  fun i hi j hj e => Nat.succ.inj (hl (i+1) (by omega) (j+1) (by omega) e)

theorem head_absent (hl : Distinct (m+1) L) (o : Code m) (ho : o ∈ space m)
    (i : ℕ) (hi : i ≤ m) : L 0 ∉ pref m (rest L) o i := by
  induction i with
  | zero => simp [pref_zero]
  | succ i ih =>
    obtain ⟨j,hj,he⟩ := grow (L := rest L) o ho i hi
    rw [he,mem_insert]
    rintro (h|h)
    · have := hl 0 (by omega) (j+1) (by omega) h
      omega
    exact ih (by omega) h

theorem pref_card (hl : Distinct m L) (o : Code m) (ho : o ∈ space m)
    (i : ℕ) (hi : i ≤ m) : (pref m L o i).card = i := by
  induction m generalizing L i with
  | zero => have : i = 0 := by omega
            simp [this,pref]
  | succ m ih =>
    obtain ⟨o,p⟩ := o
    change (o,p) ∈ (space m ×ˢ range (m+1) : Finset (Code m × ℕ)) at ho
    simp only [mem_product,mem_range] at ho
    rw [pref]
    split
    · rw [card_insert_of_notMem (head_absent hl o ho.1 _ (by omega)),
        ih hl.rest' o ho.1 _ (by omega)]
      omega
    · exact ih hl.rest' o ho.1 _ (by omega)

/-- A test is biased towards earlier labels in the given list. -/
def Favors (m : ℕ) (L : ℕ → α) (D : Finset α → Prop) :=
  ∀ i j, i < j → j < m → ∀ X : Finset α, L i ∉ X → L j ∉ X →
    D (insert (L j) X) → D (insert (L i) X)

def Down (D : Finset α → Prop) := ∀ X Y, X ⊆ Y → D Y → D X

def incl (L : ℕ → α) (D : Finset α → Prop) (X : Finset α) := D (insert (L 0) X)

def trunc (L : ℕ → α) (D : Finset α → Prop) (b : ℕ) (X : Finset α) :=
  incl L D X ∨ D X ∧ X.card < b

variable {D : Finset α → Prop}

theorem Favors.drop (hd : Favors (m+1) L D) : Favors m (rest L) D :=
  fun i j h hj => hd (i+1) (j+1) (by omega) (by omega)

theorem Favors.incl' (hd : Favors (m+1) L D) (hl : Distinct (m+1) L) :
    Favors m (rest L) (incl L D) := by
  intro i j hij hj X hi' hj'
  have ne (a : ℕ) (ha : a < m) : L (a+1) ≠ L 0 := by
    intro e
    have := hl (a+1) (by omega) 0 (by omega) e
    omega
  unfold incl rest at *
  rw [insert_comm (L 0),insert_comm (L 0)]
  exact hd _ _ (by omega) (by omega) _ (by simp [hi',ne i (by omega)]) (by simp [hj',ne j hj])

theorem Favors.trunc' (hd : Favors (m+1) L D) (hl : Distinct (m+1) L) (b : ℕ) :
    Favors m (rest L) (trunc L D b) := by
  intro i j hij hj X hi' hj' h
  rcases h with h | ⟨h,hc⟩
  · exact Or.inl (hd.incl' hl i j hij hj X hi' hj' h)
  · rw [card_insert_of_notMem hj'] at hc
    exact Or.inr ⟨hd.drop i j hij hj X hi' hj' h, by rwa [card_insert_of_notMem hi']⟩

theorem Down.trunc' (hd : Down D) (L : ℕ → α) (b : ℕ) : Down (trunc L D b) := by
  intro X Y h he
  rcases he with he|⟨he,hc⟩
  · exact Or.inl (hd _ _ (insert_subset_insert _ h) he)
  · exact Or.inr ⟨hd _ _ h he,lt_of_le_of_lt (card_le_card h) hc⟩

theorem Favors.prefix (hd : Favors (m+1) L D) (hl : Distinct (m+1) L)
    (o : Code m) (ho : o ∈ space m) (i : ℕ) (hi : i < m) :
    D (pref m (rest L) o (i+1)) → incl L D (pref m (rest L) o i) := by
  obtain ⟨j,hj,he⟩ := grow (L := rest L) o ho i hi
  have hf : rest L j ∉ pref m (rest L) o i := by
    intro h
    have hh := pref_card hl.rest' o ho (i+1) hi
    rw [he,insert_eq_of_mem h,pref_card hl.rest' o ho i hi.le] at hh
    omega
  rw [he]
  exact hd 0 (j+1) (by omega) (by omega) _ (head_absent hl o ho i hi.le) hf

end CrossUniform.Orders
