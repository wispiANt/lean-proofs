module

public import PachTardos.Heights

@[expose] public section

/-! Dual threshold representation. First-row patterns store included tail
labels. Second-row patterns store omitted tail labels. Both store the
number of core omissions. -/
noncomputable section
namespace PT.Height
open Finset
abbrev Patterns (α : Type*) := Finset (Finset α × ℕ)
variable {α : Type*} [DecidableEq α] {T X Y : Finset α} {K L : ℤ}
  {A B : Patterns α} {i : α}

def test (K : ℤ) (A B : Patterns α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, (a.2 : ℤ) + b.2 ≤ K + ((a.1 \ b.1).card : ℤ)

def valid (T : Finset α) (L : ℤ) (A : Patterns α) : Prop :=
  ∀ a ∈ A, a.1 ⊆ T ∧ (a.2 : ℤ) ≤ L

def caps (B : Patterns α) (K L : ℤ) (X : Finset α) :=
  insert L (B.image fun b => K - (b.2 : ℤ) + ((X \ b.1).card : ℤ))

def envelope (B : Patterns α) (K L : ℤ) (X : Finset α) :=
  (caps B K L X).min' (insert_nonempty _ _)

lemma le_envelope {d : ℤ} :
    d ≤ envelope B K L X ↔ d ≤ L ∧
      ∀ b ∈ B, d ≤ K - (b.2 : ℤ) + ((X \ b.1).card : ℤ) := by
  unfold envelope caps
  rw [le_min'_iff]
  simp only [forall_mem_insert,forall_mem_image]

lemma cap_top : envelope B K L X ≤ L :=
  (le_envelope.mp (le_refl _)).1

lemma cap_le {b : Finset α × ℕ} (hb : b ∈ B) :
    envelope B K L X ≤ K - (b.2 : ℤ) + ((X \ b.1).card : ℤ) :=
  (le_envelope.mp (le_refl _)).2 b hb

lemma cap_lower (hv : valid T L B) (hk : K ≤ L) (hl : 0 ≤ L) :
    K-L ≤ envelope B K L X := by
  refine le_envelope.mpr ⟨by omega,?_⟩
  intro b hb
  have := (hv b hb).2
  omega

lemma envelope_mono (h : X ⊆ Y) : envelope B K L X ≤ envelope B K L Y := by
  refine le_envelope.mpr ⟨cap_top,?_⟩
  intro b hb
  have := cap_le (K := K) (L := L) (X := X) hb
  have hle : (X \ b.1).card ≤ (Y \ b.1).card := card_le_card fun z hz =>
    mem_sdiff.mpr ⟨h (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
  omega

lemma envelope_steps : Steps T (envelope B K L) := by
  intro Z _ x _
  refine ⟨envelope_mono (subset_insert _ _),?_⟩
  rw [← sub_le_iff_le_add]
  refine le_envelope.mpr ⟨(sub_le_self _ (by decide)).trans cap_top,?_⟩
  intro b hb
  have := cap_le (K := K) (L := L) (X := insert x Z) hb
  have hs : insert x Z \ b.1 ⊆ insert x (Z \ b.1) := by
    intro z hz
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
    rcases mem_insert.mp hz with rfl | h
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨h,hn⟩)
  have hle := (card_le_card hs).trans (card_insert_le _ _)
  omega

def realized (T : Finset α) (L : ℕ) (f : Face α) : Patterns α :=
  (T.powerset ×ˢ range (L+1)).filter fun a => (a.2 : ℤ) ≤ f a.1

omit [DecidableEq α] in
lemma mem_realized {a : Finset α × ℕ} {l : ℕ} {f : Face α} :
    a ∈ realized T l f ↔ a.1 ⊆ T ∧ a.2 ≤ l ∧ (a.2 : ℤ) ≤ f a.1 := by
  simp [realized, Nat.lt_succ_iff,and_assoc]

omit [DecidableEq α] in
lemma realized_valid (T : Finset α) (l : ℕ) (f : Face α) : valid T l (realized T l f) := by
  intro a ha
  obtain ⟨hs,hle,_⟩ := mem_realized.mp ha
  exact ⟨hs,by exact_mod_cast hle⟩

lemma dual_feasible {f : Face α} {l : ℕ} (hs : Steps T f) :
    test K (realized T l f) (realized T l (fun Y => K-f Y)) := by
  intro a ha b hb
  obtain ⟨hx,_,h1⟩ := mem_realized.mp ha
  obtain ⟨hy,_,h2⟩ := mem_realized.mp hb
  have := steps_diff hs hx hy
  omega

def saturated (T : Finset α) (K : ℤ) (l : ℕ) (A B : Patterns α) : Prop :=
  ∀ A' B', valid T l A' → valid T l B' → test K A' B' →
    A ⊆ A' → B ⊆ B' → A = A' ∧ B = B'

theorem representation {l : ℕ} (ha : valid T l A) (hb : valid T l B)
    (ht : test K A B) (hm : saturated T K l A B) :
    A = realized T l (envelope B K l) ∧
    B = realized T l (fun Y => K-envelope B K l Y) := by
  refine hm _ _ (realized_valid _ _ _) (realized_valid _ _ _) (dual_feasible envelope_steps) ?_ ?_
  · intro a h
    obtain ⟨hs,hc⟩ := ha a h
    refine mem_realized.mpr ⟨hs,by omega,le_envelope.mpr ⟨hc,?_⟩⟩
    intro b h'
    have := ht a h b h'
    omega
  · intro b h
    obtain ⟨hs,hc⟩ := hb b h
    have hle := cap_le (K := K) (L := l) (X := b.1) h
    simp at hle
    refine mem_realized.mpr ⟨hs,by omega,?_⟩
    omega
end PT.Height

namespace PT.Height
open Finset
variable {α : Type*} [DecidableEq α] {J : Finset α} {K L : ℤ}
  {B : Patterns α} {i : α}

def tailShift (J : Finset α) (i : α) (B : Patterns α) :=
  ∀ b ∈ B, i ∈ b.1 → ∀ x ∈ J, x ∉ b.1 → (insert x (b.1.erase i), b.2) ∈ B

lemma shifted_envelope (hi : i ∉ J) (hs : tailShift J i B) :
    Shift J (envelope B K L) (fun Z => envelope B K L (insert i Z)) := by
  intro Z hz x hx
  refine le_envelope.mpr ⟨cap_top,?_⟩
  intro b hb
  by_cases h : i ∈ b.1 ∧ x ∉ b.1
  · have h' := hs b hb h.1 x hx h.2
    have hu := cap_le (X := insert x Z) (K := K) (L := L) h'
    have hsub : insert x Z \ insert x (b.1.erase i) ⊆ insert i Z \ b.1 := by
      intro y hy
      obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
      have hne : y ≠ x := fun he => hn (he ▸ mem_insert_self _ _)
      have hy' := (mem_insert.mp hy).resolve_left hne
      exact mem_sdiff.mpr ⟨mem_insert_of_mem hy',fun hh =>
        hn (mem_insert_of_mem (mem_erase.mpr ⟨fun e => hi (e ▸ hz hy'),hh⟩))⟩
    exact hu.trans (add_le_add_right (by exact_mod_cast card_le_card hsub) _)
  · have hu := cap_le (X := insert x Z) (K := K) (L := L) hb
    have hle : (insert x Z \ b.1).card ≤ (insert i Z \ b.1).card := by
      by_cases hh : x ∈ b.1
      · apply card_le_card
        intro y hy
        obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
        exact mem_sdiff.mpr ⟨mem_insert_of_mem ((mem_insert.mp hy).resolve_left
          (fun e => hn (e ▸ hh))),hn⟩
      have hni : i ∉ b.1 := fun hh' => h ⟨hh',hh⟩
      have he : insert i Z \ b.1 = insert i (Z \ b.1) := by
        ext y
        by_cases hy : y = i
        · simp [hy,hni]
        · simp [hy]
      have hsub : insert x Z \ b.1 ⊆ insert x (Z \ b.1) := by
        intro y hy
        obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
        rcases mem_insert.mp hy with rfl | h
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_sdiff.mpr ⟨h,hn⟩)
      rw [he,card_insert_of_notMem (by simp [show i ∉ Z from fun h => hi (hz h)])]
      exact (card_le_card hsub).trans (card_insert_le _ _)
    exact hu.trans (add_le_add_right (by exact_mod_cast hle) _)

lemma good_envelope (hv : valid (insert i J) L B) (hk : K ≤ L) (hl : 0 ≤ L) :
    Good J K L (envelope B K L) (fun Z => envelope B K L (insert i Z)) := by
  refine ⟨envelope_steps,?_,?_,fun _ _ => ⟨cap_lower hv hk hl,cap_top⟩⟩
  · intro Z hz x hx
    dsimp
    rw [insert_comm i x]
    exact envelope_steps _ (insert_subset (mem_insert_self i J)
      (hz.trans (subset_insert _ _))) x (mem_insert_of_mem hx)
  · intro Z hz
    exact envelope_steps _ (hz.trans (subset_insert i J)) _ (mem_insert_self i J)
end PT.Height

namespace PT.Height
open Finset
variable {α : Type*} [DecidableEq α] {T : Finset α} {K : ℤ} {l : ℕ}
  {A B : Patterns α}

/-- The elementary budget for a permutation-invariant core can be
truncated at the core size. Shifting a common tail point to an unused
core point removes that truncation. -/
def coreShift (A : Patterns α) :=
  ∀ a ∈ A, 0 < a.2 → ∀ x ∈ a.1, (a.1.erase x,a.2-1) ∈ A

lemma untruncate (hv : valid T l B) (hk : K < l) (hs : coreShift A)
    (ht : ∀ a ∈ A, ∀ b ∈ B, (min l (a.2+b.2) : ℕ) ≤ K + ((a.1 \ b.1).card : ℤ)) :
    test K A B := by
  intro a ha b hb
  have hl := (hv b hb).2
  suffices h : ∀ n : ℕ, ∀ a ∈ A, a.2 ≤ n →
      (a.2 : ℤ) + b.2 ≤ K + ((a.1 \ b.1).card : ℤ) from h a.2 a ha le_rfl
  intro n
  induction n with
  | zero =>
    intro a ha hn
    have h := ht a ha b hb
    omega
  | succ n ih =>
    intro a ha hn
    have h := ht a ha b hb
    by_cases he : a.2 + b.2 ≤ l
    · omega
    have hp : 0 < (a.1 \ b.1).card := by omega
    obtain ⟨x,hx⟩ := card_pos.mp hp
    have h' := hs a ha (by omega) x (mem_sdiff.mp hx).1
    have hh := ih _ h' (by dsimp; omega)
    have hd : a.1.erase x \ b.1 = (a.1 \ b.1).erase x := by
      ext y
      simp [and_assoc]
    dsimp at hh
    rw [hd,card_erase_of_mem hx] at hh
    omega
end PT.Height
