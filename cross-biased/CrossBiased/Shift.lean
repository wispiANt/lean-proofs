module

public import CrossBiased.Statements

@[expose] public section
/- Adapted from lee-siggers-tokushige/LST/Shift.lean,
with Increasing and Shifted from Basic and Sections there. -/
open Finset
namespace CrossBiased
def Increasing {n : ℕ} (A : Family n) : Prop :=
  ∀ a ∈ A, ∀ b, a ⊆ b → b ∈ A

def Shifted {n : ℕ} (A : Family n) : Prop :=
  ∀ a ∈ A, ∀ i j : Fin n, i < j → i ∉ a → j ∈ a → insert i (a.erase j) ∈ A

variable {n t : ℕ} {A B : Family n} {a b : Point n} {i j : Fin n}

def swapPt (i j : Fin n) (a : Point n) := a.map (Equiv.swap i j).toEmbedding

@[simp] theorem mem_swap {k : Fin n} : k ∈ swapPt i j a ↔ Equiv.swap i j k ∈ a := by
  rw [swapPt,mem_map_equiv,Equiv.symm_swap]

@[simp] theorem swap_swap : swapPt i j (swapPt i j a) = a := by ext; simp

@[simp] theorem swap_card : (swapPt i j a).card = a.card := card_map _

theorem swap_mono (h : a ⊆ b) : swapPt i j a ⊆ swapPt i j b := map_subset_map.mpr h

theorem swap_fixed (h : i ∈ a ↔ j ∈ a) : swapPt i j a = a := by
  ext k
  by_cases hi : k = i
  · subst k; simp [h]
  by_cases hj : k = j
  · subst k; simp [h]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem swap_down (hi : i ∉ a) (hj : j ∈ a) :
    swapPt i j a = insert i (a.erase j) := by
  ext k
  by_cases e : k = i
  · subst k; simp [hj]
  by_cases f : k = j
  · subst k; simp [hi,e]
  simp [Equiv.swap_apply_of_ne_of_ne e f, e, f]

def shift (i j : Fin n) (A : Family n) : Family n :=
  univ.filter fun a =>
    if i ∈ a then a ∈ A ∨ swapPt i j a ∈ A else a ∈ A ∧ swapPt i j a ∈ A

theorem shift_mem : a ∈ shift i j A ↔
    if i ∈ a then a ∈ A ∨ swapPt i j a ∈ A else a ∈ A ∧ swapPt i j a ∈ A := by
  simp [shift]

theorem Increasing.shifted (h : Increasing A) (i j : Fin n) : Increasing (shift i j A) := by
  intro a ha b hab
  rw [shift_mem] at ha ⊢
  by_cases e : i ∈ a
  · rw [if_pos e] at ha
    rw [if_pos (hab e)]
    exact ha.imp (fun hh => h _ hh _ hab) (fun hh => h _ hh _ (swap_mono hab))
  rw [if_neg e] at ha
  split
  · exact Or.inl (h _ ha.1 _ hab)
  · exact ⟨h _ ha.1 _ hab, h _ ha.2 _ (swap_mono hab)⟩

theorem new_mem (ha : a ∈ shift i j A) (hna : a ∉ A) :
    i ∈ a ∧ j ∉ a ∧ swapPt i j a ∈ A := by
  rw [shift_mem] at ha
  split at ha
  · rename_i hi
    have e := ha.resolve_left hna
    refine ⟨hi, fun hj => ?_, e⟩
    rw [swap_fixed (by simp [hi,hj])] at e
    contradiction
  · exact (hna ha.1).elim

theorem swap_inter (i j : Fin n) (a b : Point n) :
    (swapPt i j a ∩ swapPt i j b).card = (a ∩ b).card := by
  rw [swapPt,swapPt,← map_inter,card_map]

theorem shifted_left (h : Cross t (A,B)) (ha : a ∈ shift i j A) (hna : a ∉ A)
    (hb : b ∈ shift i j B) (hb' : b ∈ B) : t ≤ (a ∩ b).card := by
  obtain ⟨hi,hj,hs⟩ := new_mem ha hna
  by_cases e : swapPt i j b ∈ B
  · simpa only [swap_inter] using h _ hs _ e
  have ib : i ∈ b := by
    by_contra hn
    rw [shift_mem, if_neg hn] at hb
    exact e hb.2
  have jb : j ∉ b := by
    intro jb
    rw [swap_fixed (by simp [ib,jb])] at e
    contradiction
  refine (h _ hs _ hb').trans (card_le_card ?_)
  intro k hk
  obtain ⟨hk,hkb⟩ := mem_inter.mp hk
  have kj : k ≠ j := fun e => jb (e ▸ hkb)
  by_cases ki : k = i
  · exact mem_inter.mpr ⟨ki.symm ▸ hi,hkb⟩
  rw [mem_swap, Equiv.swap_apply_of_ne_of_ne ki kj] at hk
  exact mem_inter.mpr ⟨hk,hkb⟩

theorem Cross.symm (h : Cross t (A,B)) : Cross t (B,A) := by
  intro b hb a ha
  rw [inter_comm]
  exact h a ha b hb

theorem Cross.shifted (h : Cross t (A,B)) (i j : Fin n) : Cross t (shift i j A, shift i j B) := by
  intro a ha b hb
  by_cases ea : a ∈ A
  · by_cases eb : b ∈ B
    · exact h _ ea _ eb
    rw [inter_comm]
    exact shifted_left h.symm hb eb ha ea
  by_cases eb : b ∈ B
  · exact shifted_left h ha ea hb eb
  simpa only [swap_inter] using h _ (new_mem ha ea).2.2 _ (new_mem hb eb).2.2

def route (i j : Fin n) (A : Family n) (a : Point n) :=
  if i ∈ a ∨ swapPt i j a ∈ A then a else swapPt i j a

theorem route_bij (i j : Fin n) (A : Family n) :
    Set.BijOn (route i j A) (A : Set (Point n)) (shift i j A : Set (Point n)) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha
    change a ∈ A at ha
    change route i j A a ∈ shift i j A
    unfold route
    split
    · rename_i he
      rw [shift_mem]
      split
      · exact Or.inl ha
      · exact ⟨ha, he.resolve_left (by assumption)⟩
    · rename_i he
      have hj : j ∈ a := by
        by_contra hn
        exact he (Or.inr (by rw [swap_fixed (by simp [hn,not_or.mp he |>.1])]; exact ha))
      rw [shift_mem, if_pos (by simp [hj]),swap_swap]
      exact Or.inr ha
  · intro a ha b hb he
    change a ∈ A at ha
    change b ∈ A at hb
    unfold route at he
    split at he <;> split at he
    · exact he
    · rename_i _ e
      exact (e (Or.inr (he ▸ ha))).elim
    · rename_i e _
      exact (e (Or.inr (he.symm ▸ hb))).elim
    · simpa using congrArg (swapPt i j) he
  · intro a ha
    change a ∈ shift i j A at ha
    by_cases e : a ∈ A
    · refine ⟨a,e,?_⟩
      rw [route, if_pos]
      by_cases hi : i ∈ a
      · exact Or.inl hi
      rw [shift_mem,if_neg hi] at ha
      exact Or.inr ha.2
    obtain ⟨hi,hj,he⟩ := new_mem ha e
    exact ⟨_,he, by simp [route,hj,e]⟩

theorem shift_sum {M : Type} [AddCommMonoid M] (f : Point n → M) :
    ∑ a ∈ shift i j A, f a = ∑ a ∈ A, f (route i j A a) := by
  obtain ⟨hf,hi,hs⟩ := route_bij i j A
  exact (sum_bij (fun a _ => route i j A a) (fun _ ha => hf ha)
    (fun _ ha _ hb he => hi ha hb he)
    (fun a ha => by obtain ⟨b,hb,he⟩ := hs ha; exact ⟨b,hb,he⟩)
    (fun _ _ => rfl)).symm

theorem shift_measure (p : ℝ) (A : Family n) (i j : Fin n) :
    mu p (shift i j A) = mu p A := by
  unfold mu
  rw [shift_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold route
  split <;> simp

def loadPt (a : Point n) := ∑ i ∈ a, i.val
def loadFamily (A : Family n) := ∑ a ∈ A, loadPt a

theorem route_strict (h : i < j) (hi : i ∉ a) (hj : j ∈ a) (he : swapPt i j a ∉ A) :
    loadPt (route i j A a) < loadPt a := by
  rw [route, if_neg (by simp [hi,he]),swap_down hi hj]
  unfold loadPt
  rw [sum_insert (by simp [hi]), ← sum_erase_add _ _ hj]
  have : i.val < j.val := h
  omega

theorem load_le (h : i < j) (A : Family n) :
    loadFamily (shift i j A) ≤ loadFamily A ∧
    (loadFamily (shift i j A) = loadFamily A →
      ∀ a ∈ A, i ∉ a → j ∈ a → insert i (a.erase j) ∈ A) := by
  have hl : ∀ a ∈ A, loadPt (route i j A a) ≤ loadPt a := by
    intro a ha
    by_cases e : i ∈ a ∨ swapPt i j a ∈ A
    · simp [route,e]
    obtain ⟨hi,he⟩ := not_or.mp e
    have hj : j ∈ a := by
      by_contra hn
      rw [swap_fixed (by simp [hi,hn])] at he
      contradiction
    exact (route_strict h hi hj he).le
  unfold loadFamily
  rw [shift_sum]
  refine ⟨sum_le_sum hl, ?_⟩
  intro eq a ha hi hj
  rw [← swap_down hi hj]
  by_contra he
  exact (sum_lt_sum hl ⟨a,ha,route_strict h hi hj he⟩).ne eq

/-- Simultaneous shift induction, allowing a separate equality reversal step. -/
theorem shift_induction (P : Family n → Family n → Prop)
    (done : ∀ A B, Increasing A → Increasing B → Cross t (A,B) → Shifted A → Shifted B → P A B)
    (back : ∀ A B, Increasing A → Increasing B → Cross t (A,B) → ∀ i j : Fin n, i < j →
      P (shift i j A) (shift i j B) → P A B)
    (ha : Increasing A) (hb : Increasing B) (h : Cross t (A,B)) : P A B := by
  suffices ∀ d : ℕ, ∀ A B : Family n, Increasing A → Increasing B → Cross t (A,B) →
      loadFamily A + loadFamily B < d → P A B from
    this _ A B ha hb h (Nat.lt_succ_self _)
  intro d
  induction d with
  | zero => intro A B _ _ _ hd; omega
  | succ d ih =>
    intro A B ha hb h hd
    by_cases e : ∃ i j : Fin n, i < j ∧
        loadFamily (shift i j A) + loadFamily (shift i j B) < loadFamily A + loadFamily B
    · obtain ⟨i,j,hij,lt⟩ := e
      exact back _ _ ha hb h i j hij
        (ih _ _ (ha.shifted i j) (hb.shifted i j) (h.shifted i j) (by omega))
    push Not at e
    apply done _ _ ha hb h
    · intro a ha i j hij
      exact (load_le hij A).2 (by have := e i j hij; have := (load_le hij A).1
                                  have := (load_le hij B).1; omega) a ha
    · intro b hb i j hij
      exact (load_le hij B).2 (by have := e i j hij; have := (load_le hij A).1
                                  have := (load_le hij B).1; omega) b hb
end CrossBiased
