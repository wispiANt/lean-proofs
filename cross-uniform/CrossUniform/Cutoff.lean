module

public import CrossUniform.Mean
public import Mathlib.Order.Int.LeastGreatest

@[expose] public section

open Finset
namespace CrossUniform.Orders
variable {n M N : ℕ} {P Q : ℕ → Fin n}

def ask (s : ℕ) (i : ℤ) := (s+i).toNat

def passes (M N : ℕ) (P Q : ℕ → Fin n) (s r : ℕ)
    (D : Finset (Fin n) → Finset (Fin n) → Prop) (o : Code M) (p : Code N) (i : ℤ) :=
  ask s i ≤ M ∧ ask r i ≤ N ∧ D (pref M P o (ask s i)) (pref N Q p (ask r i))

theorem cutoff_exists {s r : ℕ} {D : Finset (Fin n) → Finset (Fin n) → Prop}
    (P Q : ℕ → Fin n) (he : D ∅ ∅)
    (hd : ∀ X Y U V, X ⊆ U → Y ⊆ V → D U V → D X Y)
    (o : Code M) (ho : o ∈ space M) (p : Code N) (hp : p ∈ space N) :
    ∃ I : ℤ, ∀ i : ℤ, i ≤ I ↔ passes M N P Q s r D o p i := by
  have hb : ∃ b : ℤ, ∀ i, passes M N P Q s r D o p i → i ≤ b := by
    refine ⟨M,fun i h => ?_⟩
    have := h.1
    unfold ask at this
    omega
  have hi : ∃ i, passes M N P Q s r D o p i := by
    refine ⟨-(s:ℤ)-r,?_⟩
    rw [passes,show ask s (-(s:ℤ)-r) = 0 by unfold ask;omega,
      show ask r (-(s:ℤ)-r) = 0 by unfold ask;omega,pref_zero,pref_zero]
    exact ⟨Nat.zero_le _,Nat.zero_le _,he⟩
  obtain ⟨I,⟨hx,hy,h⟩,hm⟩ := Int.exists_greatest_of_bdd hb hi
  refine ⟨I,fun i => ⟨fun hi' => ?_,hm i⟩⟩
  have h1 : ask s i ≤ ask s I := by unfold ask;omega
  have h2 : ask r i ≤ ask r I := by unfold ask;omega
  exact ⟨h1.trans hx,h2.trans hy,hd _ _ _ _ (pref_mono o ho h1 hx) (pref_mono p hp h2 hy) h⟩

def Tilt (M : ℕ) (P : ℕ → Fin n) (R : ℚ) (z : Code M → ℚ) :=
  ∃ (D : Finset (Fin n) → Prop) (c : ℚ), Down D ∧ Favors M P D ∧ 0 < c ∧
    ∀ o ∈ space M, z o = c*R^(rank M P D o)

theorem conditional {s : ℕ} {I : Code M → ℤ} {R : ℚ}
    (hl : Distinct M P) (hr : 0 < R)
    (D : ℤ → Finset (Fin n) → Prop)
    (hd : ∀ i j, i ≤ j → ∀ X Y, X ⊆ Y → D j Y → D i X)
    (hf : ∀ i, Favors M P (D i))
    (spec : ∀ o ∈ space M, ∀ i : ℤ, i ≤ I o ↔ ask s i ≤ M ∧ D i (pref M P o (ask s i))) :
    Tilt M P R (fun o => R^(I o)) := by
  let E (X : Finset (Fin n)) := D (X.card-s:ℤ) X
  have down : Down E := by
    intro X Y h
    exact hd _ _ (by have := card_le_card h;omega) X Y h
  have fav : Favors M P E := by
    intro i j hij hj X hi hx
    unfold E
    rw [card_insert_of_notMem hi,card_insert_of_notMem hx]
    exact hf _ i j hij hj X hi hx
  by_cases hz : D (-(s:ℤ)) ∅
  · refine ⟨E,R^(-(s:ℤ)-1),down,fav,zpow_pos hr _,?_⟩
    intro o ho
    have h0 := (spec o ho (-(s:ℤ))).mpr (by simp [ask,pref_zero,hz])
    have hm := ((spec o ho (I o)).mp le_rfl).1
    unfold ask at hm
    have he : rank M P E o = (s + I o + 1).toNat := by
      apply rank_unique down o ho (by omega)
      intro i hi
      unfold E
      rw [pref_card hl o ho i hi]
      have eq := spec o ho (i-s)
      rw [show ask s (i-s) = i by unfold ask;omega,and_iff_right hi] at eq
      rw [← eq]; omega
    dsimp only
    rw [he,← zpow_natCast,← zpow_add₀ hr.ne']
    congr 1
    omega
  · have low (o : Code M) (ho : o ∈ space M) : I o < -(s:ℤ) := by
      by_contra! h
      have := ((spec o ho _).mp h).2
      simp [ask,pref_zero,hz] at this
    have compare (o p : Code M) (ho : o ∈ space M) (hp : p ∈ space M) : I o ≤ I p := by
      have he := (spec o ho (I o)).mp le_rfl
      rw [spec p hp]
      have ha : ask s (I o) = 0 := by have := low o ho;unfold ask;omega
      simpa only [ha,pref_zero] using he
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (space M).card by rw [space_size];exact Nat.factorial_pos _)
    let F : Finset (Fin n) → Prop := fun _ => False
    refine ⟨F,R^(I p),fun _ _ _ => id,fun _ _ _ _ _ _ _ => id,zpow_pos hr _,?_⟩
    intro o ho
    have he : rank M P F o = 0 := rank_unique (fun _ _ _ => id) o ho (Nat.zero_le _)
      (fun i _ => by simp [F])
    dsimp only
    rw [he,pow_zero,mul_one,le_antisymm (compare o p ho hp) (compare p o hp ho)]

structure TestPair (M N : ℕ) (P Q : ℕ → Fin n)
    (D : Finset (Fin n) → Finset (Fin n) → Prop) : Prop where
  empty : D ∅ ∅
  down : ∀ X Y U V, X ⊆ U → Y ⊆ V → D U V → D X Y
  left : ∀ Y, Favors M P (fun X => D X Y)
  right : ∀ X, Favors N Q (D X)

variable {D : Finset (Fin n) → Finset (Fin n) → Prop} {s r : ℕ}
  {I : Code M → Code N → ℤ} {R : ℚ}

def Last (M N : ℕ) (P Q : ℕ → Fin n) (s r : ℕ)
    (D : Finset (Fin n) → Finset (Fin n) → Prop) (I : Code M → Code N → ℤ) :=
  ∀ o ∈ space M, ∀ p ∈ space N, ∀ i : ℤ, i ≤ I o p ↔ passes M N P Q s r D o p i

theorem TestPair.last (hd : TestPair M N P Q D) (s r : ℕ) : ∃ I, Last M N P Q s r D I := by
  classical
  have h (o : Code M) (p : Code N) : ∃ x : ℤ, o ∈ space M → p ∈ space N →
      ∀ i, i ≤ x ↔ passes M N P Q s r D o p i := by
    by_cases e : o ∈ space M ∧ p ∈ space N
    · obtain ⟨x,hx⟩ := cutoff_exists (s := s) (r := r) P Q hd.empty hd.down o e.1 p e.2
      exact ⟨x,fun _ _ => hx⟩
    exact ⟨0,fun ho hp => (e ⟨ho,hp⟩).elim⟩
  exact ⟨fun o p => (h o p).choose,fun o ho p hp => (h o p).choose_spec ho hp⟩

theorem TestPair.flip (hd : TestPair M N P Q D) :
    TestPair N M Q P (fun Y X => D X Y) :=
  ⟨hd.empty,fun _ _ _ _ h1 h2 => hd.down _ _ _ _ h2 h1,hd.right,hd.left⟩

theorem Last.flip (hi : Last M N P Q s r D I) :
    Last N M Q P r s (fun Y X => D X Y) (fun p o => I o p) := by
  intro p hp o ho i
  rw [hi o ho p hp i,passes,passes,and_left_comm]

theorem Last.tilt (hi : Last M N P Q s r D I) (hd : TestPair M N P Q D)
    (hl : Distinct M P) (hr : 0 < R) (p : Code N) (hp : p ∈ space N) :
    Tilt M P R (fun o => R^(I o p)) := by
  let E (i : ℤ) (X : Finset (Fin n)) := ask r i ≤ N ∧ D X (pref N Q p (ask r i))
  apply conditional (s := s) (I := fun o => I o p) hl hr E
  · intro i j hij X Y h he
    have e : ask r i ≤ ask r j := by unfold ask;omega
    exact ⟨e.trans he.1,hd.down _ _ _ _ h (pref_mono p hp e he.1) he.2⟩
  · intro i a b hab hb X ha hx he
    exact ⟨he.1,hd.left _ a b hab hb X ha hx he.2⟩
  · exact fun o ho => hi o ho p hp

end CrossUniform.Orders
