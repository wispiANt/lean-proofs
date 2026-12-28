module

public import Target
public import Balance
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open Finset
namespace AllColours

def Split (r : ℕ) (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
    ∀ (X : Type) [Fintype X] [DecidableEq X] (H : Finset (Finset X)),
    M ≤ H.card → (∀ e ∈ H, e.card = r) →
    ∃ A : Finset X,
      ((H.filter (· ⊆ A)).card : ℝ) ≤ (a^r + ε) * H.card ∧
      ((H.filter (· ⊆ Aᶜ)).card : ℝ) ≤ (b^r + ε) * H.card

theorem one (r : ℕ) : Colour r 1 := by
  intro ε hε
  refine ⟨0, fun X _ _ E _ _ => ⟨fun _ => 0, fun j => ?_⟩⟩
  rw [Nat.cast_one, one_pow, div_one]
  exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (le_add_of_nonneg_right (by positivity))

/-- A child may be below its own threshold even for arbitrarily large parents. -/
theorem child {r k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) (ih : Colour r k)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, ∀ (X : Type) [Fintype X] [DecidableEq X] (E : Finset (Finset X))
      (A : Finset X), N ≤ E.card → (∀ e ∈ E, e.card = r) →
      ((E.filter (· ⊆ A)).card : ℝ) ≤ (((k:ℝ)/h)^r + δ) * E.card →
      ∃ χ : X → Fin k, ∀ j : Fin k,
        (((E.filter (· ⊆ A)).filter (fun e => ∀ v ∈ e, χ v = j)).card : ℝ) ≤
          (E.card : ℝ) / (h : ℝ)^r + (2*δ) * E.card := by
  obtain ⟨M,hM⟩ := ih δ hd
  obtain ⟨N,hN⟩ := exists_nat_gt ((M:ℝ)/δ)
  refine ⟨N, ?_⟩
  intro X _ _ E A hn he hs
  let G := E.filter (· ⊆ A)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hp : 0 < (k:ℝ)^r := by positivity
  by_cases hm : M ≤ G.card
  · obtain ⟨χ,hχ⟩ := hM X G hm (fun e m => he e (mem_filter.mp m).1)
    refine ⟨χ, fun j => (hχ j).trans ?_⟩
    have aux : (G.card:ℝ) / (k:ℝ)^r ≤ E.card / (h:ℝ)^r + δ * E.card := by
      apply (div_le_iff₀ hp).mpr
      rw [div_pow, add_mul] at hs
      have ht := mul_le_mul_of_nonneg_left (one_le_pow₀ hk' (n := r))
        (show 0 ≤ δ * E.card by positivity)
      apply hs.trans
      rw [add_mul, show (k:ℝ)^r / (h:ℝ)^r * E.card = E.card / (h:ℝ)^r * (k:ℝ)^r by ring]
      exact add_le_add le_rfl (by simpa using ht)
    have hg : (G.card:ℝ) ≤ E.card := Nat.cast_le.mpr (card_filter_le _ _)
    linarith only [aux,mul_le_mul_of_nonneg_left hg hd.le]
  · refine ⟨fun _ => ⟨0,hk⟩, fun j => ?_⟩
    have hb := (div_le_iff₀ hd).mp (hN.le.trans (Nat.cast_le.mpr hn))
    apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
    have hg : (G.card:ℝ) ≤ M := Nat.cast_le.mpr (le_of_not_ge hm)
    change (G.card:ℝ) ≤ _
    linarith only [hg,hb,show 0 ≤ (E.card:ℝ)/(h:ℝ)^r by positivity,
      show 0 ≤ δ * E.card by positivity]

theorem join {r u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hs : Split r ((u:ℝ)/↑(u+v)) ((v:ℝ)/↑(u+v)))
    (left : Colour r u) (right : Colour r v) : Colour r (u+v) := by
  intro ε he
  have hd : 0 < ε/2 := by positivity
  obtain ⟨M,hM⟩ := hs _ hd
  obtain ⟨L,hL⟩ := child hu (show 1 ≤ u+v by omega) left hd
  obtain ⟨R,hR⟩ := child hv (show 1 ≤ u+v by omega) right hd
  refine ⟨M+L+R, ?_⟩
  intro X _ _ E hm hr
  obtain ⟨A,ha,hb⟩ := hM X E (by omega) hr
  obtain ⟨f,hf⟩ := hL X E A (by omega) hr ha
  obtain ⟨g,hg⟩ := hR X E Aᶜ (by omega) hr hb
  rw [show 2*(ε/2) = ε by ring] at hf hg
  let c : X → Fin u ⊕ Fin v := fun i => if i ∈ A then Sum.inl (f i) else Sum.inr (g i)
  refine ⟨fun i => finSumFinEquiv (c i), fun j => ?_⟩
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
  cases i with
  | inl l =>
    apply le_trans _ (hf l)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro e m
    obtain ⟨m,h⟩ := mem_filter.mp m
    have aux (x) (hx : x ∈ e) : x ∈ A ∧ f x = l := by
      have t := finSumFinEquiv.injective (h x hx)
      by_cases ha : x ∈ A <;> simp [c,ha] at t ⊢; assumption
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨m,fun x hx => (aux x hx).1⟩,fun x hx => (aux x hx).2⟩
  | inr l =>
    apply le_trans _ (hg l)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro e m
    obtain ⟨m,h⟩ := mem_filter.mp m
    have aux (x) (hx : x ∈ e) : x ∈ Aᶜ ∧ g x = l := by
      have t := finSumFinEquiv.injective (h x hx)
      by_cases ha : x ∈ A <;> simp [c,ha] at t ⊢; assumption
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨m,fun x hx => (aux x hx).1⟩,fun x hx => (aux x hx).2⟩

def Unequal (r : ℕ) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → a+b = 1 → 4/3 ≤ a/b → a/b ≤ 2 → Split r a b

theorem recurse {r : ℕ} (eq : TwoColours.Balanced r) (un : Unequal r)
    (h : ℕ) (hh : 1 ≤ h) : Colour r h := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases h1 : h = 1
    · subst h
      exact one r
    let v := if h % 2 = 0 then h / 2 else (h+2)/3
    let u := h-v
    have hv : 1 ≤ v := by unfold v; split <;> omega
    have hu : 1 ≤ u := by unfold u v; split <;> omega
    have sum : u+v = h := by omega
    rw [← sum]
    refine join hu hv ?_ (ih u (by omega) hu) (ih v (by omega) hv)
    rw [sum]
    have vp : (0:ℝ) < v := by exact_mod_cast hv
    have up : (0:ℝ) < u := by exact_mod_cast hu
    have hp : (0:ℝ) < h := by exact_mod_cast hh
    have s : (u:ℝ)+v = h := by exact_mod_cast sum
    by_cases even : h % 2 = 0
    · have uv : u = v := by unfold u v; simp [even]; omega
      rw [uv, show (v:ℝ)/h = 1/2 by rw [uv] at s; field_simp; linarith]
      unfold Split
      simpa only [TwoColours.Balanced,div_pow,one_pow] using eq
    · have bounds : 4*v ≤ 3*u ∧ u ≤ 2*v := by
        unfold u v
        simp [even]
        by_cases hh7 : 7 ≤ h
        · omega
        have : h = 3 ∨ h = 5 := by omega
        rcases this with rfl | rfl <;> decide
      have lo : 4*(v:ℝ) ≤ 3*u := by exact_mod_cast bounds.1
      have hi : (u:ℝ) ≤ 2*v := by exact_mod_cast bounds.2
      apply un _ _ (by positivity) (by positivity)
      · rw [← add_div,s,div_self hp.ne']
      · rw [div_div_div_cancel_right₀ hp.ne']
        apply (le_div_iff₀ vp).mpr
        linarith
      · rw [div_div_div_cancel_right₀ hp.ne']
        exact (div_le_iff₀ vp).mpr hi

end AllColours
