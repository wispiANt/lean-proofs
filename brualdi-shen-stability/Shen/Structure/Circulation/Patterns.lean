module

public import Shen.Matching
public import Shen.Structure.Separation.Global
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace BrualdiShen.Crossing
open Finset Staircase
open scoped Classical
variable {r c : ℕ} {A : Board r c}

/-- Four rows on which each pair is separated by exactly two of a,b,f. -/
structure Quad (A : Board r c) (a b f : Fin c) (e₁ e₂ e₃ e₄ : Fin r) : Prop where
  a12 : A e₁ a = A e₂ a
  b12 : A e₁ b ≠ A e₂ b
  f12 : A e₁ f ≠ A e₂ f
  a13 : A e₁ a ≠ A e₃ a
  b13 : A e₁ b = A e₃ b
  f13 : A e₁ f ≠ A e₃ f
  a14 : A e₁ a ≠ A e₄ a
  b14 : A e₁ b ≠ A e₄ b
  f14 : A e₁ f = A e₄ f
  a23 : A e₂ a ≠ A e₃ a
  b23 : A e₂ b ≠ A e₃ b
  a24 : A e₂ a ≠ A e₄ a
  f24 : A e₂ f ≠ A e₄ f
  b34 : A e₃ b ≠ A e₄ b
  f34 : A e₃ f ≠ A e₄ f

theorem Quad.rotate {a b f : Fin c} {e₁ e₂ e₃ e₄ : Fin r} (h : Quad A a b f e₁ e₂ e₃ e₄) :
    Quad A b f a e₁ e₃ e₄ e₂ :=
  ⟨h.b13,h.f13,h.a13,h.b14,h.f14,h.a14,h.b12,h.f12,h.a12,h.b34,h.f34,h.b23.symm,h.a23.symm,
    h.f24.symm,h.a24.symm⟩

/-- Three rows whose pairs are separated by uv, xv and xu. -/
structure Tri (A : Board r c) (x u v : Fin c) (m₁ m₂ m₃ : Fin r) : Prop where
  x12 : A m₁ x = A m₂ x
  u12 : A m₁ u ≠ A m₂ u
  v12 : A m₁ v ≠ A m₂ v
  x13 : A m₁ x ≠ A m₃ x
  v13 : A m₁ v ≠ A m₃ v
  x23 : A m₂ x ≠ A m₃ x
  u23 : A m₂ u ≠ A m₃ u

/-- All four sign pairs of two columns occur on R. -/
def Full (A : Board r c) (x u : Fin c) (R : Finset (Fin r)) : Prop :=
  ∀ z w, IsSign z → IsSign w → ∃ l ∈ R, A l x = z ∧ A l u = w

def pat (A : Board r c) (x y z : Fin c) (u v w : ℤ) : Finset (Fin r) :=
  univ.filter fun i => A i x = u ∧ A i y = v ∧ A i z = w

/-- R meets every pattern of density at least γ/8. -/
def Covers (A : Board r c) (γ : ℝ) (R : Finset (Fin r)) (x y z : Fin c) : Prop :=
  ∀ u v w, IsSign u → IsSign v → IsSign w → γ/8 * r ≤ (pat A x y z u v w).card →
    ∃ l ∈ R, A l x = u ∧ A l y = v ∧ A l z = w

private theorem card_pat (x y z : Fin c) (u v w : ℤ) : ((pat A x y z u v w).card : ℤ) =
    ∑ i, if A i x = u ∧ A i y = v ∧ A i z = w then 1 else 0 := by
  simp [pat]

/-- Balance makes the four differences of opposite patterns equal. -/
theorem balance_pat (h : Balanced A) (x y z : Fin c) :
    let N := fun u v w => ((pat A x y z u v w).card : ℤ)
    N 1 1 1 - N (-1) (-1) (-1) = N 1 (-1) (-1) - N (-1) 1 1 ∧
    N 1 1 1 - N (-1) (-1) (-1) = N (-1) 1 (-1) - N 1 (-1) 1 ∧
    N 1 1 1 - N (-1) (-1) (-1) = N (-1) (-1) 1 - N 1 1 (-1) := by
  have key (p q s : ℤ) : ∑ i, (p * A i x + q * A i y + s * A i z) = 0 := by
    simp only [sum_add_distrib,← mul_sum,h.cols,mul_zero,add_zero]
  have h₁ := key 0 1 1
  have h₂ := key 1 0 1
  have h₃ := key 1 1 0
  dsimp only
  simp only [card_pat]
  refine ⟨?_,?_,?_⟩
  all_goals
    rw [← sub_eq_zero]
    apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
    rw [mul_zero]
  · refine Eq.trans ?_ h₁
    simp only [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases h.signs i x with a|a <;> rcases h.signs i y with b|b <;>
      rcases h.signs i z with d|d <;> simp [a,b,d]
  · refine Eq.trans ?_ h₂
    simp only [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases h.signs i x with a|a <;> rcases h.signs i y with b|b <;>
      rcases h.signs i z with d|d <;> simp [a,b,d]
  · refine Eq.trans ?_ h₃
    simp only [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases h.signs i x with a|a <;> rcases h.signs i y with b|b <;>
      rcases h.signs i z with d|d <;> simp [a,b,d]

theorem card_event (h : Balanced A) (x y z : Fin c) (p : ℤ → ℤ → ℤ → Prop) :
    ((univ.filter fun i => p (A i x) (A i y) (A i z)).card : ℤ) =
      (if p 1 1 1 then ((pat A x y z 1 1 1).card : ℤ) else 0) +
      (if p 1 1 (-1) then ((pat A x y z 1 1 (-1)).card : ℤ) else 0) +
      (if p 1 (-1) 1 then ((pat A x y z 1 (-1) 1).card : ℤ) else 0) +
      (if p 1 (-1) (-1) then ((pat A x y z 1 (-1) (-1)).card : ℤ) else 0) +
      (if p (-1) 1 1 then ((pat A x y z (-1) 1 1).card : ℤ) else 0) +
      (if p (-1) 1 (-1) then ((pat A x y z (-1) 1 (-1)).card : ℤ) else 0) +
      (if p (-1) (-1) 1 then ((pat A x y z (-1) (-1) 1).card : ℤ) else 0) +
      (if p (-1) (-1) (-1) then ((pat A x y z (-1) (-1) (-1)).card : ℤ) else 0) := by
  have e (q : Prop) (n : ℤ) : (if q then n else 0) = (if q then 1 else 0) * n := by
    split <;> simp
  simp only [e _ ((pat A x y z _ _ _).card : ℤ)]
  simp only [card_pat,mul_sum,← sum_add_distrib,card_filter,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero]
  refine sum_congr rfl fun i _ => ?_
  rcases h.signs i x with a|a <;> rcases h.signs i y with b|b <;>
    rcases h.signs i z with d|d <;> simp [a,b,d]

/-- One of the two opposite tetrahedra occurs with all four vertices. -/
theorem exists_quad (h : Balanced A) {γ : ℝ} (hg : 0 ≤ γ) {a b f : Fin c} {R : Finset (Fin r)}
    (hr : robust A γ a b f) (hc : Covers A γ R a b f) :
    ∃ e₁ ∈ R, ∃ e₂ ∈ R, ∃ e₃ ∈ R, ∃ e₄ ∈ R, Quad A a b f e₁ e₂ e₃ e₄ := by
  have one : IsSign 1 := .inl rfl
  have neg : IsSign (-1) := .inr rfl
  have e (u v : ℤ) := card_event h a b f fun p q s => p*q = u ∧ p*s = v
  have m (u v) (hu : IsSign u) (hv : IsSign v) := hr u v hu hv
  simp only [fiber,Fintype.card_fin] at m
  have h1 := m 1 1 one one
  have h2 := m 1 (-1) one neg
  have h3 := m (-1) 1 neg one
  have h4 := m (-1) (-1) neg neg
  have e1 := e 1 1
  have e2 := e 1 (-1)
  have e3 := e (-1) 1
  have e4 := e (-1) (-1)
  norm_num at e1 e2 e3 e4
  obtain ⟨b1,b2,b3⟩ := balance_pat h a b f
  dsimp only at b1 b2 b3
  replace e1 := congrArg (Int.cast : ℤ → ℝ) e1
  replace e2 := congrArg (Int.cast : ℤ → ℝ) e2
  replace e3 := congrArg (Int.cast : ℤ → ℝ) e3
  replace e4 := congrArg (Int.cast : ℤ → ℝ) e4
  replace b1 := congrArg (Int.cast : ℤ → ℝ) b1
  replace b2 := congrArg (Int.cast : ℤ → ℝ) b2
  replace b3 := congrArg (Int.cast : ℤ → ℝ) b3
  push_cast at e1 e2 e3 e4 b1 b2 b3
  replace h1 := h1.trans_eq (Eq.trans (by congr!) e1)
  replace h2 := h2.trans_eq (Eq.trans (by congr!) e2)
  replace h3 := h3.trans_eq (Eq.trans (by congr!) e3)
  replace h4 := h4.trans_eq (Eq.trans (by congr!) e4)
  have hz : 0 ≤ γ * r := mul_nonneg hg (Nat.cast_nonneg _)
  rcases le_total ((pat A a b f (-1) (-1) (-1)).card : ℝ) (pat A a b f 1 1 1).card with t|t
  · obtain ⟨p1,q1,a1,b1,c1⟩ := hc 1 1 1 one one one (by linarith)
    obtain ⟨p2,q2,a2,b2,c2⟩ := hc 1 (-1) (-1) one neg neg (by linarith)
    obtain ⟨p3,q3,a3,b3,c3⟩ := hc (-1) 1 (-1) neg one neg (by linarith)
    obtain ⟨p4,q4,a4,b4,c4⟩ := hc (-1) (-1) 1 neg neg one (by linarith)
    refine ⟨p1,q1,p2,q2,p3,q3,p4,q4,?_⟩
    constructor <;> simp [*]
  · obtain ⟨p1,q1,a1,b1,c1⟩ := hc (-1) (-1) (-1) neg neg neg (by linarith)
    obtain ⟨p2,q2,a2,b2,c2⟩ := hc (-1) 1 1 neg one one (by linarith)
    obtain ⟨p3,q3,a3,b3,c3⟩ := hc 1 (-1) 1 one neg one (by linarith)
    obtain ⟨p4,q4,a4,b4,c4⟩ := hc 1 1 (-1) one one neg (by linarith)
    refine ⟨p1,q1,p2,q2,p3,q3,p4,q4,?_⟩
    constructor <;> simp [*]

/-- The parity classes of x,u both have density at least γ. -/
def Sep (A : Board r c) (γ : ℝ) (x u : Fin c) : Prop :=
  γ * r ≤ (univ.filter fun i => A i x = A i u).card ∧
  γ * r ≤ (univ.filter fun i => A i x ≠ A i u).card

theorem Sep.full (h : Balanced A) {γ : ℝ} {x u v : Fin c} {R : Finset (Fin r)}
    (hs : Sep A γ x u) (hc : Covers A γ R x u v) : Full A x u R := by
  have one : IsSign 1 := .inl rfl
  have neg : IsSign (-1) := .inr rfl
  obtain ⟨h1,h2⟩ := hs
  have e1 := card_event h x u v fun p q _ => p = q
  have e2 := card_event h x u v fun p q _ => p ≠ q
  norm_num at e1 e2
  obtain ⟨b1,b2,b3⟩ := balance_pat h x u v
  dsimp only at b1 b2 b3
  replace e1 := congrArg (Int.cast : ℤ → ℝ) e1
  replace e2 := congrArg (Int.cast : ℤ → ℝ) e2
  replace b1 := congrArg (Int.cast : ℤ → ℝ) b1
  replace b2 := congrArg (Int.cast : ℤ → ℝ) b2
  replace b3 := congrArg (Int.cast : ℤ → ℝ) b3
  push_cast at e1 e2 b1 b2 b3
  replace h1 := h1.trans_eq (Eq.trans (by congr!) e1)
  replace h2 := h2.trans_eq (Eq.trans (by congr!) e2)
  have two (z w : ℤ) (hz : IsSign z) (hw : IsSign w)
      (hb : γ/8*r ≤ (pat A x u v z w 1).card ∨ γ/8*r ≤ (pat A x u v z w (-1)).card) :
      ∃ l ∈ R, A l x = z ∧ A l u = w := by
    rcases hb with hb|hb
    · obtain ⟨l,hl,a,b,_⟩ := hc z w 1 hz hw one hb
      exact ⟨l,hl,a,b⟩
    · obtain ⟨l,hl,a,b,_⟩ := hc z w (-1) hz hw neg hb
      exact ⟨l,hl,a,b⟩
  rintro z w (rfl|rfl) (rfl|rfl)
  all_goals
    apply two
    any_goals assumption
    by_contra! hn
    linarith [hn.1,hn.2]

theorem Sep.tri (h : Balanced A) {γ : ℝ} (hg : 0 ≤ γ) {x u v : Fin c} {R : Finset (Fin r)}
    (hu : Sep A γ x u) (hv : Sep A γ x v) (huv : Sep A γ u v)
    (hc : Covers A γ R x u v) : ∃ m₁ ∈ R, ∃ m₂ ∈ R, ∃ m₃ ∈ R, Tri A x u v m₁ m₂ m₃ := by
  have one : IsSign 1 := .inl rfl
  have neg : IsSign (-1) := .inr rfl
  obtain ⟨h1,h2⟩ := hu
  obtain ⟨h3,h4⟩ := hv
  obtain ⟨h5,h6⟩ := huv
  have e1 := card_event h x u v fun p q _ => p = q
  have e2 := card_event h x u v fun p q _ => ¬p = q
  have e3 := card_event h x u v fun p _ q => p = q
  have e4 := card_event h x u v fun p _ q => ¬p = q
  have e5 := card_event h x u v fun _ p q => p = q
  have e6 := card_event h x u v fun _ p q => ¬p = q
  norm_num at e1 e2 e3 e4 e5 e6
  obtain ⟨b1,b2,b3⟩ := balance_pat h x u v
  dsimp only at b1 b2 b3
  replace e1 := congrArg (Int.cast : ℤ → ℝ) e1
  replace e2 := congrArg (Int.cast : ℤ → ℝ) e2
  replace e3 := congrArg (Int.cast : ℤ → ℝ) e3
  replace e4 := congrArg (Int.cast : ℤ → ℝ) e4
  replace e5 := congrArg (Int.cast : ℤ → ℝ) e5
  replace e6 := congrArg (Int.cast : ℤ → ℝ) e6
  replace b1 := congrArg (Int.cast : ℤ → ℝ) b1
  replace b2 := congrArg (Int.cast : ℤ → ℝ) b2
  replace b3 := congrArg (Int.cast : ℤ → ℝ) b3
  push_cast at e1 e2 e3 e4 e5 e6 b1 b2 b3
  replace h1 := h1.trans_eq (Eq.trans (by congr!) e1)
  replace h2 := h2.trans_eq (Eq.trans (by congr!) e2)
  replace h3 := h3.trans_eq (Eq.trans (by congr!) e3)
  replace h4 := h4.trans_eq (Eq.trans (by congr!) e4)
  replace h5 := h5.trans_eq (Eq.trans (by congr!) e5)
  replace h6 := h6.trans_eq (Eq.trans (by congr!) e6)
  have hz : 0 ≤ γ * r := mul_nonneg hg (Nat.cast_nonneg _)
  -- either sign of the tetrahedron, with at most one vertex missing
  have pick (z : ℤ) (hs : IsSign z)
      (k1 : γ/8*r ≤ (pat A x u v z z z).card ∨ (γ/8*r ≤ (pat A x u v z (-z) (-z)).card ∧
        γ/8*r ≤ (pat A x u v (-z) z (-z)).card ∧ γ/8*r ≤ (pat A x u v (-z) (-z) z).card))
      (k2 : γ/8*r ≤ (pat A x u v z (-z) (-z)).card ∨ (γ/8*r ≤ (pat A x u v z z z).card ∧
        γ/8*r ≤ (pat A x u v (-z) z (-z)).card ∧ γ/8*r ≤ (pat A x u v (-z) (-z) z).card))
      (k3 : γ/8*r ≤ (pat A x u v (-z) z (-z)).card ∨ (γ/8*r ≤ (pat A x u v z z z).card ∧
        γ/8*r ≤ (pat A x u v z (-z) (-z)).card ∧ γ/8*r ≤ (pat A x u v (-z) (-z) z).card))
      (k4 : γ/8*r ≤ (pat A x u v (-z) (-z) z).card ∨ (γ/8*r ≤ (pat A x u v z z z).card ∧
        γ/8*r ≤ (pat A x u v z (-z) (-z)).card ∧ γ/8*r ≤ (pat A x u v (-z) z (-z)).card)) :
      ∃ m₁ ∈ R, ∃ m₂ ∈ R, ∃ m₃ ∈ R, Tri A x u v m₁ m₂ m₃ := by
    have hn : z ≠ -z := IsSign.ne_neg hs
    have hs' : IsSign (-z) := by unfold IsSign at *; omega
    have E1 := hc z z z hs hs hs
    have E2 := hc z (-z) (-z) hs hs' hs'
    have E3 := hc (-z) z (-z) hs' hs hs'
    have E4 := hc (-z) (-z) z hs' hs' hs
    by_cases w4 : γ/8*r ≤ (pat A x u v (-z) (-z) z).card
    · by_cases w1 : γ/8*r ≤ (pat A x u v z z z).card
      · by_cases w2 : γ/8*r ≤ (pat A x u v z (-z) (-z)).card
        · obtain ⟨p,hp,a1,a2,a3⟩ := E2 w2
          obtain ⟨q,hq,a4,a5,a6⟩ := E1 w1
          obtain ⟨s,hs,a7,a8,a9⟩ := E4 w4
          refine ⟨p,hp,q,hq,s,hs,?_⟩
          constructor <;> simp [a1,a2,a3,a4,a5,a6,a7,a8,a9,hn,hn.symm]
        · obtain ⟨_,w3,_⟩ := k2.resolve_left w2
          obtain ⟨p,hp,a1,a2,a3⟩ := E3 w3
          obtain ⟨q,hq,a4,a5,a6⟩ := E4 w4
          obtain ⟨s,hs,a7,a8,a9⟩ := E1 w1
          refine ⟨p,hp,q,hq,s,hs,?_⟩
          constructor <;> simp [a1,a2,a3,a4,a5,a6,a7,a8,a9,hn,hn.symm]
      · obtain ⟨w2,w3,_⟩ := k1.resolve_left w1
        obtain ⟨p,hp,a1,a2,a3⟩ := E4 w4
        obtain ⟨q,hq,a4,a5,a6⟩ := E3 w3
        obtain ⟨s,hs,a7,a8,a9⟩ := E2 w2
        refine ⟨p,hp,q,hq,s,hs,?_⟩
        constructor <;> simp [a1,a2,a3,a4,a5,a6,a7,a8,a9,hn,hn.symm]
    · obtain ⟨w1,w2,w3⟩ := k4.resolve_left w4
      obtain ⟨p,hp,a1,a2,a3⟩ := E1 w1
      obtain ⟨q,hq,a4,a5,a6⟩ := E2 w2
      obtain ⟨s,hs,a7,a8,a9⟩ := E3 w3
      refine ⟨p,hp,q,hq,s,hs,?_⟩
      constructor <;> simp [a1,a2,a3,a4,a5,a6,a7,a8,a9,hn,hn.symm]
  rcases le_total ((pat A x u v (-1) (-1) (-1)).card : ℝ) (pat A x u v 1 1 1).card with t|t
  · apply pick 1 one <;>
    · by_contra! hn
      obtain ⟨n1,n2⟩ := hn
      have := n2 (by linarith) (by linarith)
      linarith
  · apply pick (-1) neg <;>
    · simp only [neg_neg]
      by_contra! hn
      obtain ⟨n1,n2⟩ := hn
      have := n2 (by linarith) (by linarith)
      linarith

theorem Sep.symm {γ : ℝ} {x u : Fin c} (h : Sep A γ x u) : Sep A γ u x := by
  unfold Sep at *
  simpa only [eq_comm,ne_comm] using h

private theorem agree_of_mul {p q : ℤ} (hp : IsSign p) (hq : IsSign q) :
    (p * q = 1 ↔ p = q) ∧ (p * q = -1 ↔ p ≠ q) := by
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> norm_num

set_option maxHeartbeats 1000000 in
/-- Each parity of a robust pair has density at least 2γ. -/
theorem robust_pairs (hs : ∀ i x, IsSign (A i x)) {γ : ℝ} {a b f : Fin c}
    (hr : robust A γ a b f) :
    Sep A (2*γ) a b ∧ Sep A (2*γ) b f ∧ Sep A (2*γ) f a := by
  have one : IsSign 1 := .inl rfl
  have neg : IsSign (-1) := .inr rfl
  have m (u v) (hu : IsSign u) (hv : IsSign v) := hr u v hu hv
  simp only [Fintype.card_fin] at m
  have join (s t : Finset (Fin r)) (E : Fin r → Prop) [DecidablePred E] (hd : Disjoint s t)
      (h1 : ∀ i ∈ s, E i) (h2 : ∀ i ∈ t, E i) (g1 : γ * r ≤ s.card) (g2 : γ * r ≤ t.card) :
      2*γ*r ≤ (univ.filter E).card := by
    have := card_le_card (s := s ∪ t) (t := univ.filter E) (by
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · exact mem_filter.mpr ⟨mem_univ _,h1 i hi⟩
      · exact mem_filter.mpr ⟨mem_univ _,h2 i hi⟩)
    rw [card_union_of_disjoint hd] at this
    have h : (s.card:ℝ) + t.card ≤ (univ.filter E).card := by exact_mod_cast this
    linarith
  have h1 := m 1 1 one one
  have h2 := m 1 (-1) one neg
  have h3 := m (-1) 1 neg one
  have h4 := m (-1) (-1) neg neg
  have dis (u v u' v' : ℤ) (h : ¬(u = u' ∧ v = v')) :
      Disjoint (fiber A a b f u v) (fiber A a b f u' v') := by
    rw [disjoint_left]
    intro i hi hj
    simp only [fiber,mem_filter,mem_univ,true_and] at hi hj
    exact h ⟨hi.1.symm.trans hj.1,hi.2.symm.trans hj.2⟩
  refine ⟨⟨join _ _ _ (dis 1 1 1 (-1) (by norm_num)) ?_ ?_ h1 h2,
      join _ _ _ (dis (-1) 1 (-1) (-1) (by norm_num)) ?_ ?_ h3 h4⟩,
    ⟨join _ _ _ (dis 1 1 (-1) (-1) (by norm_num)) ?_ ?_ h1 h4,
      join _ _ _ (dis 1 (-1) (-1) 1 (by norm_num)) ?_ ?_ h2 h3⟩,
    ⟨join _ _ _ (dis 1 1 (-1) 1 (by norm_num)) ?_ ?_ h1 h3,
      join _ _ _ (dis 1 (-1) (-1) (-1) (by norm_num)) ?_ ?_ h2 h4⟩⟩
  all_goals
    intro i hi
    simp only [fiber,mem_filter,mem_univ,true_and] at hi
    revert hi
    rcases hs i a with p|p <;> rcases hs i b with q|q <;> rcases hs i f with s|s <;>
      simp [p,q,s]

/-- A column cannot be close, up to sign, to both columns of such a pair. -/
theorem sep_or (hs : ∀ i x, IsSign (A i x)) {γ : ℝ} {a b : Fin c} (h : Sep A (2*γ) a b)
    (x : Fin c) : Sep A γ x a ∨ Sep A γ x b := by
  obtain ⟨h1,h2⟩ := h
  have cover (E F G : Fin r → Prop) [DecidablePred E] [DecidablePred F]
      [DecidablePred G] (hc : ∀ i, E i → F i ∨ G i) :
      ((univ.filter E).card : ℝ) ≤ (univ.filter F).card + (univ.filter G).card := by
    have := (card_le_card (s := univ.filter E) (t := univ.filter F ∪ univ.filter G) (by
      intro i hi
      simpa using hc i (mem_filter.mp hi).2)).trans (card_union_le _ _)
    exact_mod_cast this
  have two (i) : A i x = A i a ∨ A i x = A i b ∨ A i a = A i b := by
    rcases hs i x with p|p <;> rcases hs i a with q|q <;> rcases hs i b with s|s <;>
      simp [p,q,s]
  have c1 := cover (fun i => A i a = A i b) (fun i => A i x = A i a) (fun i => A i x ≠ A i b)
    (fun i h => by rw [h]; exact em _)
  have c2 := cover (fun i => A i a = A i b) (fun i => A i x ≠ A i a) (fun i => A i x = A i b)
    (fun i h => by rw [h]; exact (em _).symm)
  have c3 := cover (fun i => A i a ≠ A i b) (fun i => A i x = A i a) (fun i => A i x = A i b)
    (fun i h => by have := two i; tauto)
  have c4 := cover (fun i => A i a ≠ A i b) (fun i => A i x ≠ A i a) (fun i => A i x ≠ A i b)
    (fun i h => by
      by_contra hn
      push Not at hn
      exact h (hn.1.symm.trans hn.2))
  by_contra hn
  unfold Sep at hn
  push Not at hn
  obtain ⟨n1,n2⟩ := hn
  by_cases u : γ * r ≤ (univ.filter fun i => A i x = A i a).card <;>
    by_cases v : γ * r ≤ (univ.filter fun i => A i x = A i b).card
  · linarith [n1 u,n2 v]
  · linarith [n1 u]
  · linarith [n2 v]
  · linarith

theorem Sep.mono {γ δ : ℝ} (hd : δ ≤ γ) {a b : Fin c} (h : Sep A γ a b) : Sep A δ a b :=
  ⟨(mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)).trans h.1,
    (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)).trans h.2⟩

/-- Every column x is separated from two of the three reference columns,
listed in cyclic order. -/
theorem robust_sep (hs : ∀ i x, IsSign (A i x)) {γ : ℝ} (hg : 0 ≤ γ) {a b f : Fin c}
    (hr : robust A γ a b f) (x : Fin c) :
    ∃ p : Fin c × Fin c, (p = (a,b) ∨ p = (b,f) ∨ p = (f,a)) ∧
      Sep A γ x p.1 ∧ Sep A γ x p.2 ∧ Sep A γ p.1 p.2 := by
  obtain ⟨h1,h2,h3⟩ := robust_pairs hs hr
  have le : γ ≤ 2*γ := by linarith
  by_cases a1 : Sep A γ x a
  · by_cases b1 : Sep A γ x b
    · exact ⟨(a,b),.inl rfl,a1,b1,h1.mono le⟩
    · exact ⟨(f,a),.inr (.inr rfl),(sep_or hs h2 x).resolve_left b1,a1,h3.mono le⟩
  · exact ⟨(b,f),.inr (.inl rfl),(sep_or hs h1 x).resolve_left a1,
      (sep_or hs h3 x).resolve_right a1,h2.mono le⟩

theorem Quad.full {R : Finset (Fin r)} (hs : ∀ i x, IsSign (A i x)) {a b f : Fin c} {e₁ e₂ e₃ e₄ : Fin r}
    (q : Quad A a b f e₁ e₂ e₃ e₄) (h1 : e₁ ∈ R) (h2 : e₂ ∈ R) (h3 : e₃ ∈ R) (h4 : e₄ ∈ R) :
    Full A a b R := by
  intro z w hz hw
  have o1 := q.a12
  have o2 := q.b12
  have o3 := q.a13
  have o4 := q.b13
  have o5 := q.a14
  have o6 := q.b14
  by_cases p : A e₁ a = z <;> by_cases p' : A e₁ b = w
  · exact ⟨e₁,h1,p,p'⟩
  · refine ⟨e₂,h2,o1.symm.trans p,?_⟩
    have := hs e₁ b; have := hs e₂ b; unfold IsSign at *; omega
  · refine ⟨e₃,h3,?_,o4.symm.trans p'⟩
    have := hs e₁ a; have := hs e₃ a; unfold IsSign at *; omega
  · refine ⟨e₄,h4,?_,?_⟩
    · have := hs e₁ a; have := hs e₄ a; unfold IsSign at *; omega
    · have := hs e₁ b; have := hs e₄ b; unfold IsSign at *; omega

end BrualdiShen.Crossing
