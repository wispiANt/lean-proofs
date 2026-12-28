module

public import Joined.WindowHomogeneous.CapStep
public import Joined.WindowHomogeneous.ChildTails
public import Joined.WindowHomogeneous.ParentTail
public import Joined.WindowMerge.NormalizedWindow

@[expose] public section

/-! The parameters of a merge of groups of `a` and `b` rows, `m = a+b ≤ .6r`. The rate is
`md/40`, a group of `n` rows has `⌊nd/5⌋` pairs in the shared reservoir. -/

open MeasureTheory
open scoped BigOperators
namespace WindowHomogeneous
open WindowMerge
noncomputable section

def pairsOf (d n : ℕ) : ℕ := n*d/5

def nodeRate (d n : ℕ) : ℝ := 1/40*n*d

/-- Sizes of the two groups. -/
structure Geo (N d a b : ℕ) : Prop where
  d_large : 200 ≤ d
  a_pos : 0 < a
  b_pos : 0 < b
  ab : a ≤ b+1
  ba : b ≤ a+1
  size : 5*((a+b)*d) ≤ 3*N

abbrev InRest (d n : ℕ) := Fin (n*d-pairsOf d n)
abbrev OutRest (N d n : ℕ) := Fin (N-n*d-pairsOf d n)
abbrev FarRest (N d a b : ℕ) := Fin (N-(a*d+b*d)-(pairsOf d a+pairsOf d b))

theorem pairsOf_mul (d n : ℕ) : 5*pairsOf d n ≤ n*d ∧ n*d < 5*pairsOf d n+5 := by
  unfold pairsOf; omega

theorem nodeRate_floor (d n : ℕ) : ⌊nodeRate d n+nodeRate d n⌋₊ = n*d/20 := by
  have : nodeRate d n+nodeRate d n = ((n*d:ℕ):ℝ)/((20:ℕ):ℝ) := by
    unfold nodeRate; push_cast; ring
  rw [this]
  have h₁ := Nat.div_add_mod (n*d) 20
  have h₂ := Nat.mod_lt (n*d) (show 0 < 20 by norm_num)
  refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_,?_⟩
  · rw [le_div_iff₀ (by norm_num)]; norm_cast; omega
  · rw [div_lt_iff₀ (by norm_num)]; norm_cast; omega

variable {N d a b : ℕ}

theorem Geo.swap (h : Geo N d a b) : Geo N d b a :=
  ⟨h.d_large,h.b_pos,h.a_pos,h.ba,h.ab,by rw [Nat.add_comm b a]; exact h.size⟩

theorem Geo.facts (h : Geo N d a b) : 200 ≤ a*d ∧ 200 ≤ b*d ∧ (a+b)*d = a*d+b*d ∧
    a*d ≤ 2*(b*d) ∧ b*d ≤ 2*(a*d) ∧ 5*(a*d+b*d) ≤ 3*N := by
  have h₁ := h.d_large
  have h₂ := h.a_pos
  have h₃ := h.b_pos
  have h₄ := h.ab
  have h₅ := h.ba
  have h₆ := h.size
  have e : (a+b)*d = a*d+b*d := by ring
  refine ⟨?_,?_,e,?_,?_,by rwa [e] at h₆⟩
  · nlinarith
  · nlinarith
  · calc a*d ≤ (2*b)*d := Nat.mul_le_mul_right d (by omega)
      _ = _ := by ring
  · calc b*d ≤ (2*a)*d := Nat.mul_le_mul_right d (by omega)
      _ = _ := by ring

/-- The number of pairs of the parent fits in each child. -/
theorem Geo.floor_lt (h : Geo N d a b) :
    ⌊nodeRate d (a+b)+nodeRate d (a+b)⌋₊ < pairsOf d a := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.facts
  rw [nodeRate_floor,h₃]; unfold pairsOf; omega

theorem Geo.floor_lt' (h : Geo N d a b) :
    ⌊nodeRate d (a+b)+nodeRate d (a+b)⌋₊ < pairsOf d b := by
  rw [Nat.add_comm a b]; exact h.swap.floor_lt

theorem Geo.order (h : Geo N d a b) : Nonempty (SeparatePoolOrder (pairsOf d a) (pairsOf d b)
    (InRest d a) (InRest d b) (Fin 0) (Fin 0) (FarRest N d a b) (Fin N)) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.facts
  have h₇ := pairsOf_mul d a
  have h₈ := pairsOf_mul d b
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp only [Fintype.card_sum,Fintype.card_fin,PoolPositions]
  omega

/-- Reference positions of the triples. -/
def slotA (K : ℕ) (I : Type*) [NeZero K] (i : ℕ) : Fin K ⊕ I := .inl (Fin.ofNat K i)

theorem slotA_injOn {K : ℕ} {I : Type*} [NeZero K] {n : ℕ} (h : n ≤ K) :
    Set.InjOn (slotA K I) (Finset.range n : Set ℕ) := by
  intro x hx y hy hxy
  have h₁ := Finset.mem_range.mp hx
  have h₂ := Finset.mem_range.mp hy
  have h₃ := congrArg Fin.val (Sum.inl_injective hxy)
  simp only [Fin.ofNat] at h₃
  rwa [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h₃

theorem Geo.cards (h : Geo N d a b) :
    Fintype.card (Fin (pairsOf d (a+b)) ⊕ InRest d (a+b)) = Fintype.card
      ((Fin (pairsOf d a) ⊕ InRest d a) ⊕ (Fin (pairsOf d b) ⊕ InRest d b)) ∧
    Fintype.card (Fin (pairsOf d (a+b)) ⊕ OutRest N d (a+b)) = Fintype.card
      (ReservoirOutside (pairsOf d a) (pairsOf d b) (Fin 0) (Fin 0) (FarRest N d a b)) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.facts
  have h₇ := pairsOf_mul d a
  have h₈ := pairsOf_mul d b
  have h₉ := pairsOf_mul d (a+b)
  rw [h₃] at h₉
  simp only [Fintype.card_sum,Fintype.card_fin,h₃]
  omega

theorem Geo.child_cards (h : Geo N d a b) {K : ℕ} {I O : Type*} [Fintype I] [Fintype O]
    (hI : K+Fintype.card I = a*d) (hO : K+Fintype.card O = N-a*d) :
    Fintype.card (Fin K ⊕ I) = Fintype.card (Fin (pairsOf d a) ⊕ InRest d a) ∧
    Fintype.card (Fin K ⊕ O) = Fintype.card ((Fin (pairsOf d b) ⊕ InRest d b) ⊕
      ReservoirOutside (pairsOf d a) (pairsOf d b) (Fin 0) (Fin 0) (FarRest N d a b)) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.facts
  have h₇ := pairsOf_mul d a
  have h₈ := pairsOf_mul d b
  simp only [Fintype.card_sum,Fintype.card_fin]
  omega

theorem Geo.child_cards' (h : Geo N d a b) {K : ℕ} {I O : Type*} [Fintype I] [Fintype O]
    (hI : K+Fintype.card I = b*d) (hO : K+Fintype.card O = N-b*d) :
    Fintype.card (Fin K ⊕ I) = Fintype.card (Fin (pairsOf d b) ⊕ InRest d b) ∧
    Fintype.card (Fin K ⊕ O) = Fintype.card ((Fin (pairsOf d a) ⊕ InRest d a) ⊕
      ReservoirOutside (pairsOf d a) (pairsOf d b) (Fin 0) (Fin 0) (FarRest N d a b)) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.facts
  have h₇ := pairsOf_mul d a
  have h₈ := pairsOf_mul d b
  simp only [Fintype.card_sum,Fintype.card_fin]
  omega

end
end WindowHomogeneous
