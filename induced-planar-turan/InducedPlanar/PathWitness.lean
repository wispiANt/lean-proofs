module

public import InducedPlanar.Coverage
public import Mathlib.Tactic.FinCases

@[expose] public section

open SimpleGraph Replay

namespace PlanarTuran

private lemma bit_pow (a : Nat) : bit a = 2^a := by simp [bit,Nat.shiftLeft_eq]

private theorem peel {s t i : Nat} (hle : s ≤ t) (h : s ||| bit i = t + bit i) :
    s = t ∧ s.testBit i = false := by
  have e : s = t := by
    have : s ||| bit i ≤ s + bit i := Nat.or_le_add
    omega
  subst t
  have ht := congrArg (fun v => v.testBit i) h
  simp only [bit_pow, Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true] at ht
  rw [Nat.add_comm,Nat.testBit_two_pow_add_eq] at ht
  exact ⟨rfl,by simpa using ht⟩

private theorem pair {a b : Nat} (h : a ≠ b) : bit a + bit b = bit a ||| bit b := by
  rw [bit_pow,bit_pow]
  rcases lt_or_gt_of_ne h with ha|ha
  · exact (Nat.or_two_pow_eq_add_of_lt (Nat.pow_lt_pow_right (by decide) ha)).symm
  · rw [Nat.add_comm,Nat.or_comm]
    exact (Nat.or_two_pow_eq_add_of_lt (Nat.pow_lt_pow_right (by decide) ha)).symm

set_option maxHeartbeats 2000000 in
private theorem six {V : Type} {G : SimpleGraph V} {n g : Nat}
    (hr : Represents G n g) (a b c d e f : Nat)
    (m : Nat) (hm : m = bit a ||| bit b ||| bit c ||| bit d ||| bit e ||| bit f)
    (hlt : m < bit n) (heq : m = bit a + bit b + bit c + bit d + bit e + bit f)
    (ha : row g a &&& m = bit b) (hb : row g b &&& m = bit a + bit c)
    (hc : row g c &&& m = bit b + bit d) (hd : row g d &&& m = bit c + bit e)
    (he : row g e &&& m = bit d + bit f) (hf : row g f &&& m = bit e) :
    pathGraph 6 ⊴ G := by
  have aux {s t : Nat} (h : s ≤ t) (u : Nat) : s ||| u ≤ t + u :=
    Nat.or_le_add.trans (Nat.add_le_add_right h _)
  have h2 : bit a ||| bit b ≤ bit a + bit b := Nat.or_le_add
  have h3 := aux h2 (bit c)
  have h4 := aux h3 (bit d)
  have h5 := aux h4 (bit e)
  obtain ⟨eq5,df⟩ := peel h5 (hm.symm.trans heq)
  obtain ⟨eq4,de⟩ := peel h4 eq5
  obtain ⟨eq3,dd⟩ := peel h3 eq4
  obtain ⟨eq2,dc⟩ := peel h2 eq3
  have db := (peel le_rfl eq2).2
  simp [bit_pow,Nat.testBit_two_pow] at db dc dd de df
  rw [pair (by omega : a ≠ c)] at hb
  rw [pair (by omega : b ≠ d)] at hc
  rw [pair (by omega : c ≠ e)] at hd
  rw [pair (by omega : d ≠ f)] at he
  let p : Fin 6 → Nat := ![a,b,c,d,e,f]
  have hm' (i : Fin 6) : m.testBit (p i) = true := by
    fin_cases i <;> simp [p,hm,bit_pow,Nat.testBit_two_pow]
  have bound (i : Fin 6) : p i < n := by
    by_contra! h
    rw [bit_pow] at hlt
    have hx := Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by decide) h))
    rw [hm'] at hx
    contradiction
  have inj : Function.Injective p := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p] <;> omega
  obtain ⟨q,hq⟩ := hr
  refine ⟨⟨⟨fun i => q ⟨p i,bound i⟩,fun _ _ h => inj (congrArg Fin.val (q.injective h))⟩,?_⟩⟩
  intro i j
  change G.Adj (q ⟨p i,bound i⟩) (q ⟨p j,bound j⟩) ↔ _
  rw [hq,pathGraph_adj]
  change (row g (p i)).testBit (p j) = true ↔ _
  have mask : (row g (p i) &&& m).testBit (p j) = (row g (p i)).testBit (p j) := by
    simp [hm']
  rw [← mask]
  fin_cases i <;> fin_cases j <;>
    simp [p,ha,hb,hc,hd,he,hf,bit_pow,Nat.testBit_two_pow] <;> omega

theorem path_sound {V : Type} {G : SimpleGraph V} {n g w : Nat}
    (hr : Represents G n g) (h : Replay.path n g w = true) : pathGraph 6 ⊴ G := by
  simp only [Replay.path,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hlt,heq⟩,ha⟩,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := h
  exact six hr _ _ _ _ _ _ _ rfl hlt heq ha hb hc hd he hf

end PlanarTuran
