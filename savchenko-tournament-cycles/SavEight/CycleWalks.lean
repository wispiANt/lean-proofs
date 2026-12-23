module

public import SavEight.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

/-!
# Cycles as closed injective sequences

`m * cycleCount T m` is the number of injective sequences `x : Fin m → V` with an arc from every
term to the next, cyclically: each cycle is listed once for each of its `m` starting points.
-/

namespace SavchenkoEight
open Equiv Equiv.Perm

variable {V : Type*}

/-- The closed injective sequences of length `k + 1`. -/
def ClosedSeq (T : Tournament V) (k : ℕ) : Type _ :=
  {x : Fin (k + 1) → V // Function.Injective x ∧ ∀ i, T.arc (x i) (x (i + 1))}

/-- The cycles of length `m`, as permutations. -/
def cycleSet (T : Tournament V) (m : ℕ) : Set (Equiv.Perm V) :=
  {σ | σ.IsCycle ∧ {v | σ v ≠ v}.ncard = m ∧ ∀ v, σ v ≠ v → T.arc v (σ v)}

section
variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem ncard_moved [DecidableEq V] (σ : Equiv.Perm V) : {v | σ v ≠ v}.ncard = σ.support.card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext v; simp

theorem ofFn_eq_toList {T : Tournament V} {m : ℕ} {σ : Equiv.Perm V} (h : σ ∈ cycleSet T m) {v : V}
    (hv : σ v ≠ v) : List.ofFn (fun i : Fin m => (σ ^ i.val) v) = σ.toList v := by
  have hc : (cycleOf σ v).support.card = m := by
    rw [h.1.cycleOf_eq hv, ← ncard_moved]; exact h.2.1
  apply List.ext_getElem
  · simp [length_toList, hc]
  · intro i h1 h2; simp [getElem_toList]

/-- Trace out a cycle from a chosen starting point. -/
def trace (T : Tournament V) (k : ℕ)
    (p : Σ σ : cycleSet T (k + 1), {v | (σ : Equiv.Perm V) v ≠ v}) : ClosedSeq T k :=
  ⟨fun i => ((p.1 : Equiv.Perm V) ^ i.val) p.2, by
    obtain ⟨⟨σ, hσ⟩, ⟨v, hv⟩⟩ := p
    have hord : orderOf σ = k + 1 := by rw [hσ.1.orderOf, ← ncard_moved]; exact hσ.2.1
    constructor
    · rw [← List.nodup_ofFn, ofFn_eq_toList hσ hv]
      exact nodup_toList σ v
    · intro i
      have hs : (σ ^ (i + 1).val) v = σ ((σ ^ i.val) v) := by
        rw [← Perm.mul_apply, ← pow_succ']
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
        have := pow_mod_orderOf σ (i.val + 1)
        rw [hord] at this
        rw [this]
      show T.arc ((σ ^ i.val) v) ((σ ^ (i + 1).val) v)
      rw [hs]
      apply hσ.2.2
      intro e
      apply hv
      have : (σ ^ i.val) (σ v) = (σ ^ i.val) v := by
        rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply]; exact e
      exact (σ ^ i.val).injective this⟩

theorem trace_bijective (T : Tournament V) (k : ℕ) (hk : 1 ≤ k) :
    Function.Bijective (trace T k) := by
  constructor
  · rintro ⟨⟨σ, hσ⟩, ⟨v, hv⟩⟩ ⟨⟨τ, hτ⟩, ⟨w, hw⟩⟩ e
    have e' : (fun i : Fin (k + 1) => (σ ^ i.val) v) = fun i : Fin (k + 1) => (τ ^ i.val) w :=
      congrArg Subtype.val e
    have h0 : v = w := by simpa using congrFun e' 0
    subst h0
    have l := congrArg List.ofFn e'
    rw [ofFn_eq_toList hσ hv, ofFn_eq_toList hτ hw] at l
    have l := congrArg List.formPerm l
    rw [formPerm_toList, formPerm_toList, hσ.1.cycleOf_eq hv, hτ.1.cycleOf_eq hw] at l
    subst l
    rfl
  · rintro ⟨x, hx, hT⟩
    have hnd : (List.ofFn x).Nodup := List.nodup_ofFn.mpr hx
    have hlen : (List.ofFn x).length = k + 1 := by simp
    have hne : ∀ y, List.ofFn x ≠ [y] := by
      intro y e; rw [e] at hlen; simp at hlen; omega
    set σ := (List.ofFn x).formPerm with hσ
    have step : ∀ i : Fin (k + 1), σ (x i) = x (i + 1) := by
      intro i
      have := List.formPerm_apply_getElem (List.ofFn x) hnd i.val (by simp; omega)
      simp only [List.getElem_ofFn, List.length_ofFn] at this
      rw [hσ]
      convert this using 2
      ext; simp [Fin.val_add]
    have pw : ∀ j : ℕ, ∀ h : j < k + 1, (σ ^ j) (x 0) = x ⟨j, h⟩ := by
      intro j
      induction j with
      | zero => intro h; rfl
      | succ j ih =>
        intro h
        rw [pow_succ', Perm.mul_apply, ih (by omega), step]
        congr 1; ext; simp [Fin.val_add]; omega
    have supp : σ.support = (List.ofFn x).toFinset := List.support_formPerm_of_nodup _ hnd hne
    have mem : σ ∈ cycleSet T (k + 1) := by
      refine ⟨List.isCycle_formPerm hnd (by omega), ?_, ?_⟩
      · rw [ncard_moved, supp, List.toFinset_card_of_nodup hnd, hlen]
      · intro v hv
        have : v ∈ σ.support := by simpa using hv
        rw [supp, List.mem_toFinset, List.mem_ofFn] at this
        obtain ⟨i, rfl⟩ := this
        rw [step]; exact hT i
    have h0 : σ (x 0) ≠ x 0 := by
      have : x 0 ∈ σ.support := by rw [supp, List.mem_toFinset, List.mem_ofFn]; exact ⟨0, rfl⟩
      simpa using this
    refine ⟨⟨⟨σ, mem⟩, ⟨x 0, h0⟩⟩, Subtype.ext ?_⟩
    funext i
    exact pw i.val i.isLt

end

/-- Every cycle of length `m = k + 1 ≥ 2` gives exactly `m` closed injective sequences. -/
theorem cycleCount_mul [Finite V] (T : Tournament V) (k : ℕ) (hk : 1 ≤ k) :
    (k + 1) * T.cycleCount (k + 1) = Nat.card (ClosedSeq T k) := by
  classical
  have := Fintype.ofFinite V
  rw [← Nat.card_congr (Equiv.ofBijective _ (trace_bijective T k hk)), Nat.card_sigma]
  have : ∀ σ : cycleSet T (k + 1), Nat.card {v | (σ : Equiv.Perm V) v ≠ v} = k + 1 :=
    fun σ => σ.2.2.1
  simp only [this, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rw [mul_comm]; rfl

end SavchenkoEight
