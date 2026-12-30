module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Lattice.Nat

@[expose] public section
namespace HenningYeo

variable {α : Type*} [DecidableEq α]

/-- Explicit vertices include isolates. Finsets rule out repeated edges. -/
def Five (V : Finset α) (E : Finset (Finset α)) : Prop :=
  ∀ e ∈ E, e ⊆ V ∧ e.card = 5

def Linear (E : Finset (Finset α)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1

def Hits (E : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ e ∈ E, ∃ v ∈ T, v ∈ e

/-- Under Five, V itself witnesses existence. -/
noncomputable def tau (V : Finset α) (E : Finset (Finset α)) : ℕ :=
  sInf {k | ∃ T ⊆ V, Hits E T ∧ T.card = k}

variable (V : Finset α) (E : Finset (Finset α))

variable {V E} {T : Finset α}

omit [DecidableEq α] in
theorem optimum (h : Five V E) : ∃ T ⊆ V, Hits E T ∧ T.card = tau V E := by
  have hv : Hits E V := by
    intro e he
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < e.card by rw [(h e he).2]; decide)
    exact ⟨v, (h e he).1 hv, hv⟩
  exact Nat.sInf_mem (s := {k | ∃ T ⊆ V, Hits E T ∧ T.card = k})
    ⟨V.card, V, Finset.Subset.refl _, hv, rfl⟩

omit [DecidableEq α] in
theorem tau_le (ht : T ⊆ V) (hc : Hits E T) : tau V E ≤ T.card :=
  Nat.sInf_le (s := {k | ∃ U ⊆ V, Hits E U ∧ U.card = k}) ⟨T, ht, hc, rfl⟩

omit [DecidableEq α] in
theorem tau_empty : tau V ∅ = 0 := by
  exact Nat.eq_zero_of_le_zero (tau_le (Finset.empty_subset V) (by simp [Hits]))

def Critical (V : Finset α) (E : Finset (Finset α)) : Prop :=
  ∀ e ∈ E, tau V (E.erase e) < tau V E

theorem critical_drop (h : Five V E) (c : Critical V E) {e} (he : e ∈ E) :
    tau V (E.erase e) + 1 = tau V E := by
  obtain ⟨T, ht, hc, hs⟩ := optimum (V := V) (E := E.erase e)
    (fun f hf => h f (Finset.mem_erase.mp hf).2)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < e.card by rw [(h e he).2]; decide)
  have hb : Hits E (insert x T) := by
    intro f hf
    by_cases eq : f = e
    · subst f
      exact ⟨x, Finset.mem_insert_self _ _, hx⟩
    obtain ⟨v,hv,hf'⟩ := hc f (Finset.mem_erase.mpr ⟨eq,hf⟩)
    exact ⟨v, Finset.mem_insert_of_mem hv, hf'⟩
  have := tau_le (Finset.insert_subset ((h e he).1 hx) ht) hb
  have := Finset.card_insert_le x T
  have := c e he
  omega

end HenningYeo
