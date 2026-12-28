module

public import Mathlib.Data.List.GetD
public import Joined.BridgeBlockCover

@[expose] public section

/-! A positive cut and the right endpoint of its block follow the
same terminal interval of the deterministic tree. -/

namespace Diffuse

theorem bridge_block_endpoint (r M i : ℕ) (hr : 0 < r) (hM : r ≤ M)
    (hi : i < (bridgeBlockLengths r M).length) :
    let L := bridgeBlockLengths r M
    let α := (L.take i).sum
    let β := (L.take (i+1)).sum
    let l := L.getD i 0
    (0 < l ∧ l < 2*r ∧ α+l = β ∧ β ≤ M) ∧
      ((bridgeTerminalNode r ⟨0,M,β⟩).start = α ∧
        (bridgeTerminalNode r ⟨0,M,β⟩).length = l) := by
  intro L α β l
  change i < L.length at hi
  have hL (m : ℕ) (hm : m ∈ L) : r ≤ m :=
    (bridgeBlockLengths_bounds r M hr hM m hm).1
  have hb : r ≤ l ∧ l < 2*r := by
    unfold l
    rw [List.getD_eq_getElem _ _ hi]
    exact bridgeBlockLengths_bounds r M hr hM _ (List.getElem_mem hi)
  have hβ : α+l = β := by
    dsimp [α,β,l]
    rw [List.take_succ_eq_append_getElem hi,List.sum_append,List.sum_singleton,List.getD_eq_getElem _ _ hi]
  have hm (q : ℕ) (hq : q ≤ L.length) : (L.take q).sum ≤ M := by
    have h := bridgeBlockEnd_spacing L r hL q L.length hq le_rfl
    rw [List.take_length,bridgeBlockLengths_sum] at h
    exact (Nat.le_add_right _ _).trans h
  have hβM : β ≤ M := hm (i+1) (by omega)
  have hβ₀ : 0 < β := by omega
  obtain ⟨j,hj,hstart,hend,hlo,hhi⟩ := bridge_terminal_block_cover r M β hr hβ₀ hβM
  change j < L.length at hj
  change (bridgeTerminalNode r ⟨0,M,β⟩).start = (L.take j).sum at hstart
  change (bridgeTerminalNode r ⟨0,M,β⟩).start+(bridgeTerminalNode r ⟨0,M,β⟩).length =
    (L.take (j+1)).sum at hend
  have hj' : j = i := by
    rcases lt_trichotomy j i with h|h|h
    · have hx := bridgeBlockEnd_spacing L r hL (j+1) i (by omega) (by omega)
      change (L.take (j+1)).sum+r*(i-(j+1)) ≤ α at hx
      omega
    · exact h
    · have hx := bridgeBlockEnd_spacing L r hL (i+1) j (by omega) (by omega)
      change β+r*(j-(i+1)) ≤ (L.take j).sum at hx
      omega
  subst j
  change (bridgeTerminalNode r ⟨0,M,β⟩).start+(bridgeTerminalNode r ⟨0,M,β⟩).length = β at hend
  change (bridgeTerminalNode r ⟨0,M,β⟩).start = α at hstart
  exact ⟨⟨hr.trans_le hb.1,hb.2,hβ,hβM⟩,hstart,by omega⟩

end Diffuse
