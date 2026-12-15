module

public import Brualdi.Girth
public import Brualdi.Extract
public import Brualdi.Counting
public import Brualdi.Potential

@[expose] public section

namespace BipartiteFeedback
variable {r c : ℕ}

/-- Toggle a short cycle, allowing temporary changes to chords. -/
theorem interchange_step (hr : 0 < r) (hc : 0 < c) (A B : Board r c)
    (h : SameMargins A B) (he : 0 < (differences A B).card) :
    ∃ (k : ℕ) (D : Board r c), 2 ≤ k ∧ 2*k*(differences A B).card ≤ 4*(r*c) ∧
      SameMargins D B ∧ (differences D B).card + 2*k = (differences A B).card ∧
      SwitchPath A D (k-1) := by
  have hd (x) : Disjoint (plus A B x) (plus B A x) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h1 := (Finset.mem_filter.mp hi).2.1
    have h2 := (Finset.mem_filter.mp hj).2.2
    exact Bool.noConfusion (h1.symm.trans h2)
  rw [differences_card] at he
  obtain ⟨hrow, hcol⟩ := h.balance
  obtain ⟨n,v,hn,hv,hi,ha,hsize⟩ := short_cycle_exists hr hc _ _ hrow hcol he
  obtain ⟨k,a,b,rfl,hk,hA,hB,hclose,hbits⟩ :=
    extract_cycle _ _ hd n v hn hv hi ha
  have hp := toggle_cycle A k a b hk hA hB hclose (by
    intro t ht
    exact ⟨(Finset.mem_filter.mp (hbits t ht).1).2.1,
           (Finset.mem_filter.mp (hbits t ht).2).2.2⟩)
  refine ⟨k, _, hk, ?_, ?_, cycle_drop A B k a b hB hbits, hp⟩
  · rw [differences_card, ← Nat.mul_assoc 4]
    exact hsize
  · exact ⟨fun i => (hp.margins.1 i).symm.trans (h.1 i),
           fun x => (hp.margins.2 x).symm.trans (h.2 x)⟩

/-- The minimum number of legal switches satisfies both bounds at every positive size. -/
theorem interchange_bound (hr : 0 < r) (hc : 0 < c) (A B : Board r c)
    (h : SameMargins A B) :
    ∃ i, SwitchPath A B i ∧ (∀ j, SwitchPath A B j → i ≤ j) ∧
      10000*i < 3551*(r*c) ∧ (i : ℝ) ≤ ((r*c : ℕ) : ℝ)*(2 - Real.pi^2/6) := by
  classical
  have hmax (D : Board r c) (_ : SameMargins D B) : (differences D B).card ≤ r*c := by
    simpa using (Finset.card_le_univ (differences D B))
  have hzero (D : Board r c) (_ : SameMargins D B) (hz : (differences D B).card = 0) :
      D = B := by
    funext i x
    by_contra hne
    have hm : (i,x) ∈ differences D B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    exact (Finset.card_pos.mpr ⟨_,hm⟩).ne' hz
  obtain ⟨j, p, hq, hπ⟩ := Brualdi.potential_bound (r*c) (Nat.mul_pos hr hc)
    (fun D => (differences D B).card) B SwitchPath (fun D => SameMargins D B)
    SwitchPath.refl (fun _ _ _ _ _ u v => u.trans v) hmax hzero
    (fun D => interchange_step hr hc D B) A h
  have hex : ∃ n, SwitchPath A B n := ⟨j,p⟩
  have hj := Nat.find_min' hex p
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ => Nat.find_min' hex,
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hj) hq, (Nat.cast_le.mpr hj).trans hπ⟩

end BipartiteFeedback
