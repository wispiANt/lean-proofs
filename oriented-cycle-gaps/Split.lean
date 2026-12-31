module

public import Bounded
public import Realize
public import Separation

@[expose] public section

/-! Separation and cost equalization for a weighted network. -/
namespace YK3.Net
open Finset
open scoped Classical
noncomputable section

variable {k : ℕ} (G : Net k) {T : Type}

/-- Read the clone indices in increasing order of the old vertex numbers. -/
private def slot (u v : G.V × T) : T × T :=
  if G.num u.1 < G.num v.1 then (u.2,v.2) else (v.2,u.2)

private lemma slot_symm (u v : G.V × T) (hne : u.1 ≠ v.1) :
    G.slot u v = G.slot v u := by
  have h : G.num u.1 ≠ G.num v.1 := fun he => hne (G.num.injective he)
  rcases lt_or_gt_of_ne h with hl | hl <;> simp [slot,hl,not_lt_of_ge hl.le]

private def matrix (q : G.E → ℝ) (c : T × T → Option G.E) (e : G.E) (z : T × T) : ℝ :=
  if c (G.slot (G.src e,z.1) (G.dst e,z.2)) = some e then 1 / q e else 0

private lemma flat_matrix [Fintype T] [Nonempty T] (q : G.E → ℝ) (c : T × T → Option G.E)
    (a : ℝ) (ha : 0 < a) (hq : ∀ e, q e = G.w e / a) :
    (G.lift (G.matrix q c)).Flat := by
  let L := G.lift (G.matrix q c)
  have color (b : L.E) : c (G.slot (L.src b) (L.dst b)) = some b.val.1 := by
    have h : 0 < G.matrix q c b.val.1 b.val.2 := b.property
    unfold matrix at h
    split at h
    · assumption
    exact (lt_irrefl _ h).elim
  constructor
  · intro b d hs ht
    have he := color b
    rw [show L.src b = L.src d from hs, show L.dst b = L.dst d from ht, color d] at he
    exact Subtype.ext (Prod.ext (Option.some.inj he.symm)
      (Prod.ext (Prod.mk.inj hs).2 (Prod.mk.inj ht).2))
  · intro b d hs ht
    have he := color b
    rw [G.slot_symm (L.src b) (L.dst b) (G.loopless b.val.1), show L.src b = L.dst d from hs,
      show L.dst b = L.src d from ht, color d] at he
    have eq : b.val.1 = d.val.1 := (Option.some.inj he).symm
    have bad : G.src b.val.1 = G.dst d.val.1 := (Prod.mk.inj hs).1
    exact G.loopless d.val.1 (eq ▸ bad)
  · refine ⟨a, ha, fun b => ?_⟩
    change G.w b.val.1 * G.matrix q c b.val.1 b.val.2 = a
    unfold matrix
    split
    · rw [hq]
      have hw := G.hw b.val.1
      field_simp
    rename_i h
    exact (h (color b)).elim

/-- One blow-up removes parallel and opposite arcs, equalizes positive
costs and preserves the strict gap for every cover of the lifted marks. -/
theorem split (hk : 3 ≤ k) {C : ℝ} (hc : 0 < C) (gap : G.Expensive C) :
    ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (m : G.E → T × T → ℝ),
      (G.lift m).Flat ∧ (G.lift m).Expensive C := by
  let a := 1 + ∑ e, G.w e
  have ha : 0 < a := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun e _ => (G.hw e).le)
  let q := fun e => G.w e / a
  have hq (e) : 0 < q e := div_pos (G.hw e) ha
  have hs : ∑ e, q e ≤ 1 := by
    unfold q
    rw [← sum_div, div_le_iff₀ ha, one_mul]
    exact le_add_of_nonneg_left zero_le_one
  let B := 1 + ∑ e, 1 / q e
  have hp (e) : 0 ≤ 1 / q e := (div_pos one_pos (hq e)).le
  have hB : 1 ≤ B := le_add_of_nonneg_right (sum_nonneg fun e _ => hp e)
  have bound (e) : 1 / q e ≤ B :=
    (single_le_sum (f := fun j => 1 / q j) (fun j _ => hp j) (mem_univ e)).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨ρ, hρ, ht⟩ := G.transfer (by omega) (Transfer.counting_bounded hk B) hc.le gap
  obtain ⟨R, hR, hn, c, hcut⟩ := Separation.exists_coloring q hq hs hρ
  refine ⟨R, hR, hn, G.matrix q c, G.flat_matrix q c a ha (fun _ => rfl), ?_⟩
  apply ht
  · intro e z
    unfold matrix
    split
    · exact hp e
    exact le_rfl
  · intro e
    by_cases h : G.num (G.src e) < G.num (G.dst e)
    · simpa only [matrix,slot,ite_eq_left h] using hcut e
    simpa only [matrix,slot,ite_eq_right h] using (hcut e).transpose
  · intro z _
    refine ⟨hB, fun i y => ?_⟩
    simp only [Function.comp_apply,matrix]
    split
    · exact bound (z i)
    exact zero_le_one.trans hB

end
end YK3.Net
