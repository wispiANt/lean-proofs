module

public import ChanPak.Counting3DM
public import PaperLib.Computability.CountingComplexity.ParsimoniousCookLevin

import all PaperLib.Computability.CountingComplexity.CountingProblems

@[expose] public section


/-! Combine the interpolation identity with PaperLib's parsimonious reduction to #3DM.
Bounds are in the length of the #3DM encoding. Machine-level computation of the poset
encodings and of the rational postprocessing is a separate obligation. -/
noncomputable section
open Computability Order
namespace ChanPak.Counting

def budget (m : ℕ) := (3*m+1)*m
def orderBound (m : ℕ) := m + 3*m*budget m

theorem size_bounds (H : ThreeDMHypergraph) :
    H.k ≤ (encodeThreeDMHypergraph H).length ∧
    H.edges.card ≤ (encodeThreeDMHypergraph H).length := by
  have he := Finset.card_le_univ H.edges
  simp only [Fintype.card_prod, Fintype.card_fin, ← Nat.mul_assoc] at he
  simp only [encodeThreeDMHypergraph, encodeUnaryToken, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil, List.length_map, List.length_range]
  omega

theorem bounds (H : ThreeDMHypergraph) :
    let m := (encodeThreeDMHypergraph H).length
    (3*H.k+1)*H.edges.card ≤ budget m ∧
      ∀ t ≤ budget m, Fintype.card (Query H t) ≤ orderBound m := by
  obtain ⟨hk,he⟩ := size_bounds H
  refine ⟨Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _) he, ?_⟩
  intro t ht
  rw [query_card]
  exact Nat.add_le_add he (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) ht)

/-- Every exact #P function has a polynomial-time preprocessing map to an instance
of the interpolation formula. The number of poset queries and their orders are
bounded by explicit polynomials in the preprocessing output length. -/
theorem recover_sharpP {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : InExactSharpP ea f) :
    ∃ r : α → ThreeDMHypergraph, ComputableInPolyTime ea encodeThreeDMHypergraph r ∧
      ∀ x : α, let H := r x
               let m := (encodeThreeDMHypergraph H).length
               1 ≤ H.k ∧ H.Covers ∧ (3*H.k+1)*H.edges.card ≤ budget m ∧
               (∀ t ≤ budget m, Fintype.card (Query H t) ≤ orderBound m) ∧
               ∀ L : ℕ → ℕ, (∀ t ≤ budget m, L t = linearExtensionCount (Query H t)) →
                 recover H.k H.edges.card L = (f x : ℚ) := by
  obtain ⟨r,hr,hk,hc,hf'⟩ := inSharpP_parsimoniousReducible_covering_threeDM hf
  refine ⟨r,hr,fun x => ⟨hk x, hc x, (bounds (r x)).1, (bounds (r x)).2, ?_⟩⟩
  intro L hL
  rw [hf' x]
  exact recover_threeDM (r x) L (fun t ht => hL t (ht.trans (bounds (r x)).1))

end ChanPak.Counting
