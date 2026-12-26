module

public import CancellativeFive.ExactReduction
public import CancellativeFive.Seventeen
public import CancellativeFive.MissingFour
public import CancellativeFive.Eighteen
public import CancellativeFive.Deletion

@[expose] public section

/-! Exact size and equality for cancellative 5-graphs.
The Keevash–Mubayi preprint attributes rank five to Kleitman and Sidorenko
(unpublished). See README.md for the journal discrepancy. -/
namespace CancellativeFive
open Finset Weighted

theorem Weighted.local_separation {V : Type} [Fintype V] [DecidableEq V]
    {H : Finset (Finset V)} (hc : Canc H) (hu : U4 H) (h6 : 6 ≤ Fintype.card V)
    (x : V → ℝ) (hx : x ∈ Simplex V) (pos : ∀ i, 0 < x i)
    (hE : ∀ E ∈ H, (∑ i ∈ E, x i) < 47/50)
    (hm : IsLocalMaxOn (poly H) (Simplex V) x) : 3125 * poly H x < 19/20 := by
  rcases le_or_gt (Fintype.card V) 17 with ht|ht
  · exact (local_seventeen hc hu h6 ht x hx pos hE hm).trans (by norm_num)
  by_contra! hl
  obtain ⟨h18,hw⟩ := local_eighteen hc hu hx pos hm hl ht
  have hs := local_stationary hc hx pos hm
  have he := local_edge_mass hc hu h6 hx pos hm (by linarith)
  have lo := deletion18 hc hu h18 hx pos hs he hl local_seventeen
  have hr : (∑ i, x i^2)^2 ≤ ∑ i, x i^3 := by
    apply sub_nonneg.mp
    rw [← centered_square hx rfl rfl]
    exact sum_nonneg fun i _ => mul_nonneg (hx.1 i) (sq_nonneg _)
  have hi := coord_lt_ninth hc hu hx pos hm (by unfold Signs.L; linarith) hw hr
  exact hl.not_gt (eighteen hc hu h18 hx hs (fun i => ⟨lo i,hi i⟩) (by linarith))

theorem exact_five : ExactFive := exact_of_local local_separation

theorem exact_size (n : ℕ) : ex₅ n = P n := (exact_five n).1

theorem exact_equality {n : ℕ} {H : Finset (Finset (Fin n))} (hc : Valid H) :
    H.card ≤ P n ∧ (H.card = P n ↔ BalancedFamily H) := (exact_five n).2 H hc

end CancellativeFive
