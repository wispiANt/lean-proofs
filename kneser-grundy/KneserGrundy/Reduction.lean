module

public import KneserGrundy.Missing
public import KneserGrundy.Star
public import KneserGrundy.Uniform
public import PaperLib.Combinatorics.SetFamily.KupavskiiZakharov
public import PaperLib.Combinatorics.SetFamily.SkewBollobas.Basic

public section
namespace KneserGrundy
open Finset
variable {n r k : ℕ}

namespace Pairs
variable (P : Pairs n r k)
include P

theorem decomposition : k ≤ P.family.card + (r+r).choose r := by
  classical
  let O := univ.filter fun i => P.A i ≠ P.B i
  have h : IsOrderedSkewBollobas (fun i : O => P.A i) (fun i : O => P.B i) := by
    rw [isOrderedSkewBollobas_def]
    exact ⟨fun i => (P.hit i).resolve_left (mem_filter.mp i.property).2,
      fun i j hij => (P.cross i j hij).2⟩
  have hb := fintypeCard_le_choose_add_of_isOrderedSkewBollobas (a := r) (b := r) h
    (fun i => (P.sizeA i).le) (fun i => (P.sizeB i).le)
  rw [Fintype.card_coe] at hb
  have hc : P.diag.card + O.card = k := by
    simpa [diag,O,Ne] using (card_filter_add_card_filter_not (s := univ) (fun i => P.A i = P.B i))
  rw [P.family_card]
  omega

theorem intersecting (hr : 1 ≤ r) : (P.family : Set (Finset (Fin n))).Intersecting := by
  intro a ha b hb
  obtain ⟨i,hi,rfl⟩ := P.member.mp ha
  obtain ⟨j,hj,rfl⟩ := P.member.mp hb
  rcases lt_trichotomy i j with h|h|h
  · rw [hj]
    exact (P.cross i j h).2
  · subst j
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (P.A i).card by rw [P.sizeA]; omega)
    exact fun hd => disjoint_left.mp hd hx hx
  · rw [hi]
    exact fun hd => (P.cross j i h).2 hd.symm

theorem diversity {u : ℕ} (hu : 3 ≤ u) (hur : u ≤ r) (hn : 2*r < n)
    (hbudget : (r+r).choose r + (n-u-1).choose (n-r-1) ≤ (n-u-1).choose (r-1))
    (hk : (n-1).choose (r-1) < k) :
    ∃ x : Fin n, (P.family.filter fun a => x ∉ a).card < (n-u-1).choose (n-r-1) := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x,hx⟩ := exists_card_filter_notMem_eq_diversity P.family
  refine ⟨x, ?_⟩
  rw [hx]
  by_contra! hd
  have hs : (P.family : Set (Finset (Fin n))).Sized r := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := P.member.mp ha
    exact P.sizeA i
  have h := card_le_of_diversity_ge_nat hu hur (by simpa using hn : 2*r < Fintype.card (Fin n))
    hs (P.intersecting (by omega)) (by simpa using hd)
  simp only [Fintype.card_fin] at h
  have hle := Nat.choose_le_choose (r-1) (show n-u-1 ≤ n-1 by omega)
  have := P.decomposition
  omega

theorem upper_of_budget (hr : 3 ≤ r) (hn : 2*r < n)
    (hb : (r+r).choose r < (n-1-2*r).choose (r-1)) :
    k ≤ (n-1).choose (r-1) := by
  by_contra! hk
  have hm := Nat.choose_le_choose (r-1) (show n-1-2*r ≤ n-r-1 by omega)
  obtain ⟨x,hx⟩ := P.diversity hr le_rfl hn (by rw [Nat.choose_self]; omega) hk
  rw [Nat.choose_self] at hx
  have hc := P.missing (by omega) hk x
  have he := card_filter_add_card_filter_not (s := P.family) (fun t => x ∈ t)
  have := P.decomposition
  omega

end Pairs

theorem large (n r : ℕ) (hr : 4 ≤ r) (hn : 4*r+2 ≤ n) :
    IsGreatest {k : ℕ | ∃ p : Fin k → Vertex n r, Legal (graph n r) p}
      ((n - 1).choose (r - 1)) ∧
    (∃ p : Fin ((n - 1).choose (r - 1)) → Vertex n r,
      Legal (graph n r) p ∧ Dominates (graph n r) p) ∧
    grundy (graph n r) = (n - 1).choose (r - 1) := by
  have ha := star n r (by omega) (by omega)
  have h := bridge ha (fun p hp => by
    obtain ⟨P⟩ := pairs_of_legal hp
    exact P.upper_of_budget (by omega) (by omega) (completion_budget hr hn))
  exact ⟨h.1,ha,h.2⟩

end KneserGrundy
