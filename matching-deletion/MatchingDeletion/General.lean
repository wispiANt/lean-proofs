module

public import MatchingDeletion.General.Cover
public import MatchingDeletion.General.Profile

@[expose] public section
/-!
# Matching deletion in all ranks at least three

Clow–Haxell–Mohar, arXiv:2505.05339v2, Conjecture 4.3, p. 13.
Large-rank failures already follow from OpenAI's intersecting examples
(openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2). See also
Pullagurla, doi:10.5281/zenodo.25184607. This proof uses the cyclic
three-copy construction independently of those results.
-/

namespace Hypergraph
open MatchingDeletion.General

/-- One hypergraph realizes the entire sharp profile, including the cost of
destroying every edge. The last summand in the size condition is ceil(C/(r-1)). -/
theorem exists_deletion_profile {r C n : ℕ} (hr : 3 ≤ r) (hc : 1 ≤ C)
    (hn : r * (C-1) + 1 + C + (C + (r-1) - 1) / (r-1) - 1 ≤ n) :
    ∃ H : Hypergraph (Fin (r*n)), V(H) = Set.univ ∧ H.IsPartite r ∧ E(H).Nonempty ∧
      H.matchingNum = ↑(n-C) ∧ IsLeast H.coverSizes (↑n : ℕ∞) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n-C →
        IsLeast (H.deletionSizes k) (↑(min (r*k) (C+k)) : ℕ∞) := by
  have h := initial hr hc (n := n) hn
  let L := cycle hc hr (show r * (C-1) + 1 ≤ n by omega)
  have cost (k : ℕ) (hk : 1 ≤ k) (ku : k ≤ n-C) :
      IsLeast ((Ex L).deletionSizes k) (↑(min (r*k) (C+k)) : ℕ∞) := by
    refine ⟨?_,lower L hr hc hn hk ku⟩
    rcases le_total (r*k) (C+k) with le|le
    · rw [min_eq_left le]
      exact of_rows L hr hc hn ku
    · rw [min_eq_right le]
      exact of_part L hr hc hn ku
  have hm := matching L hr hc hn
  refine ⟨Ex L,rfl,Ex_isPartite L,?_,hm,?_,cost⟩
  · obtain ⟨F,g,_,_⟩ := base L hr hc hn
    exact ⟨_,_,g ⟨0,by omega⟩,rfl⟩
  · have last := cost (n-C) (by omega) le_rfl
    have le : n ≤ r*(n-C) := by
      have a := Nat.mul_le_mul_right (C-1) hr
      have b := Nat.mul_le_mul_right (n-C) hr
      omega
    rwa [full_drop_iff_cover hm,show C+(n-C) = n by omega,min_eq_right le] at last

/-- For the profile with C = (r-2)L+1 the affordable positive drops
are exactly those from L+1 onwards, within the matching number. -/
theorem deletion_threshold {r L k : ℕ} (hr : 3 ≤ r) (hk : 1 ≤ k) :
    min (r*k) ((r-2)*L+1+k) ≤ k*(r-1) ↔ L+1 ≤ k := by
  have eq : k*(r-1) = (r-2)*k + k := by
    rw [mul_comm k,show r-1 = r-2+1 by omega,Nat.succ_mul]
  have lt : k*(r-1) < r*k := by
    rw [mul_comm k]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hk
  have iff : (r-2)*L < (r-2)*k ↔ L < k := Nat.mul_lt_mul_left (by omega)
  omega

/-- In each rank a single witness defeats all k from 1 to r-1. -/
theorem not_weakLovaszMatchingConjectureFor_of_three_le {r : ℕ} (hr : 3 ≤ r) :
    ¬ WeakLovaszMatchingConjectureFor r := by
  let C := (r-2)*(r-1)+1
  let n := r*(C-1)+1+C+threshold r C+r
  have hn : Enough r n C := by unfold Enough n; omega
  obtain ⟨H,_,part,ne,_,_,cost⟩ := exists_deletion_profile hr
    (show 1 ≤ C by unfold C; omega) (n := n) hn
  intro claim
  obtain ⟨k,hk,ku,S,sub,sz,drop⟩ := claim _ H part ne
  have le := (cost k hk (by unfold n; omega)).2 ⟨S,sub,sz,drop⟩
  rw [Nat.cast_le] at le
  have late := (deletion_threshold (L := r-1) hr hk).mp le
  omega

end Hypergraph
