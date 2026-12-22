module

public import Many.Prefix
public import Mathlib.Tactic.Linarith

@[expose] public section


open Finset
namespace EF
variable {n r u k s L h : ℕ}

-- L labels are free. D indexes h+1 copies of the same extra member.
-- Sparse witnesses on the other rows need only cover L-h tail labels.
theorem copies_force_active (X : Fin r → PointSet n) (D : Finset (Fin r))
    (H : PointSet n) (hL : L ≤ n) (hu : u = L+r*k)
    (hc : Cost u X) (hs : 0 < s) (hd : D.card = h+1)
    (hex : (H \ suffix n L).card = k+s) (rep : ∀ i ∈ D, X i = H)
    (hw : ∀ i ∉ D, (X i \ suffix n L).card = k)
    (cov : L ≤ h + ((univ.biUnion X) ∩ suffix n L).card)
    (sp : ∀ i ∉ D, ∀ j, 0 < j → L+j ≤ n →
      3*r*((X i \ suffix n L) ∩ suffix n (L+j)).card < j) :
    ∃ j, 0 < j ∧ L+j ≤ n ∧
      2*j + 3*(h+1)*s < 3*(h+1)*((H \ suffix n L) ∩ suffix n (L+j)).card := by
  obtain ⟨z,hz,cost⟩ := hc
  let A := fun i => X i \ suffix n L
  have mass : (∑ i, (A i).card) = r*k + (h+1)*s := by
    have each (i) : (A i).card = k + if i ∈ D then s else 0 := by
      by_cases e : i ∈ D
      · simp [A,rep i e,e,hex]
      simp [A,hw i e,e]
    simp_rw [each,sum_add_distrib,← sum_filter]
    simp [hd]
  have low : L < z := by
    by_contra! le
    let T := fun i => (X i ∩ suffix n L) \ suffix n z
    have cut (i) : (X i \ suffix n z).card = (A i).card + (T i).card := by
      have e : X i \ suffix n z = A i ∪ T i := by
        ext x
        have sub : x ∈ suffix n z → x ∈ suffix n L := fun h => suffix_mono le h
        simp only [A,T,mem_sdiff,mem_inter,mem_union]
        tauto
      rw [e,card_union_of_disjoint]
      exact disjoint_left.mpr fun x hx hy =>
        (mem_sdiff.mp hx).2 (mem_inter.mp (mem_sdiff.mp hy).1).2
    have sub : (univ.biUnion X) ∩ suffix n L ⊆ suffix n z ∪ univ.biUnion T := by
      intro x hx
      obtain ⟨hx,hl⟩ := mem_inter.mp hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      by_cases he : x ∈ suffix n z
      · exact mem_union_left _ he
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx,hl⟩,he⟩⟩)
    have b := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_biUnion_le (t := T)) _))
    rw [card_suffix hz] at b
    simp_rw [cut,sum_add_distrib,mass] at cost
    have gt : h+1 ≤ (h+1)*s := Nat.le_mul_of_pos_right _ hs
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le low.le
  have jp : 0 < j := by omega
  let f := fun i => (A i ∩ suffix n (L+j)).card
  have cut (i) : (A i).card = f i + (X i \ suffix n (L+j)).card := by
    have e : A i \ suffix n (L+j) = X i \ suffix n (L+j) := by
      ext x
      have sub : x ∈ suffix n L → x ∈ suffix n (L+j) := fun h => suffix_mono low.le h
      simp only [A,mem_sdiff]
      tauto
    rw [← e]
    exact (card_inter_add_card_sdiff _ _).symm
  have e := mass
  simp_rw [cut,sum_add_distrib] at e
  let B := univ \ D
  have small : 3*(∑ i ∈ B, f i) < j := by
    have rp : 0 < r := by have := card_le_univ D; simp at this; omega
    by_cases ne : B.Nonempty
    · apply lt_of_mul_lt_mul_left _ (show 0 ≤ r by omega)
      rw [← Nat.mul_assoc,Nat.mul_comm r 3,mul_sum]
      apply lt_of_lt_of_le (sum_lt_sum_of_nonempty ne (g := fun _ => j)
        (fun i hi => sp i (mem_sdiff.mp hi).2 j jp hz))
      simpa using Nat.mul_le_mul_right j (card_le_univ B)
    rw [not_nonempty_iff_eq_empty.mp ne]
    simpa
  have eq : (∑ i ∈ D, f i) = (h+1)*((H \ suffix n L) ∩ suffix n (L+j)).card := by
    rw [sum_congr rfl (g := fun _ => ((H \ suffix n L) ∩ suffix n (L+j)).card)
      (fun i hi => by simp [f,A,rep i hi]),sum_const,smul_eq_mul,hd]
  have part : (∑ i ∈ B, f i) + ∑ i ∈ D, f i = ∑ i, f i := sum_sdiff (subset_univ D)
  refine ⟨j,jp,hz,?_⟩
  rw [Nat.mul_assoc,Nat.mul_assoc 3,← eq]
  omega
end EF
