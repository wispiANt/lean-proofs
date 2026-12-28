module

public import Joined.Location.PrecisionKernel

@[expose] public section

namespace Window.Location

open Finset LastTools

def firstPart {m N : ℕ} (X : Row (m+N)) : Row m :=
  univ.filter fun i => i.castAdd N ∈ X

def lastPart {m N : ℕ} (X : Row (m+N)) : Row N :=
  univ.filter fun i => i.natAdd m ∈ X

theorem join_split_parts {m N : ℕ} (X : Row (m+N)) :
    joinParts (firstPart X) (lastPart X) = X := by
  ext x
  constructor
  · intro h
    simp only [joinParts,mem_union,mem_map,firstPart,lastPart,mem_filter,mem_univ,true_and] at h
    rcases h with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · exact hi
    · exact hi
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) x
    · intro hi
      exact mem_union_left _ (mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩)
    · intro hi
      exact mem_union_right _ (mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩)

theorem first_part_join {m N : ℕ} (X : Row m) (Y : Row N) : firstPart (joinParts X Y) = X := by
  ext i
  simp only [firstPart,joinParts,mem_filter,mem_univ,true_and,mem_union,mem_map]
  constructor
  · rintro (⟨j,hj,he⟩ | ⟨j,_,he⟩)
    · have hv := congrArg (fun z : Fin (m+N) => z.val) he
      have h : j = i := Fin.ext hv
      rwa [h] at hj
    · have hv := congrArg (fun z : Fin (m+N) => z.val) he
      change m+j.val = i.val at hv
      have := i.isLt
      omega
  · exact fun hi => Or.inl ⟨i,hi,rfl⟩

theorem last_part_join {m N : ℕ} (X : Row m) (Y : Row N) : lastPart (joinParts X Y) = Y := by
  ext i
  simp only [lastPart,joinParts,mem_filter,mem_univ,true_and,mem_union,mem_map]
  constructor
  · rintro (⟨j,_,he⟩ | ⟨j,hj,he⟩)
    · have hv := congrArg (fun z : Fin (m+N) => z.val) he
      change j.val = m+i.val at hv
      have := j.isLt
      omega
    · have hv := congrArg (fun z : Fin (m+N) => z.val) he
      change m+j.val = m+i.val at hv
      have h : j = i := Fin.ext (Nat.add_left_cancel hv)
      rwa [h] at hj
  · exact fun hi => Or.inr ⟨i,hi,rfl⟩

theorem local_rank_sum {m N k l : ℕ} (f : Test (m+N)) :
    (∑ X ∈ (slice (m+N) (k+l)).filter (fun X => prefixCount m X = k), f X) =
      ∑ U ∈ slice m k, ∑ V ∈ slice N l, f (joinParts U V) := by
  rw [← sum_product (f := fun p : Row m × Row N => f (joinParts p.1 p.2))]
  symm
  apply sum_bij (fun p _ => joinParts p.1 p.2)
  · rintro ⟨U,V⟩ h
    obtain ⟨hU,hV⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_slice.mpr (by rw [join_parts_card,mem_slice.mp hU,mem_slice.mp hV]),
      (join_parts_prefix U V).trans (mem_slice.mp hU)⟩
  · rintro ⟨U,V⟩ _ ⟨U',V'⟩ _ he
    exact Prod.ext (by simpa only [first_part_join] using congrArg firstPart he)
      (by simpa only [last_part_join] using congrArg lastPart he)
  · intro X hX
    obtain ⟨hXd,hXk⟩ := mem_filter.mp hX
    have he₁ : (firstPart X).card = k := by
      rw [← join_parts_prefix (firstPart X) (lastPart X),join_split_parts,hXk]
    have he₂ : (lastPart X).card = l := by
      have h := join_parts_card (firstPart X) (lastPart X)
      rw [join_split_parts,mem_slice.mp hXd,he₁] at h
      omega
    exact ⟨(firstPart X,lastPart X),mem_product.mpr ⟨mem_slice.mpr he₁,mem_slice.mpr he₂⟩,
      join_split_parts X⟩
  · intros
    rfl

theorem local_rank_mean {m N k l : ℕ} (f : Test (m+N)) :
    expectation ((slice (m+N) (k+l)).filter (fun X => prefixCount m X = k)) f =
      smean (univ : Row m) k (fun U => smean (univ : Row N) l (fun V => f (joinParts U V))) := by
  have hCard : (((slice (m+N) (k+l)).filter (fun X => prefixCount m X = k)).card:ℝ) =
      (m.choose k:ℝ)*(N.choose l:ℝ) := by
    have h := local_rank_sum (m := m) (N := N) (k := k) (l := l) (fun _ => 1)
    simpa only [sum_const,nsmul_eq_mul,mul_one,slice,card_powersetCard,card_univ,Fintype.card_fin] using h
  rw [expectation,hCard,local_rank_sum]
  simp_rw [smean_eq,card_univ,Fintype.card_fin,← sum_div,div_div,mul_comm (m.choose k:ℝ)]
  rfl

end Window.Location
