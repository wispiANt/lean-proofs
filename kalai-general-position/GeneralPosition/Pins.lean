module

public import GeneralPosition.Interpolate

@[expose] public section

open Finset Module
namespace Cascade
noncomputable section
variable {d : ℕ} {X S A B : Finset (Point d)} {x : Point d}

theorem GeneralPosition.forms (hg : GeneralPosition X) (hs : S ⊆ X) (hc : d+1 ≤ S.card)
    {L M : HomPoint d →ₗ[ℝ] ℝ} (he : ∀ i ∈ S, L (liftPoint i) = M (liftPoint i)) :
    L = M := by
  obtain ⟨D,hd,hn⟩ := exists_subset_card_eq hc
  have hi := hg D (hd.trans hs) hn.le
  have hli : LinearIndependent ℝ (fun y : ↥D => liftPoint y.val) := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw i
    exact affineIndependent_iff.mp hi univ w
      (by simpa [liftPoint,Prod.snd_sum] using congrArg Prod.snd hw)
      (by simpa [liftPoint,Prod.fst_sum] using congrArg Prod.fst hw) i (mem_univ _)
  let _ : Nonempty ↥D := (card_pos.mp (show 0 < D.card by omega)).to_subtype
  have hh := hli.span_eq_top_of_card_eq_finrank (by simp [hn,HomPoint,Point,finrank_prod])
  apply LinearMap.ext_on hh
  rintro _ ⟨y,rfl⟩
  exact he _ (hd y.property)

namespace Row
variable (R : Row X x S)

def corrected (i : Point d) (z : Q S →ₗ[ℝ] ℝ) : HomPoint d →ₗ[ℝ] ℝ :=
  R.coord i + z.comp ((vectorSpan ℝ (S : Set (Point d))).mkQ.comp
    (LinearMap.fst ℝ _ _ - (LinearMap.snd ℝ (Point d) ℝ).smulRight x))

theorem corrected_apply (i : Point d) (z : Q S →ₗ[ℝ] ℝ) (y : Point d) :
    R.corrected i z (liftPoint y) = R.coord i (liftPoint y) + z (project x S y) := by
  simp [corrected,project,liftPoint]

theorem corrected_vertex {i y} (hi : i ∈ S) (hy : y ∈ S) (z : Q S →ₗ[ℝ] ℝ) :
    R.corrected i z (R.w y • liftPoint y) = if i = y then 1 else 0 := by
  have hz : project x S y = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [R.supp.dirs]
    exact Submodule.subset_span ⟨y,hy,rfl⟩
  rw [map_smul,R.corrected_apply,hz,map_zero,add_zero,← map_smul,R.at_vertex i hi y hy]

theorem pins_unique (E : R.Change A) (F : R.Change B)
    {i j : Point d} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    {z z' : Q S →ₗ[ℝ] ℝ}
    (he : ∀ y ∈ A ∪ B, R.corrected i z (liftPoint y) = R.corrected j z' (liftPoint y)) :
    A = B := by
  by_contra hn
  have hl : rowRank (S : Set (Point d))+1 < (A ∪ B).card := by
    by_contra! h
    have hA := eq_of_subset_of_card_le (subset_union_left (s₁ := A) (s₂ := B))
      (h.trans_eq E.size.symm)
    have hB := eq_of_subset_of_card_le (subset_union_right (s₁ := A) (s₂ := B))
      (h.trans_eq F.size.symm)
    exact hn (hA.trans hB.symm)
  have hs : ({i,j} : Finset _) ⊆ S := insert_subset hi (singleton_subset_iff.mpr hj)
  have hd : Disjoint (S \ {i,j}) (A ∪ B) :=
    (disjoint_union_right.mpr ⟨E.disjoint,F.disjoint⟩).mono_left sdiff_subset
  have hc : d+1 ≤ ((S \ {i,j}) ∪ (A ∪ B)).card := by
    rw [card_union_of_disjoint hd,card_sdiff_of_subset hs,card_pair hne]
    have := R.size
    omega
  have hh : R.corrected i z = R.corrected j z' := by
    apply R.gp.forms (union_subset (sdiff_subset.trans R.sub)
      (union_subset (E.sub.trans sdiff_subset) (F.sub.trans sdiff_subset))) hc
    intro y hy
    rcases mem_union.mp hy with h|h
    · obtain ⟨hy,hny⟩ := mem_sdiff.mp h
      simp at hny
      apply smul_right_injective ℝ (R.pos y hy).ne'
      dsimp only
      rw [← map_smul,← map_smul,R.corrected_vertex hi hy,R.corrected_vertex hj hy,
        ite_eq_right (Ne.symm hny.1),ite_eq_right (Ne.symm hny.2)]
    exact he y h
  have hzero := LinearMap.congr_fun hh (R.w i • liftPoint i)
  rw [R.corrected_vertex hi hi,R.corrected_vertex hj hi,ite_eq_left rfl,
    ite_eq_right (Ne.symm hne)] at hzero
  exact one_ne_zero hzero

end Row
end
end Cascade
