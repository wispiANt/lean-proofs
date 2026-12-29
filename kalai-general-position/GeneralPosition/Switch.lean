module

public import GeneralPosition.Coordinates

@[expose] public section

open Finset
namespace Cascade.Chart
noncomputable section
variable {d : ℕ} {X : Finset (Point d)} {x : Point d}
  {S A : Finset (Point d)} (C : Chart x S)

def load (A : Finset (Point d)) (u : Point d → ℝ) (i : Point d) :=
  C.coord i (∑ y ∈ A, u y • liftPoint y)

variable {u : Point d → ℝ}

theorem max_load (ha : A.Nonempty) (hp : ∀ y ∈ A, 0 < u y)
    (hu : ∑ y ∈ A, u y • (vectorSpan ℝ (S : Set (Point d))).mkQ (y-x) = 0) :
    ∃ M : ℝ, 0 < M ∧ (∀ i ∈ S, C.load A u i ≤ M) ∧ ∃ i ∈ S, C.load A u i = M := by
  have hs : S.Nonempty := by
    by_contra! he
    have h := C.rep
    simpa [he,liftPoint] using congrArg Prod.snd h
  obtain ⟨i,hi,hm⟩ := S.exists_max_image (C.load A u) hs
  refine ⟨_,?_,hm,i,hi,rfl⟩
  have hsum : ∑ j ∈ S, C.load A u j * C.w j = ∑ y ∈ A, u y := by
    have he : ∑ i ∈ S, C.load A u i • (C.w i • liftPoint i) = ∑ y ∈ A, u y • liftPoint y := C.rebuild_relation hu
    simpa [Prod.snd_sum,liftPoint] using congrArg Prod.snd he
  by_contra! hn
  have hh : ∑ j ∈ S, C.load A u j * C.w j ≤ 0 :=
    sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg ((hm j hj).trans hn) (C.pos j hj).le
  rw [hsum] at hh
  exact (sum_pos hp ha).not_ge hh

def drops (A : Finset (Point d)) (u : Point d → ℝ) (M : ℝ) :=
  S.filter fun i => C.load A u i = M

def next (A : Finset (Point d)) (u : Point d → ℝ) (M : ℝ) :=
  (S \ C.drops A u M) ∪ A

theorem other_support (hg : GeneralPosition X) (hs : S ⊆ X) (ha : A ⊆ X)
    (hd : Disjoint S A) (hsize : S.card + A.card = d + 2)
    (hp : ∀ y ∈ A, 0 < u y)
    (hu : ∑ y ∈ A, u y • (vectorSpan ℝ (S : Set (Point d))).mkQ (y-x) = 0)
    {M : ℝ} (hm : 0 < M) (hle : ∀ i ∈ S, C.load A u i ≤ M)
    (he : ∃ i ∈ S, C.load A u i = M) :
    Support x ↑(C.next A u M) := by
  classical
  let T := C.drops A u M
  have ht : T ⊆ S := filter_subset _ _
  have hne : T.Nonempty := by
    obtain ⟨i,hi,he⟩ := he
    exact ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
  have hdis : Disjoint (S \ T) A := hd.mono_left sdiff_subset
  let w := fun i => (1 - M⁻¹ * C.load A u i) * C.w i
  let v := fun i => if i ∈ S then w i else M⁻¹ * u i
  apply support_of_weights hg (union_subset (sdiff_subset.trans hs) ha) _ (w := v)
  · intro i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨hi,hn⟩ := mem_sdiff.mp h
      have hlt := (hle i hi).lt_of_ne (fun hh => hn (mem_filter.mpr ⟨hi,hh⟩))
      rw [show v i = w i from ite_eq_left hi]
      exact mul_pos (sub_pos.mpr ((inv_mul_lt_iff₀ hm).mpr (by simpa))) (C.pos i hi)
    have hn := disjoint_right.mp hd h
    exact (show v i = _ from ite_eq_right hn).symm ▸ mul_pos (inv_pos.mpr hm) (hp i h)
  · have hw : ∑ i ∈ S \ T, v i • liftPoint i = ∑ i ∈ S, w i • liftPoint i := by
      refine Eq.trans (sum_congr rfl (g := fun i => w i • liftPoint i) ?_)
        (sum_subset sdiff_subset ?_)
      · exact fun i hi => by simp [v,(mem_sdiff.mp hi).1]
      intro i hi hn
      have heq : C.load A u i = M :=
        (mem_filter.mp (show i ∈ T by by_contra h; exact hn (mem_sdiff.mpr ⟨hi,h⟩))).2
      simp [w,heq,hm.ne']
    have hv : ∑ i ∈ A, v i • liftPoint i = M⁻¹ • ∑ i ∈ A, u i • liftPoint i := by
      rw [smul_sum]
      exact sum_congr rfl fun i hi => by simp [v,disjoint_right.mp hd hi,mul_smul]
    rw [sum_union hdis,hw,hv]
    have hz : ∑ i ∈ S, C.load A u i • (C.w i • liftPoint i) = ∑ y ∈ A, u y • liftPoint y :=
      C.rebuild_relation hu
    simp only [w,mul_smul,sub_smul,one_smul,sum_sub_distrib,← smul_sum,hz,C.rep,
      sub_add_cancel]
  · rw [card_union_of_disjoint hdis,card_sdiff_of_subset ht]
    have := card_pos.mpr hne
    have := card_le_card ht
    omega

end
end Cascade.Chart
