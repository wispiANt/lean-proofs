module

public import TokThreshold.Structure
public import EF.Bias
public import EF.Shift
public import EF.Reduction

@[expose] public section

/-! Simultaneous shifts of the omission family. EF's downward shifts
already preserve closure, so a second increasing closure is redundant. -/
open Finset EF
namespace TokThreshold
variable {n r t : ℕ} {A G : Family n}

def missing (G : Family n) : PointSet n := univ.filter fun x => {x} ∈ G

theorem missing_card (G : Family n) :
    (missing G).card = ∑ X ∈ G, if X.card = 1 then 1 else 0 := by
  rw [sum_boole, Nat.cast_id]
  apply card_bij (fun x _ => {x})
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,card_singleton _⟩
  · intro x _ y _ h
    simpa using h
  · intro X hx
    obtain ⟨hm,hc⟩ := mem_filter.mp hx
    obtain ⟨x,rfl⟩ := card_eq_one.mp hc
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hm⟩,rfl⟩

theorem inStar_dual (hd : Downward G) :
    InStar t (dual G) ↔ t ≤ n-(missing G).card := by
  have he := card_compl (missing G)
  rw [Fintype.card_fin] at he
  rw [← he]
  constructor
  · rintro ⟨C,hc,hsub⟩
    rw [← hc]
    apply card_le_card
    intro x hx
    apply mem_compl.mpr
    intro hm
    have hs : ({x} : PointSet n)ᶜ ∈ dual G :=
      mem_dual.mpr (by rw [compl_compl]; exact (mem_filter.mp hm).2)
    exact mem_compl.mp (hsub _ hs hx) (mem_singleton_self _)
  · intro h
    obtain ⟨C,hs,hc⟩ := exists_subset_card_eq h
    refine ⟨C,hc,?_⟩
    intro X hx x hxc
    by_contra hn
    exact mem_compl.mp (hs hxc) (mem_filter.mpr ⟨mem_univ _,
      hd _ (mem_dual.mp hx) _ (singleton_subset_iff.mpr (mem_compl.mpr hn))⟩)

theorem simultaneous {V : Fin r → Family n}
    (h : Reachable (fun _ : Fin r => G) V) (i : Fin r) :
    (∀ j, V j = V i) ∧ (missing (V i)).card = (missing G).card := by
  induction h with
  | refl => exact ⟨fun _ => rfl,rfl⟩
  | @next V x y _ _ ih =>
    refine ⟨fun j => congrArg (shift x y) (ih.1 j),Eq.trans ?_ ih.2⟩
    simp only [missing_card,shift,sum_image (step_inj x y (V i)),card_step]

theorem reduce (hr : 0 < r) (ht : t ≤ n) (h : Cross t (fun _ : Fin r => A))
    (ns : ¬ InStar t A) :
    ∃ B : Family n, Cross t (fun _ : Fin r => B) ∧ ¬ InStar t B ∧
      Increasing B ∧ Shifted B ∧ ∀ p : ℝ, 0 < p → p ≤ 1 → μ p A ≤ μ p B := by
  let D := down (dual A)
  have sub : A ⊆ dual D := by
    intro X hx
    exact mem_dual.mpr (down_contains _ (mem_dual.mpr (by simpa using hx)))
  have nd : ¬ InStar t (dual D) := by
    rintro ⟨C,hc,hs⟩
    exact ns ⟨C,hc,fun X hx => hs _ (sub hx)⟩
  have hu : UnionBound (n-t) (fun _ : Fin r => D) :=
    ((cross_iff ht _).mp h).downward
  obtain ⟨V,hv,right⟩ := shift_exists (fun _ : Fin r => D)
  let i : Fin r := ⟨0,hr⟩
  obtain ⟨const,he⟩ := simultaneous hv i
  obtain ⟨hb,hd,_⟩ := hv.invariants hu (fun _ => down_closed _) (1 : ℕ)
  refine ⟨dual (V i),?_,?_,?_,?_,?_⟩
  · apply (cross_iff ht _).mpr
    simp only [dual_dual]
    intro X hx
    exact hb X (fun j => by rw [const j]; exact hx j)
  · rw [inStar_dual (hd i),he]
    exact mt (inStar_dual (down_closed _)).mpr nd
  · intro X hx Y hs
    exact mem_dual.mpr (hd i _ (mem_dual.mp hx) _ (Finset.compl_subset_compl.mpr hs))
  · intro X hx a b hab ha hbx
    apply mem_dual.mpr
    have hm := right i _ (mem_dual.mp hx) a (mem_compl.mpr ha) b hab
      (fun h' => mem_compl.mp h' hbx)
    have heq : (insert a (X.erase b))ᶜ = insert b (Xᶜ.erase a) := by
      ext x
      by_cases hxa : x = a
      · subst x; simp [hab.ne]
      by_cases hxb : x = b
      · subst x; simp [hab.ne']
      simp [hxa,hxb]
    rw [heq]
    exact hm
  · intro p hp hh
    refine le_trans (b := μ p (dual D)) ?_ ?_
    · exact sum_le_sum_of_subset_of_nonneg sub (fun X _ _ =>
        mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (sub_nonneg.mpr hh) _))
    · rw [measure_dual hp,measure_dual hp,dual_dual,dual_dual,
        (hv.invariants hu (fun _ => down_closed _) (odds p)).2.2 i]
end TokThreshold
