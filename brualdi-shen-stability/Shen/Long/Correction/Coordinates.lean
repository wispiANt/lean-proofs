module

public import Shen.Long.Correction.Switch

@[expose] public section
namespace BrualdiShen.Correction
open Finset Long Long.Reserves

variable {m k n : ℕ}

def orderedPairs (C : Fin m → Bool) : Finset (Pair m) :=
  univ.filter fun p => C p.val.1 = C p.val.2

def upperPairs (C : Fin m → Bool) : Finset (Pair m) :=
  (orderedPairs C).filter fun p => p.val.1 < p.val.2

theorem card_ordered (C : Fin (2*k) → Bool) (h : ∑ i, sign (C i) = 0) :
    (orderedPairs C).card = 2 * internalDim k := by
  have eq : (orderedPairs C).card = (univ.sigma (partners C)).card := by
    apply card_bij (fun p _ => ⟨p.val.1,p.val.2⟩)
    · intro p hp
      simp [partners,p.property,(mem_filter.mp hp).2]
    · intro a _ b _ he
      exact Subtype.ext (congrArg (fun p => (p.1,p.2)) he)
    · rintro ⟨i,j⟩ hp
      have hij := (mem_filter.mp (mem_sigma.mp hp).2).2
      exact ⟨⟨(i,j),hij.1⟩,mem_filter.mpr ⟨mem_univ _,hij.2⟩,rfl⟩
  rw [eq,card_sigma]
  simp [partners_card C h,internalDim,mul_assoc]

theorem sum_ordered {M : Type*} [AddCommMonoid M] (C : Fin m → Bool)
    (f : Fin m → Fin m → M) :
    ∑ p ∈ orderedPairs C, f p.val.1 p.val.2 =
      ∑ p ∈ upperPairs C, (f p.val.1 p.val.2 + f p.val.2 p.val.1) := by
  let rev := (network m 0).rev
  have inv (p) : rev (rev p) = p := rfl
  rw [sum_add_distrib,upperPairs,← sum_filter_add_sum_filter_not (orderedPairs C)
    (fun p => p.val.1 < p.val.2)]
  congr 1
  apply sum_bij (fun p _ => rev p)
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.symm⟩,
      lt_of_le_of_ne (le_of_not_gt hb) p.property.symm⟩
  · intro a _ b _ he
    exact (show Function.Involutive rev from inv).injective he
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact ⟨rev p,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.symm⟩,
      not_lt_of_ge hb.le⟩,rfl⟩
  · intro p _; rfl

theorem card_upper (C : Fin (2*k) → Bool) (h : ∑ i, sign (C i) = 0) :
    (upperPairs C).card = internalDim k := by
  have he := sum_ordered C (fun _ _ => (1 : ℕ))
  simp [card_ordered C h] at he
  omega

theorem norm_upper {A : Board m n} (C : Fin m → Bool) (P : Matching A) :
    internalNorm C P = ∑ p ∈ upperPairs C, |P.skew p.val.1 p.val.2| := by
  have he : internalNorm C P = ∑ p ∈ orderedPairs C, max (P.skew p.val.1 p.val.2) 0 := by
    rw [orderedPairs,sum_filter]
    apply sum_congr rfl
    intro p _
    unfold internalSkew
    split <;> simp
  rw [he,sum_ordered C (fun i j => max (P.skew i j) 0)]
  apply sum_congr rfl
  intro p _
  rw [P.skew_antisymm p.val.1 p.val.2]
  rcases le_total 0 (P.skew p.val.1 p.val.2) with h|h
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_nonpos h]; omega

private theorem indicator_bound {d : ℕ} (u v : Fin d → Fin m)
    (inj : ∀ i j, u i = u j → v i = v j → i = j) (a b : Fin m) :
    ∑ j, (if a = u j ∧ b = v j then (1 : ℝ) else 0) ≤ 1 := by
  by_cases h : ∃ j, a = u j ∧ b = v j
  · obtain ⟨j,rfl,rfl⟩ := h
    rw [sum_eq_single j]
    · simp
    · intro i _ hi
      exact ite_eq_right (fun e => hi (inj j i e.1 e.2).symm)
    · simp
  · push Not at h
    have hn (j) : ¬(a = u j ∧ b = v j) := fun e => h j e.1 e.2
    simp [hn]

/-- The same coordinate system works for every matching on the board.
Choosing increasing representatives makes each directed passage contribute
to at most one coordinate, with coefficient of absolute value one. -/
theorem coordinates {k n : ℕ} {A : Board (2*k) n} (h : Balanced A) (G : Groups A) :
    ∃ u v : Fin (internalDim k) → Fin (2*k),
      (∀ P : Matching A, internalNorm (refSide G) P = ∑ j, |P.skew (u j) (v j)|) ∧
      ∀ a b : Fin (2*k), ∑ j, |(if a = u j ∧ b = v j then (1:ℝ) else 0) -
        (if a = v j ∧ b = u j then (1:ℝ) else 0)| ≤ 1 := by
  let U := upperPairs (refSide G)
  let e : Fin (internalDim k) ≃ ↥U := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe,card_upper _ (balanced_ref G h)])
  let u := fun j => (e j).val.val.1
  let v := fun j => (e j).val.val.2
  have lt (j) : u j < v j := (mem_filter.mp (e j).property).2
  have inj (i j) (hu : u i = u j) (hv : v i = v j) : i = j :=
    e.injective (Subtype.ext (Subtype.ext (Prod.ext hu hv)))
  refine ⟨u,v,fun P => ?_,fun a b => ?_⟩
  · rw [norm_upper,← sum_attach]
    exact (Equiv.sum_comp e (fun p => |P.skew p.val.val.1 p.val.val.2|)).symm
  · rcases le_total a b with hab|hba
    · have hn (j) : ¬(a = v j ∧ b = u j) := by
        rintro ⟨rfl,rfl⟩
        exact (lt j).not_ge hab
      refine le_trans ?_ (indicator_bound u v inj a b)
      apply sum_le_sum
      intro j _
      simp only [hn,↓reduceIte,sub_zero]
      split <;> simp
    · have hn (j) : ¬(a = u j ∧ b = v j) := by
        rintro ⟨rfl,rfl⟩
        exact (lt j).not_ge hba
      refine le_trans ?_ (indicator_bound v u (fun i j hv hu => inj i j hu hv) a b)
      apply sum_le_sum
      intro j _
      simp only [hn,↓reduceIte,zero_sub,abs_neg]
      split <;> simp

end BrualdiShen.Correction
