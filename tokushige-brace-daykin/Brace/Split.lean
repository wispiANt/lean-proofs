module

public import Brace.Reduction
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Cylinders on the original ground set. The core bits are free in each section.
The product bijection follows the method of EF.weight_ball. -/
open Finset EF
namespace Brace
variable {n : ℕ} {p : ℝ} {C U : PointSet n} {A : Family n}

noncomputable def cyl (A : Family n) (C U : PointSet n) : Family n :=
  univ.filter fun X => U ∪ (X \ C) ∈ A

theorem mem_cyl {X : PointSet n} : X ∈ cyl A C U ↔ U ∪ (X \ C) ∈ A := by
  simp [cyl]

theorem cylinder (hu : U ⊆ C) (p : ℝ) (A : Family n) :
    μ p (A.filter fun X => X ∩ C = U) =
    p^U.card * (1-p)^(C.card-U.card) * μ p (cyl A C U) := by
  have one : ∑ W ∈ C.powerset, p^W.card * (1-p)^(C.card-W.card) = 1 := by
    rw [sum_pow_mul_eq_add_pow,add_sub_cancel,one_pow]
  conv_lhs => rw [← one_mul (μ _ _), ← one]
  unfold μ
  rw [sum_mul_sum,← sum_product',mul_sum]
  symm
  apply sum_bij' (fun X _ => (X ∩ C,U ∪ (X \ C))) (fun z _ => z.1 ∪ (z.2 \ C))
  · intro X hx
    refine mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_filter.mpr ⟨mem_cyl.mp hx,?_⟩⟩
    ext i
    simp only [mem_inter,mem_union,mem_sdiff]
    grind
  · rintro ⟨W,Y⟩ hz
    obtain ⟨hw,hy⟩ := mem_product.mp hz
    have sub := mem_powerset.mp hw
    obtain ⟨ha,he⟩ := mem_filter.mp hy
    apply mem_cyl.mpr
    convert ha using 1
    ext i
    have e := Finset.ext_iff.mp he i
    simp only [mem_union,mem_sdiff,mem_inter] at e ⊢
    grind
  · intro X _
    ext i
    simp only [mem_union,mem_sdiff,mem_inter]
    grind
  · rintro ⟨W,Y⟩ hz
    obtain ⟨hw,hy⟩ := mem_product.mp hz
    have sub := mem_powerset.mp hw
    obtain ⟨ha,he⟩ := mem_filter.mp hy
    apply Prod.ext <;> ext i <;> simp only [mem_union,mem_sdiff,mem_inter]
    all_goals
      have e := Finset.ext_iff.mp he i
      simp only [mem_inter] at e
      grind
  · intro X _
    have hd : Disjoint U (X \ C) := disjoint_left.mpr fun i hi hx => (mem_sdiff.mp hx).2 (hu hi)
    have e := card_inter_add_card_sdiff X C
    have a := card_finset_fin_le X
    have b := card_finset_fin_le (U ∪ (X \ C))
    have c := card_le_card hu
    have d := card_le_card (show X ∩ C ⊆ C from inter_subset_right)
    rw [card_union_of_disjoint hd] at b ⊢
    dsimp only
    rw [mul_mul_mul_comm,mul_mul_mul_comm (p ^ (X ∩ C).card),← pow_add,← pow_add,
        ← pow_add,← pow_add]
    congr 2 <;> omega

theorem split_mass (hc : 0 < C.card) (h : ∀ X ∈ A, (C \ X).card ≤ 1)
    (hp : 0 < p) :
    μ p A / p^C.card = μ p (cyl A C C) +
      odds p * ∑ i ∈ C, μ p (cyl A C (C.erase i)) := by
  let H := C.image fun i => C.erase i
  have hC : C ∉ H := by
    intro he
    obtain ⟨i,hi,h'⟩ := mem_image.mp he
    exact notMem_erase i C (h'.symm ▸ hi)
  have hm : ∀ X ∈ A, X ∩ C ∈ insert C H := by
    intro X hx
    by_cases he : (C \ X).card = 0
    · apply mem_insert.mpr; left
      exact inter_eq_right.mpr (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp he))
    obtain ⟨i,hi⟩ := card_eq_one.mp (show (C \ X).card = 1 by have := h X hx; omega)
    have hic := (mem_sdiff.mp (show i ∈ C \ X by simp [hi])).1
    refine mem_insert.mpr (.inr (mem_image.mpr ⟨i,hic,?_⟩))
    ext j
    have := Finset.ext_iff.mp hi j
    simp only [mem_erase,mem_inter,mem_sdiff,mem_singleton] at this ⊢
    grind
  have inj : Set.InjOn (fun i => C.erase i) C := by
    intro i hi j hj he
    by_contra hne
    have hh : i ∈ C.erase j := mem_erase.mpr ⟨hne,hi⟩
    change C.erase i = C.erase j at he
    rw [← he] at hh
    exact notMem_erase _ _ hh
  let f (X : PointSet n) := p^X.card * (1-p)^(n-X.card)
  change (∑ X ∈ A, f X) / _ = _
  rw [← sum_fiberwise_of_maps_to hm f,sum_insert hC]
  unfold H f
  rw [sum_image inj,add_div,div_eq_mul_inv (∑ x ∈ C, _),sum_mul,mul_sum]
  congr 1
  · change μ p (A.filter fun X => X ∩ C = C) / _ = _
    rw [cylinder (Subset.refl C)]
    simp [mul_div_cancel_left₀ _ (pow_ne_zero _ hp.ne')]
  · apply sum_congr rfl
    intro i hi
    change μ p (A.filter fun X => X ∩ C = C.erase i) / _ = _
    rw [cylinder (erase_subset i C),card_erase_of_mem hi,show C.card-(C.card-1)=1 by omega,
      pow_one,odds,div_eq_iff (pow_ne_zero _ hp.ne')]
    conv_rhs => rw [show p^C.card = p^(C.card-1)*p by rw [← pow_succ,Nat.sub_add_cancel hc]]
    field_simp

theorem dual_mass (A : Family n) (p : ℝ) : μ p (dual A) = μ (1-p) A := by
  unfold μ dual
  rw [sum_image (fun X _ Y _ he => by simpa using congrArg (fun Z : PointSet n => Zᶜ) he)]
  apply sum_congr rfl
  intro X _
  rw [card_compl,Fintype.card_fin,Nat.sub_sub_self (card_finset_fin_le X),sub_sub_cancel,mul_comm]

theorem mass_one (n : ℕ) (p : ℝ) : μ p (univ : Family n) = 1 := by
  simpa [μ] using sum_pow_mul_eq_add_pow p (1-p) (univ : PointSet n)

end Brace
