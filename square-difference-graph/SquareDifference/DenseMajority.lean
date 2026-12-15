module

public import Mathlib
public import SquareDifference.FiniteSarkozy
public import SquareDifference.FreeSetCount

@[expose] public section

/-!
# A strict majority of dense samples

`Alweiss.density_majority`: for `k ≥ 3` and `D = 2^(4k+5)` there is `m ≥ 2` (the
`independent_count` witness for `D`) such that, whenever `1 ≤ h`, `r = 4kh ≤ N`,
`4 D m Q² ≤ N`, `4 D m² L < Q`, `0 < L` and `N ≤ L h`, more than half of the `r`-subsets of
`range N` contain no square-difference-free subset of size at least `2h`.

Route.
1. `choose_ratio`: `4^h C(N,h) C(N/D,h) C(N-2h, r-2h) ≤ C(N, r)`. Falling factorials give
   `D^h C(N/D,h) ≤ 2^h C(N-h,h)` (termwise `D (N/D - i) ≤ 2 (N-h-i)`); then
   `C(N,h) C(N-h,h) = C(N,2h) C(2h,h)`, `C(2h,h) ≤ 4^h`, `C(r,2h) ≤ 2^r`, `D^h = 4^h 2^h 2^r 4^h`
   and `C(N,r) C(r,2h) = C(N,2h) C(N-2h,r-2h)`.
2. `bad_card_le`: a bad sample contains a free `2h`-set; each `2h`-set lies in exactly
   `C(N-2h, r-2h)` samples (`card_filter_superset_nat`, the bijection of `card_filter_superset` over `ℕ`). Union bound.
3. `independent_count` bounds the free `2h`-sets by `C(N,h) C(N/D,h)`, so `4^h |Bad| ≤ |P|`, and `h ≥ 1`, `|P| > 0`
   give `|P| < 2 |Good|`.
-/

namespace Alweiss

open Finset

/-- Termwise falling factorial comparison. -/
theorem mul_pow_descFactorial_le (D a M c : ℕ) (ℓ : ℕ) :
    (∀ i < ℓ, D * (a - i) ≤ c * (M - i)) → D ^ ℓ * a.descFactorial ℓ ≤ c ^ ℓ * M.descFactorial ℓ := by
  induction ℓ with
  | zero => intro _; simp
  | succ l ih =>
    intro hf
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc D ^ l * D * ((a - l) * a.descFactorial l)
        = (D * (a - l)) * (D ^ l * a.descFactorial l) := by ring
      _ ≤ (c * (M - l)) * (c ^ l * M.descFactorial l) :=
          Nat.mul_le_mul (hf l (by omega)) (ih (fun i hi => hf i (by omega)))
      _ = c ^ l * c * ((M - l) * M.descFactorial l) := by ring

/-- **Numerical ratio.** `4^h C(N,h) C(N/D,h) C(N-2h, r-2h) ≤ C(N, r)` for `D = 2^(4k+5)`,
`r = 4kh ≤ N`, `k ≥ 1`. -/
theorem choose_ratio (k h N : ℕ) (hk : 1 ≤ k) (hrN : 4 * k * h ≤ N) :
    4 ^ h * (N.choose h * (N / 2 ^ (4 * k + 5)).choose h * (N - 2 * h).choose (4 * k * h - 2 * h)) ≤
      N.choose (4 * k * h) := by
  have h2r : 2 * h ≤ 4 * k * h := Nat.mul_le_mul_right h (by omega)
  have hD2 : 2 ≤ 2 ^ (4 * k + 5) :=
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (4 * k + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow : 4 ^ h * 2 ^ h * 2 ^ (4 * k * h) * 4 ^ h = (2 ^ (4 * k + 5)) ^ h := by
    have e4 : (4 : ℕ) ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
    rw [e4, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    ring
  generalize hD : 2 ^ (4 * k + 5) = D at hpow hD2 ⊢
  generalize hr : 4 * k * h = r at hpow h2r hrN ⊢
  have hNh : 2 * h ≤ N := h2r.trans hrN
  -- Step A: D^h C(N/D, h) ≤ 2^h C(N-h, h).
  have hA : D ^ h * (N / D).choose h ≤ 2 ^ h * (N - h).choose h := by
    have hf := mul_pow_descFactorial_le D (N / D) (N - h) 2 h (by
      intro i hi
      rcases Nat.lt_or_ge i (N / D) with hlt | hle
      · obtain ⟨j, hj⟩ : ∃ j, N / D = i + j := ⟨N / D - i, by omega⟩
        have h1 := Nat.div_mul_le_self N D
        rw [hj] at h1 ⊢
        rw [show i + j - i = j by omega]
        have h2 : (i + j) * D = D * i + D * j := by ring
        have h3 : 2 * i ≤ D * i := Nat.mul_le_mul_right i hD2
        omega
      · rw [Nat.sub_eq_zero_of_le hle, Nat.mul_zero]
        exact Nat.zero_le _)
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hf
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos h)
    calc Nat.factorial h * (D ^ h * (N / D).choose h)
        = D ^ h * (Nat.factorial h * (N / D).choose h) := by ring
      _ ≤ 2 ^ h * (Nat.factorial h * (N - h).choose h) := hf
      _ = Nat.factorial h * (2 ^ h * (N - h).choose h) := by ring
  have hcm1 : N.choose (2 * h) * (2 * h).choose h = N.choose h * (N - h).choose h := by
    have := Nat.choose_mul (n := N) (k := 2 * h) (s := h) (by omega)
    rw [show 2 * h - h = h by omega] at this
    exact this
  have hcm2 : N.choose r * r.choose (2 * h) = N.choose (2 * h) * (N - 2 * h).choose (r - 2 * h) :=
    Nat.choose_mul (n := N) h2r
  have hc2h : (2 * h).choose h ≤ 4 ^ h :=
    (Nat.choose_le_two_pow _ _).trans (by rw [pow_mul]; norm_num)
  have hcr : r.choose (2 * h) ≤ 2 ^ r := Nat.choose_le_two_pow _ _
  have hDpos : 0 < D ^ h := pow_pos (by omega) h
  have hrpos : 0 < r.choose (2 * h) := Nat.choose_pos h2r
  -- Step 1: 4^h C(N,h) C(N/D,h) C(r,2h) ≤ C(N,2h).
  have h1 : 4 ^ h * N.choose h * (N / D).choose h * r.choose (2 * h) ≤ N.choose (2 * h) := by
    refine Nat.le_of_mul_le_mul_left ?_ hDpos
    calc D ^ h * (4 ^ h * N.choose h * (N / D).choose h * r.choose (2 * h))
        = 4 ^ h * N.choose h * r.choose (2 * h) * (D ^ h * (N / D).choose h) := by ring
      _ ≤ 4 ^ h * N.choose h * r.choose (2 * h) * (2 ^ h * (N - h).choose h) :=
          Nat.mul_le_mul_left _ hA
      _ = 4 ^ h * 2 ^ h * r.choose (2 * h) * (N.choose h * (N - h).choose h) := by ring
      _ = 4 ^ h * 2 ^ h * r.choose (2 * h) * (N.choose (2 * h) * (2 * h).choose h) := by rw [hcm1]
      _ ≤ 4 ^ h * 2 ^ h * 2 ^ r * (N.choose (2 * h) * 4 ^ h) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hcr) (Nat.mul_le_mul_left _ hc2h)
      _ = D ^ h * N.choose (2 * h) := by rw [← hpow]; ring
  -- Step 2: multiply by C(N-2h, r-2h) and cancel C(r, 2h).
  refine Nat.le_of_mul_le_mul_right ?_ hrpos
  calc 4 ^ h * (N.choose h * (N / D).choose h * (N - 2 * h).choose (r - 2 * h)) * r.choose (2 * h)
      = (4 ^ h * N.choose h * (N / D).choose h * r.choose (2 * h)) *
          (N - 2 * h).choose (r - 2 * h) := by ring
    _ ≤ N.choose (2 * h) * (N - 2 * h).choose (r - 2 * h) := Nat.mul_le_mul_right _ h1
    _ = N.choose r * r.choose (2 * h) := hcm2.symm

open Classical in
/-- `card_filter_superset` over `ℕ`: the `r`-subsets of `U` containing `S`. -/
theorem card_filter_superset_nat (U S : Finset ℕ) (r : ℕ) (hSU : S ⊆ U) (hSr : S.card ≤ r) :
    ((U.powersetCard r).filter (fun A => S ⊆ A)).card = Nat.choose (U.card - S.card) (r - S.card) := by
  have hsd : (U \ S).card = U.card - S.card := by
    have := Finset.card_sdiff_add_card_eq_card hSU
    omega
  rw [← hsd, ← Finset.card_powersetCard]
  apply Finset.card_nbij' (fun A => A \ S) (fun T => T ∪ S)
  · intro A hA
    simp only [Finset.coe_filter, Finset.mem_coe, Set.mem_ofPred_eq, Finset.mem_powersetCard] at hA ⊢
    refine ⟨Finset.sdiff_subset_sdiff hA.1.1 le_rfl, ?_⟩
    have := Finset.card_sdiff_add_card_eq_card hA.2
    omega
  · intro T hT
    simp only [Finset.coe_filter, Finset.mem_coe, Set.mem_ofPred_eq, Finset.mem_powersetCard] at hT ⊢
    have hdisj : Disjoint T S := by
      rw [Finset.disjoint_left]
      intro x hxT hxS
      exact (Finset.mem_sdiff.1 (hT.1 hxT)).2 hxS
    refine ⟨⟨Finset.union_subset (hT.1.trans Finset.sdiff_subset) hSU, ?_⟩,
      Finset.subset_union_right⟩
    have := Finset.card_union_add_card_inter T S
    rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj, Finset.card_empty] at this
    omega
  · intro A hA
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard] at hA
    exact Finset.sdiff_union_of_subset hA.2
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hxS⟩
      · exact hx
      · exact absurd hx hxS
    · intro hx
      exact ⟨Or.inl hx, (Finset.mem_sdiff.1 (hT.1 hx)).2⟩

open Classical in
/-- **Union estimate.** Samples containing a free set of size `≥ 2h` number at most
(free `2h`-sets) × `C(N-2h, r-2h)`. No independence of events is used. -/
theorem bad_card_le (N r h : ℕ) (h2r : 2 * h ≤ r) :
    (((range N).powersetCard r).filter
        (fun A => ¬ ∀ S ⊆ A, 2 * h ≤ S.card → ¬ SqDiffFree S)).card ≤
      (((range N).powersetCard (2 * h)).filter (fun S => SqDiffFree S)).card *
        Nat.choose (N - 2 * h) (r - 2 * h) := by
  have hcover : ((range N).powersetCard r).filter
        (fun A => ¬ ∀ S ⊆ A, 2 * h ≤ S.card → ¬ SqDiffFree S) ⊆
      (((range N).powersetCard (2 * h)).filter (fun S => SqDiffFree S)).biUnion
        (fun S => ((range N).powersetCard r).filter (fun A => S ⊆ A)) := by
    intro A hA
    rw [mem_filter] at hA
    obtain ⟨hAP, hnot⟩ := hA
    simp only [not_forall, not_imp, not_not, exists_prop] at hnot
    obtain ⟨S, hSA, hSc, hSf⟩ := hnot
    obtain ⟨T, -, hTS, hTc⟩ := exists_subsuperset_card_eq (empty_subset S) (by simp) hSc
    have hAV := (mem_powersetCard.1 hAP).1
    rw [mem_biUnion]
    refine ⟨T, ?_, ?_⟩
    · rw [mem_filter, mem_powersetCard]
      refine ⟨⟨(hTS.trans hSA).trans hAV, hTc⟩, ?_⟩
      unfold SqDiffFree at hSf ⊢
      exact fun a ha b hb d hd => hSf a (hTS ha) b (hTS hb) d hd
    · rw [mem_filter]
      exact ⟨hAP, hTS.trans hSA⟩
  calc _ ≤ _ := card_le_card hcover
    _ ≤ _ := card_biUnion_le
    _ = ∑ S ∈ ((range N).powersetCard (2 * h)).filter (fun S => SqDiffFree S),
          Nat.choose (N - 2 * h) (r - 2 * h) := by
        refine sum_congr rfl (fun S hS => ?_)
        obtain ⟨hSV, hSc⟩ := mem_powersetCard.1 (mem_filter.1 hS).1
        show (((range N).powersetCard r).filter (fun A => S ⊆ A)).card = _
        rw [card_filter_superset_nat (range N) S r hSV (by omega), card_range, hSc]
    _ = (((range N).powersetCard (2 * h)).filter (fun S => SqDiffFree S)).card *
          Nat.choose (N - 2 * h) (r - 2 * h) := by rw [sum_const, smul_eq_mul]

open Classical in
/-- **Strict majority of dense samples.** For `k ≥ 3` and `D = 2^(4k+5)` there is `m ≥ 2` such that
whenever `1 ≤ h`, `r = 4kh ≤ N`, `4 D m Q² ≤ N`, `4 D m² L < Q`, `0 < L` and `N ≤ L h`,
more than half of the `r`-subsets of `range N` contain no square-difference-free set of size `≥ 2h`. -/
theorem density_majority (k : ℕ) (hk : 3 ≤ k) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ N Q L h : ℕ, 1 ≤ h → 4 * k * h ≤ N →
      4 * 2 ^ (4 * k + 5) * m * Q ^ 2 ≤ N → 4 * 2 ^ (4 * k + 5) * m ^ 2 * L < Q → 0 < L →
      N ≤ L * h →
      ∃ Good : Finset (Finset ℕ), Good ⊆ (range N).powersetCard (4 * k * h) ∧
        ((range N).powersetCard (4 * k * h)).card < 2 * Good.card ∧
        ∀ A ∈ Good, ∀ S ⊆ A, 2 * h ≤ S.card → ¬ SqDiffFree S := by
  obtain ⟨m, hm2, hm⟩ := independent_count (2 ^ (4 * k + 5)) (Nat.two_pow_pos _)
  refine ⟨m, hm2, ?_⟩
  intro N Q L h hh hrN hNQ hQL hL hNLh
  have hI := hm N Q L h hNQ hQL hL hNLh
  have h2r : 2 * h ≤ 4 * k * h := Nat.mul_le_mul_right h (by omega)
  have hBad := bad_card_le N (4 * k * h) h h2r
  have hnum := choose_ratio k h N (by omega) hrN
  have hP : ((range N).powersetCard (4 * k * h)).card = N.choose (4 * k * h) := by
    rw [card_powersetCard, card_range]
  have hPpos : 0 < N.choose (4 * k * h) := Nat.choose_pos hrN
  have h4 : 4 ≤ 4 ^ h :=
    calc (4 : ℕ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  have hB4 : 4 * (((range N).powersetCard (4 * k * h)).filter
        (fun A => ¬ ∀ S ⊆ A, 2 * h ≤ S.card → ¬ SqDiffFree S)).card ≤ N.choose (4 * k * h) :=
    calc _ ≤ 4 ^ h * (((range N).powersetCard (4 * k * h)).filter
            (fun A => ¬ ∀ S ⊆ A, 2 * h ≤ S.card → ¬ SqDiffFree S)).card :=
          Nat.mul_le_mul_right _ h4
      _ ≤ 4 ^ h * ((((range N).powersetCard (2 * h)).filter (fun S => SqDiffFree S)).card *
            Nat.choose (N - 2 * h) (4 * k * h - 2 * h)) := Nat.mul_le_mul_left _ hBad
      _ ≤ 4 ^ h * (N.choose h * (N / 2 ^ (4 * k + 5)).choose h *
            Nat.choose (N - 2 * h) (4 * k * h - 2 * h)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hI)
      _ ≤ _ := hnum
  refine ⟨((range N).powersetCard (4 * k * h)).filter
      (fun A => ∀ S ⊆ A, 2 * h ≤ S.card → ¬ SqDiffFree S), filter_subset _ _, ?_,
    fun A hA => (mem_filter.1 hA).2⟩
  have hsplit : (range N).powersetCard (4 * k * h) ⊆
      ((range N).powersetCard (4 * k * h)).filter
          (fun A => ∀ S ⊆ A, 2 * h ≤ S.card → ¬ SqDiffFree S) ∪
        ((range N).powersetCard (4 * k * h)).filter
          (fun A => ¬ ∀ S ⊆ A, 2 * h ≤ S.card → ¬ SqDiffFree S) := by
    intro A hA
    rw [mem_union, mem_filter, mem_filter]
    by_cases hc : ∀ S ⊆ A, 2 * h ≤ S.card → ¬ SqDiffFree S
    · exact Or.inl ⟨hA, hc⟩
    · exact Or.inr ⟨hA, hc⟩
  have hc := (card_le_card hsplit).trans (card_union_le _ _)
  omega

end Alweiss
