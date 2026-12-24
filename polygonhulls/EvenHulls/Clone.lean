module

public import EvenHulls.Common

@[expose] public section
noncomputable section
namespace EvenHulls
open Finset
variable {ι : Type*} (L : ι → ℝ) (K : ι → ι → ℝ)

/-- Freeze a supporting linear functional at each initial gap. -/
def cloneScore (S : Finset ι) (c : ι → ℕ) : ℝ :=
  ∑ i ∈ S, (c i : ℝ) * (L i + ∑ j ∈ S, (c j : ℝ) * K i j)

def cloneMarginal (S : Finset ι) (c : ι → ℕ) (i : ι) : ℝ :=
  L i + 2 * ∑ j ∈ S, (c j : ℝ) * K i j

variable (symmK : ∀ i j, K i j = K j i) (diag : ∀ i, K i i = 0)
include symmK diag in
theorem cloneScore_insert [DecidableEq ι] {S : Finset ι} {i : ι}
    (hi : i ∉ S) (c : ι → ℕ) :
    cloneScore L K (insert i S) c =
      cloneScore L K S c + c i * cloneMarginal L K S c i := by
  unfold cloneScore cloneMarginal
  rw [sum_insert hi, sum_insert hi, diag, mul_zero, zero_add]
  have h : ∀ j, (c j : ℝ) * (L j + ∑ k ∈ insert i S, (c k : ℝ) * K j k) =
      (c j : ℝ) * (L j + ∑ k ∈ S, (c k : ℝ) * K j k) + c i * (c j * K i j) := by
    intro j
    rw [sum_insert hi, symmK j i]
    ring
  simp_rw [h]
  rw [sum_add_distrib, ← mul_sum]
  ring

omit symmK diag in
theorem cloneScore_congr {S : Finset ι} {c d : ι → ℕ}
    (h : ∀ i ∈ S, c i = d i) : cloneScore L K S c = cloneScore L K S d := by
  apply sum_congr rfl
  intro i hi
  rw [h i hi]
  congr 2
  exact sum_congr rfl fun j hj => by rw [h j hj]

include symmK diag in
private theorem transfer [DecidableEq ι] {S : Finset ι} {i j : ι}
    (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j) (hk : K i j = 0) (c : ι → ℕ)
    (hm : cloneMarginal L K S c i ≤ cloneMarginal L K S c j) :
    ∃ d : ι → ℕ, (∑ x ∈ insert j S, d x) = ∑ x ∈ insert i (insert j S), c x ∧
      cloneScore L K (insert i (insert j S)) c ≤ cloneScore L K (insert j S) d := by
  let d := Function.update c j (c i + c j)
  have he : ∀ x ∈ S, c x = d x := fun x hx =>
    (Function.update_of_ne (show x ≠ j by rintro rfl; contradiction) _ _).symm
  have hd : d j = c i + c j := Function.update_self ..
  have hi' : i ∉ insert j S := by simp [hi, hne]
  refine ⟨d, ?_, ?_⟩
  · rw [sum_insert hi', sum_insert hj, sum_insert hj, hd, sum_congr rfl he, add_assoc]
  have he' : cloneMarginal L K S d j = cloneMarginal L K S c j := by
    unfold cloneMarginal
    congr 2
    exact sum_congr rfl fun x hx => by rw [he x hx]
  have hf : cloneMarginal L K (insert j S) c i = cloneMarginal L K S c i := by
    simp [cloneMarginal, sum_insert hj, hk]
  rw [cloneScore_insert L K symmK diag hi', cloneScore_insert L K symmK diag hj,
    cloneScore_insert L K symmK diag hj, cloneScore_congr L K he, he', hf, hd, Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (c i))]

include symmK diag in
theorem clone_reduce (S : Finset ι) (c : ι → ℕ) :
    ∃ T ⊆ S, ∃ d : ι → ℕ, (∀ i ∈ T, 0 < d i) ∧
      (∑ i ∈ T, d i) = ∑ i ∈ S, c i ∧ cloneScore L K S c ≤ cloneScore L K T d ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → K i j ≠ 0 := by
  classical
  induction S using Finset.strongInductionOn generalizing c with
  | _ S ih =>
    have step : ∀ U : Finset ι, U ⊂ S → ∀ f : ι → ℕ, (∑ i ∈ U, f i) = ∑ i ∈ S, c i →
        cloneScore L K S c ≤ cloneScore L K U f →
        ∃ T ⊆ S, ∃ d : ι → ℕ, (∀ i ∈ T, 0 < d i) ∧
          (∑ i ∈ T, d i) = ∑ i ∈ S, c i ∧ cloneScore L K S c ≤ cloneScore L K T d ∧
          ∀ i ∈ T, ∀ j ∈ T, i ≠ j → K i j ≠ 0 := by
      intro U hu f hf hs
      obtain ⟨T, ht, d, hp, he, hl, hk⟩ := ih U hu f
      exact ⟨T, ht.trans hu.1, d, hp, he.trans hf, hs.trans hl, hk⟩
    by_cases hp : ∀ i ∈ S, 0 < c i
    · by_cases h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → K i j ≠ 0
      · exact ⟨S, Subset.rfl, c, hp, rfl, le_rfl, h⟩
      push Not at h
      obtain ⟨i, hi, j, hj, hn, hk⟩ := h
      let U := (S.erase i).erase j
      have hi' : i ∉ U := by simp [U]
      have hj' : j ∉ U := by simp [U]
      have e : insert j U = S.erase i := insert_erase (mem_erase.mpr ⟨hn.symm, hj⟩)
      have e' : insert i (insert j U) = S := by rw [e, insert_erase hi]
      rcases le_total (cloneMarginal L K U c i) (cloneMarginal L K U c j) with hle|hle
      · obtain ⟨f, hf, hs⟩ := transfer L K symmK diag hi' hj' hn hk c hle
        rw [e'] at hf hs
        exact step _ (e.symm ▸ erase_ssubset hi : insert j U ⊂ S) f hf hs
      · obtain ⟨f, hf, hs⟩ := transfer L K symmK diag hj' hi' hn.symm ((symmK j i).trans hk) c hle
        rw [insert_comm, e'] at hf hs
        apply step _ _ f hf hs
        rw [← e', insert_comm]
        exact ssubset_insert (by simp [hn.symm, hj'])
    · push Not at hp
      obtain ⟨i, hi, hz⟩ := hp
      have hz' : c i = 0 := by omega
      apply step _ (erase_ssubset hi) c
      · simpa [hz'] using (add_sum_erase S c hi)
      · have he := cloneScore_insert L K symmK diag (notMem_erase i S) c
        rw [insert_erase hi, hz', Nat.cast_zero, zero_mul, add_zero] at he
        exact he.le

/-- Pairwise intersecting distinct labels form a star or precisely three
labels on three gaps. The triangle is returned in increasing gap order. -/
theorem clone_classify (S : Finset ι) (a b : ι → ℕ)
    (hlt : ∀ i ∈ S, a i < b i)
    (hu : ∀ i ∈ S, ∀ j ∈ S, a i = a j → b i = b j → i = j)
    (hm : ∀ i ∈ S, ∀ j ∈ S, a i = a j ∨ a i = b j ∨ b i = a j ∨ b i = b j) :
    (∃ g, ∀ i ∈ S, g = a i ∨ g = b i) ∨
    (∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, a i = a j ∧ b i = a k ∧ b j = b k ∧
      ∀ x ∈ S, x = i ∨ x = j ∨ x = k) := by
  classical
  by_cases hs : S.Nonempty
  case neg => exact Or.inl ⟨0, fun i hi => (hs ⟨i, hi⟩).elim⟩
  by_cases h : ∃ g, ∀ i ∈ S, g = a i ∨ g = b i
  · exact .inl h
  push Not at h
  obtain ⟨p, hp⟩ := hs
  obtain ⟨q, hq, hq₁, hq₂⟩ := h (a p)
  obtain ⟨r, hr, hr₁, hr₂⟩ := h (b p)
  have hex : ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, a i = a j ∧ b i = a k ∧ b j = b k := by
    have hpq := hm p hp q hq
    have hpr := hm p hp r hr
    have hqr := hm q hq r hr
    have hp' := hlt p hp
    have hq' := hlt q hq
    have hr' := hlt r hr
    by_cases h₁ : a q = b p
    · exact ⟨p, hp, r, hr, q, hq, by omega, by omega, by omega⟩
    by_cases h₂ : a r = a p
    · exact ⟨r, hr, p, hp, q, hq, by omega, by omega, by omega⟩
    exact ⟨r, hr, q, hq, p, hp, by omega, by omega, by omega⟩
  obtain ⟨i, hi, j, hj, k, hk, h₁, h₂, h₃⟩ := hex
  refine .inr ⟨i, hi, j, hj, k, hk, h₁, h₂, h₃, ?_⟩
  intro x hx
  have hx₁ := hm x hx i hi
  have hx₂ := hm x hx j hj
  have hx₃ := hm x hx k hk
  have hi' := hlt i hi
  have hk' := hlt k hk
  have hx' := hlt x hx
  have he : (a x = a i ∧ b x = b i) ∨ (a x = a j ∧ b x = b j) ∨
      (a x = a k ∧ b x = b k) := by omega
  rcases he with h|h|h
  · exact .inl (hu x hx i hi h.1 h.2)
  · exact .inr (.inl (hu x hx j hj h.1 h.2))
  · exact .inr (.inr (hu x hx k hk h.1 h.2))

end EvenHulls
