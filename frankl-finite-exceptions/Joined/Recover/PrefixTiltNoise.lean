module

public import Joined.Recover.MedianWeights
public import Joined.Recover.RankRampComparison

@[expose] public section

open Finset Classical

namespace Window.Recover

noncomputable def prefixTiltNoise (a : Parameters) (G : Finset ℕ) (p : G → ℝ)
    (M : ℕ) (X : Row a.n) : ℝ :=
  (∑ j : G, p j*centeredAtWidth a X j.val)-centeredAtWidth a X M

private theorem centered_label_sum {n : ℕ} (A : Row n) (f : Fin n → ℝ) (R : ℝ) :
    (∑ x, f x*((if x ∈ A then 1 else 0 : ℝ)-1/R)) =
      (∑ x ∈ A, f x)-(∑ x, f x)/R := by
  classical
  simp_rw [mul_sub, mul_ite, mul_one, mul_zero]
  rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul,div_eq_mul_inv,one_mul]
  ring

set_option maxHeartbeats 1200000 in
/-- The noise in (10.8) is exactly the difference of the local weighted
totals plus their deterministic centering term. -/
theorem prefix_tilt_noise_split {a : Parameters} {M : ℕ} (hM : M ≤ a.n)
    (G : Finset ℕ) (p : G → ℝ) (hG : ∀ j ∈ G, j ≤ a.n)
    (hP : ∑ j, p j=1) (A : Row M) (B : Row (a.n-M)) :
    let φ (x : Fin M) := leftPrefixWeight G p x.val
    let ψ (x : Fin (a.n-M)) := rightPrefixWeight G p (M+x.val)
    prefixTiltNoise a G p M (splitRow hM A B) =
      (∑ x ∈ B, ψ x)-(∑ x ∈ A, φ x)+((∑ x, φ x)-(∑ x, ψ x))/(a.r : ℝ) := by
  classical
  dsimp only
  let X := splitRow hM A B
  let φ (x : Fin M) := leftPrefixWeight G p x.val
  let ψ (x : Fin (a.n-M)) := rightPrefixWeight G p (M+x.val)
  have hLeft (x : Fin M) : Fin.castLEEmb hM x ∈ X ↔ x ∈ A := by
    unfold X splitRow
    rw [mem_union,mem_map]
    have hnot : Fin.castLEEmb hM x ∉ B.map (suffixEmbedding hM) := by
      intro hx
      obtain ⟨y,_,he⟩ := mem_map.mp hx
      have he' := congrArg Fin.val he
      change M+y.val=x.val at he'
      have := x.isLt
      omega
    simp only [hnot,or_false]
    constructor
    · rintro ⟨y,hy,hy'⟩
      exact (Fin.castLEEmb hM).injective hy' ▸ hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  have hRight (x : Fin (a.n-M)) : suffixEmbedding hM x ∈ X ↔ x ∈ B := by
    unfold X splitRow
    rw [mem_union]
    have hnot : suffixEmbedding hM x ∉ A.map (Fin.castLEEmb hM) := by
      intro hx
      obtain ⟨y,_,he⟩ := mem_map.mp hx
      have he' := congrArg Fin.val he
      change y.val=M+x.val at he'
      have := y.isLt
      omega
    simp only [hnot,false_or,mem_map]
    constructor
    · rintro ⟨y,hy,hy'⟩
      exact (suffixEmbedding hM).injective hy' ▸ hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  have hψ : (∑ x : Fin a.n, if M ≤ x.val then
        rightPrefixWeight G p x.val*((if x ∈ X then 1 else 0 : ℝ)-1/a.r) else 0) =
      ∑ x : Fin (a.n-M), ψ x*((if x ∈ B then 1 else 0 : ℝ)-1/a.r) := by
    rw [← sum_filter]
    have he : ((univ : Finset (Fin a.n)).filter (fun x => M ≤ x.val)) =
        (initialSegment a.n M)ᶜ := by ext x; simp [mem_initialSegment,not_lt]
    rw [he,← map_right_univ hM,sum_map]
    apply sum_congr rfl
    intro x _
    rw [if_congr (hRight x) rfl rfl]
    rfl
  have hφ : (∑ x : Fin a.n, if x.val < M then
        leftPrefixWeight G p x.val*((if x ∈ X then 1 else 0 : ℝ)-1/a.r) else 0) =
      ∑ x : Fin M, φ x*((if x ∈ A then 1 else 0 : ℝ)-1/a.r) := by
    rw [← sum_filter]
    change (∑ x ∈ initialSegment a.n M,
      leftPrefixWeight G p x.val*((if x ∈ X then 1 else 0 : ℝ)-1/a.r)) = _
    rw [← map_left_univ hM,sum_map]
    apply sum_congr rfl
    intro x _
    rw [if_congr (hLeft x) rfl rfl]
    rfl
  have he := prefix_price_identity a X M hM G hG p hP
  change prefixTiltNoise a G p M X =
    (∑ x : Fin a.n, if M ≤ x.val then
      rightPrefixWeight G p x.val*((if x ∈ X then 1 else 0 : ℝ)-1/a.r) else 0) -
    ∑ x : Fin a.n, if x.val < M then
      leftPrefixWeight G p x.val*((if x ∈ X then 1 else 0 : ℝ)-1/a.r) else 0 at he
  rw [he,hψ,hφ,centered_label_sum,centered_label_sum]
  change _ = (∑ x ∈ B, ψ x)-(∑ x ∈ A, φ x)+
    ((∑ x, φ x)-(∑ x, ψ x))/(a.r : ℝ)
  ring

end Window.Recover
