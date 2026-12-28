module

public import FixedProof.Last.Exchange

@[expose] public section

/-! Lemma 25: `Pr(f(X) ≠ f(X')) ≤ C s / √M` for two uniform sets that differ by `s` exchanges on either side. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m d : ℕ}

/-- the variance of the score `Σ_u sign (v - u)` is at most `4 a (M - a) M` -/
theorem score_sq {I : Finset (Fin n)} (hI : IsSide n m I) {A : Finset (Fin n)} (h2 : 2 ≤ I.card) :
    avg n m (fun σ => (∑ v ∈ I, (∑ u ∈ I, sg u v) * on v (σ • A)) ^ 2) ≤
      2 * I.card * (((A ∩ I).card : ℝ) * (I.card - (A ∩ I).card)) := by
  set c : Fin n → ℝ := fun v => ∑ u ∈ I, sg u v
  have hc : ∑ z ∈ I, c z = 0 := by
    have : ∑ z ∈ I, c z = -∑ z ∈ I, c z := by
      calc ∑ z ∈ I, ∑ u ∈ I, sg u z = ∑ u ∈ I, ∑ z ∈ I, sg u z := sum_comm
        _ = _ := by rw [← sum_neg_distrib]; refine sum_congr rfl fun u _ => ?_
                    rw [← sum_neg_distrib]; exact sum_congr rfl fun z _ => sg_anti _ _
    linarith
  have hM : (2 : ℝ) ≤ I.card := by exact_mod_cast h2
  have cb : ∀ v, c v ^ 2 ≤ (I.card : ℝ) ^ 2 := fun v => by
    rw [← sq_abs]
    have : |c v| ≤ I.card := by
      calc |c v| ≤ ∑ u ∈ I, |sg u v| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u ∈ I, (1 : ℝ) := sum_le_sum fun u _ => sg_abs u v
        _ = _ := by simp
    gcongr
  have cs : ∑ z ∈ I, c z * c z ≤ (I.card : ℝ) ^ 3 := by
    calc _ ≤ ∑ _z ∈ I, (I.card : ℝ) ^ 2 := sum_le_sum fun z _ => by rw [← sq]; exact cb z
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have e : ∀ σ ∈ sides n m, ∑ v ∈ I, c v * on v (σ • A) = lin c (σ • (A ∩ I)) := fun σ hσ => by
    unfold on lin
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]; congr 1
    rw [smul_inter', smul_side hI hσ]; ext x; simp [and_comm]
  have h := cov_side hI (inter_subset_right (s₁ := A) (s₂ := I)) (c := c) hc
  have aM : ((A ∩ I).card : ℝ) ≤ I.card := by exact_mod_cast card_le_card inter_subset_right
  have a0 : (0 : ℝ) ≤ (A ∩ I).card := by positivity
  have q0 : 0 ≤ ((A ∩ I).card : ℝ) * (I.card - (A ∩ I).card) := mul_nonneg a0 (by linarith)
  have e2 : avg n m (fun σ => (∑ v ∈ I, c v * on v (σ • A)) ^ 2) = avg n m (fun σ => lin c (σ • (A ∩ I)) * lin c (σ • (A ∩ I))) :=
    avg_congr fun σ hσ => by rw [e σ hσ, sq]
  change avg n m (fun σ => (∑ v ∈ I, c v * on v (σ • A)) ^ 2) ≤ _
  rw [e2]
  set V := avg n m fun σ => lin c (σ • (A ∩ I)) * lin c (σ • (A ∩ I))
  have V0 : 0 ≤ V := avg_nonneg fun σ _ => mul_self_nonneg _
  have h3 : (I.card : ℝ) * (I.card - 1) * V ≤ ((A ∩ I).card : ℝ) * (I.card - (A ∩ I).card) * (I.card : ℝ) ^ 3 := by
    rw [h]; gcongr
  have M0 : (0 : ℝ) < I.card := by linarith
  have h4 : (I.card : ℝ) ^ 2 / 2 * V ≤ (I.card : ℝ) ^ 2 / 2 * (2 * I.card * (((A ∩ I).card : ℝ) * (I.card - (A ∩ I).card))) := by
    calc _ ≤ (I.card : ℝ) * (I.card - 1) * V := by gcongr; nlinarith
      _ ≤ _ := h3
      _ = _ := by ring
  exact le_of_mul_le_mul_left h4 (by positivity)

theorem avg_abs_le (f : Equiv.Perm (Fin n) → ℝ) {B : ℝ} (hB : 0 ≤ B) (h : avg n m (fun σ => f σ ^ 2) ≤ B ^ 2) :
    avg n m (fun σ => |f σ|) ≤ B := by
  have h1 := avg_sq_le (m := m) fun σ => |f σ|
  simp only [sq_abs] at h1
  exact le_of_sq_le_sq (h1.trans h) hB

/-- a single exchange -/
theorem exchange_one {I : Finset (Fin n)} (hI : IsSide n m I) {f : Finset (Fin n) → ℝ} (hf : Up I f)
    (h01 : ∀ X, 0 ≤ f X ∧ f X ≤ 1) {A : Finset (Fin n)} {x y : Fin n} (hx : x ∈ I) (hy : y ∈ I) (hxA : x ∈ A) (hyA : y ∉ A)
    {κ : ℝ} (hκ : 0 < κ) (hA : κ * (I.card : ℝ) ^ 2 ≤ ((A ∩ I).card : ℝ) * (I.card - (A ∩ I).card)) :
    avg n m (fun σ => |f (σ • (Equiv.swap x y • A)) - f (σ • A)|) ≤ 6 / √(κ * I.card) := by
  classical
  have hxy : x ≠ y := fun e => hyA (e ▸ hxA)
  have h2 : 2 ≤ I.card := by
    have : ({x, y} : Finset (Fin n)) ⊆ I := by intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    have := card_le_card this; rwa [card_pair hxy] at this
  have M0 : (0 : ℝ) < I.card := by exact_mod_cast (by omega : 0 < I.card)
  set D := avg n m fun σ => |f (σ • (Equiv.swap x y • A)) - f (σ • A)|
  set Q := ((A ∩ I).card : ℝ) * (I.card - (A ∩ I).card)
  have Q0 : 0 < Q := lt_of_lt_of_le (by positivity) hA
  have cI : ((I \ A).card : ℝ) = I.card - (A ∩ I).card := by
    have := card_sdiff_add_card_inter I A
    rw [inter_comm] at this; rw [← this]; push_cast; ring
  -- every pair gives `D`
  have same : ∀ p ∈ A ∩ I, ∀ q ∈ I \ A, avg n m (fun σ => |f (Equiv.swap (σ p) (σ q) • σ • A) - f (σ • A)|) = D := fun p hp q hq => by
    obtain ⟨hp1, hp2⟩ := mem_inter.mp hp
    obtain ⟨hq1, hq2⟩ := mem_sdiff.mp hq
    -- a permutation that keeps `A` and takes `x, y` to `p, q`
    have hπ : Equiv.swap x p * Equiv.swap y q ∈ sides n m :=
      (sides n m).mul_mem (swap_mem ((side_iff hI hx).mp hp2)) (swap_mem ((side_iff hI hy).mp hq1))
    set π := Equiv.swap x p * Equiv.swap y q
    have πA : π • A = A := by
      rw [mul_smul, swap_smul_same (by tauto : y ∈ A ↔ q ∈ A), swap_smul_same (by tauto : x ∈ A ↔ p ∈ A)]
    have ne1 : x ≠ q := fun e => hq2 (e ▸ hxA)
    have ne2 : p ≠ q := fun e => hq2 (e ▸ hp1)
    have ne3 : p ≠ y := fun e => hyA (e ▸ hp1)
    have πx : π x = p := by
      simp only [π, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hxy ne1, Equiv.swap_apply_left]
    have πy : π y = q := by
      simp only [π, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ne1.symm ne2.symm]
    refine Eq.trans ?_ (avg_mul_right hπ fun σ => |f (σ • (Equiv.swap x y • A)) - f (σ • A)|)
    refine avg_congr fun σ _ => ?_
    have e1 : (σ * π) • A = σ • A := by rw [mul_smul, πA]
    have e2 : (σ * π) • (Equiv.swap x y • A) = Equiv.swap (σ p) (σ q) • σ • A := by
      rw [← mul_smul, Equiv.mul_swap_eq_swap_mul, mul_smul, e1]
      simp only [Equiv.Perm.mul_apply, πx, πy]
    rw [e1, e2]
  have low : Q * D ≤ avg n m (fun σ => ∑ u ∈ I, ∑ v ∈ I, |f (Equiv.swap u v • σ • A) - f (σ • A)|) := by
    calc Q * D = ∑ p ∈ A ∩ I, ∑ q ∈ I \ A, avg n m (fun σ => |f (Equiv.swap (σ p) (σ q) • σ • A) - f (σ • A)|) := by
          rw [sum_congr rfl fun p hp => sum_congr rfl fun q hq => same p hp q hq]
          simp only [sum_const, nsmul_eq_mul]; rw [cI]; ring
      _ = avg n m (fun σ => ∑ p ∈ A ∩ I, ∑ q ∈ I \ A, |f (Equiv.swap (σ p) (σ q) • σ • A) - f (σ • A)|) := by simp only [avg_sum]
      _ ≤ _ := avg_mono fun σ hσ => by
        rw [← sum_side hI hσ fun u => ∑ v ∈ I, |f (Equiv.swap u v • σ • A) - f (σ • A)|]
        refine (sum_le_sum fun p _ => ?_).trans (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ =>
          sum_nonneg fun _ _ => abs_nonneg _)
        rw [← sum_side hI hσ fun v => |f (Equiv.swap (σ p) v • σ • A) - f (σ • A)|]
        exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => abs_nonneg _
  have up := (low.trans (pairs_le hI hf h01 A)).trans (mul_le_mul_of_nonneg_left
    (avg_abs_le (B := √(2 * I.card * Q)) _ (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (by positivity)]; exact score_sq hI h2)) (by norm_num))
  have D0 : 0 ≤ D := avg_nonneg fun σ _ => abs_nonneg _
  have sq1 : (Q * D) ^ 2 ≤ 32 * I.card * Q := by
    calc _ ≤ (4 * √(2 * I.card * Q)) ^ 2 := by gcongr
      _ = 16 * (√(2 * I.card * Q)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]; ring
  have sq2 : Q * D ^ 2 ≤ 32 * I.card := le_of_mul_le_mul_left (by linarith [sq1, (by ring : (Q * D) ^ 2 = Q * (Q * D ^ 2))] : Q * (Q * D ^ 2) ≤ Q * (32 * I.card)) Q0
  have sq3 : κ * I.card * D ^ 2 ≤ 32 := by
    refine le_of_mul_le_mul_left (?_ : (I.card : ℝ) * (κ * I.card * D ^ 2) ≤ I.card * 32) M0
    calc _ = κ * (I.card : ℝ) ^ 2 * D ^ 2 := by ring
      _ ≤ Q * D ^ 2 := by gcongr
      _ ≤ _ := by linarith
  rw [le_div_iff₀ (by positivity)]
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith

/-- Lemma 25 on one side: `X = σ A`, `X' = σ A'`, where `A`, `A'` have the same size and differ on the side `I` only -/
theorem exchange_side {I : Finset (Fin n)} (hI : IsSide n m I) {f : Finset (Fin n) → ℝ} (hf : Up I f)
    (h01 : ∀ X, 0 ≤ f X ∧ f X ≤ 1) {κ : ℝ} (hκ : 0 < κ) : ∀ (s : ℕ) (A A' : Finset (Fin n)), (A \ A').card = s → A.card = A'.card →
    A \ A' ⊆ I → A' \ A ⊆ I → κ * (I.card : ℝ) ^ 2 ≤ ((A ∩ I).card : ℝ) * (I.card - (A ∩ I).card) →
    avg n m (fun σ => |f (σ • A) - f (σ • A')|) ≤ s * (6 / √(κ * I.card)) := by
  intro s
  induction s with
  | zero =>
    intro A A' hs hc _ _ _
    have h1 : A ⊆ A' := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hs)
    have h2 := eq_of_subset_of_card_le h1 hc.ge
    subst h2; simp [avg_const]
  | succ s ih =>
    intro A A' hs hc h1 h2 hA
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (A \ A').card)
    have hs' : (A' \ A).card = s + 1 := by rw [card_sdiff_comm hc.symm, hs]
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (A' \ A).card)
    have hxI := h1 hx; have hyI := h2 hy
    rw [mem_sdiff] at hx hy
    have hxy : x ≠ y := fun e => hy.2 (e ▸ hx.1)
    set B := Equiv.swap x y • A with hB
    have eB : B = insert y (A.erase x) := swap_smul hx.1 hy.2
    have b1 : B \ A' = (A \ A').erase x := by
      rw [eB]; ext z; simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | h, h'⟩
        · exact absurd hy.1 h'
        · exact ⟨h.1, h.2, h'⟩
      · rintro ⟨h, h', h''⟩; exact ⟨.inr ⟨h, h'⟩, h''⟩
    have b2 : A' \ B ⊆ A' \ A := by
      rw [eB]; intro z; simp only [mem_sdiff, mem_insert, mem_erase]
      rintro ⟨h, h'⟩; push Not at h'
      refine ⟨h, fun hz => ?_⟩
      have := h'.2
      rcases eq_or_ne z x with rfl | hzx
      · exact hx.2 h
      · exact this hzx hz
    have b3 : B ∩ I = Equiv.swap x y • (A ∩ I) := by
      rw [smul_inter', smul_side hI (swap_mem ((side_iff hI hxI).mp hyI))]
    have b4 : (B ∩ I).card = (A ∩ I).card := by rw [b3, card_smul']
    have g1 := exchange_one hI hf h01 hxI hyI hx.1 hy.2 hκ hA
    have g2 := ih B A' (by rw [b1, card_erase_of_mem (mem_sdiff.mpr hx), hs]; rfl) (by rw [hB, card_smul', hc])
      (by rw [b1]; exact (erase_subset _ _).trans h1) (b2.trans h2) (by rw [b4]; exact hA)
    calc _ ≤ avg n m (fun σ => |f (σ • B) - f (σ • A)| + |f (σ • B) - f (σ • A')|) := avg_mono fun σ _ => by
          rw [abs_sub_comm (f (σ • B)) (f (σ • A))]; exact abs_sub_le _ _ _
      _ ≤ 6 / √(κ * I.card) + s * (6 / √(κ * I.card)) := by rw [avg_add]; exact add_le_add g1 g2
      _ = _ := by push_cast; ring

end Last
