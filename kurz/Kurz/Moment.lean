module

public import Kurz.Spectral

public noncomputable section
namespace Kurz
open Finset
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module F V] [Fintype V]
  {S : Finset V} {d r : ℕ}

theorem space_character (K : Space V) (ξ : Dual V) :
    walsh (ind (pts K)) ξ = 0 ∨ walsh (ind (pts K)) ξ = (pts K).card := by
  rw [walsh, point_sum]
  by_cases h : ∀ x ∈ pts K, ξ x = 0
  · right
    rw [sum_congr (g := fun _ => (1 : ℝ)) rfl (fun x hx => by simp [chi,h x hx])]
    simp
  push Not at h
  obtain ⟨x,hx,hn⟩ := h
  have hK := (mem_filter.mp hx).2
  have he : ∑ y ∈ pts K, chi ξ y = ∑ y ∈ pts K, chi ξ (y+x) := by
    symm
    apply sum_equiv (Equiv.addRight x) _ (fun _ _ => rfl)
    intro y
    simp [pts, K.add_mem_iff_left hK]
  simp_rw [sign_product, show chi ξ x = -1 by simp [chi,hn], ← sum_mul] at he
  left; linarith

private theorem translate (f : V → ℝ) (u : V) (ξ : Dual V) :
    walsh (fun x => f (x+u)) ξ = walsh f ξ * chi ξ u := by
  unfold walsh
  rw [sum_mul]
  apply sum_equiv (Equiv.addRight u) (by simp)
  intro x _
  simp only [Equiv.coe_addRight, mul_assoc, ← sign_product, add_assoc, binary_cancel, add_zero]

variable [Fintype (Dual V)]

theorem kernel_moment (ho : Orth (V := V)) (hs : Spectrum S r d) : Moment S r d := by
  intro K
  let f := weight S d
  let N : ℝ := Fintype.card (Dual V)
  have hn : 0 < N := by unfold N; positivity
  have H : ∑ ξ, walsh f ξ ^ 2 * walsh (ind (pts K)) ξ =
      N * ∑ x, f x * ∑ u ∈ pts K, f (x + u) := by
    simp_rw [show ∀ ξ, walsh (ind (pts K)) ξ = ∑ u ∈ pts K, chi ξ u from
      fun ξ => point_sum _ _, mul_sum]
    rw [sum_comm]
    have ht (u : V) : (∑ ξ, walsh f ξ ^ 2 * chi ξ u) = N * ∑ x, f x * f (x+u) := by
      simpa only [translate, sq, mul_assoc] using bilinear_sum ho f (fun x => f (x+u))
    simp_rw [ht]
    rw [← mul_sum, sum_comm]
    simp_rw [mul_sum]
  have he : ∑ ξ, walsh f ξ * walsh (ind (pts K)) ξ = N * ∑ x ∈ pts K, f x := by
    simp_rw [mul_comm (walsh f _), bilinear_sum ho, point_sum]
    rfl
  apply le_of_mul_le_mul_left _ hn
  change N * (_ * ∑ x ∈ pts K, f x) ≤ N * ∑ x, f x * ∑ u ∈ pts K, f (x + u)
  rw [← H, mul_left_comm, ← he, mul_sum]
  apply sum_le_sum
  intro ξ _
  rw [← mul_assoc]
  have hm : 0 ≤ (scale r : ℝ) := by positivity
  apply mul_le_mul_of_nonneg_right _ (by rcases space_character K ξ with hh|hh <;> rw [hh]; positivity)
  rcases lattice_gap hm (hs.lattice ξ) with h0|ha
  · change walsh f ξ = 0 at h0
    simp [h0]
  calc
    _ ≤ (scale r : ℝ) * |walsh f ξ| := mul_le_mul_of_nonneg_left (le_abs_self _) hm
    _ ≤ |walsh f ξ| * |walsh f ξ| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
    _ = _ := by rw [← sq, sq_abs]

theorem residual_exact (ho : Orth (V := V)) (hs : Spectrum S r d) : Exactness S r d := by
  intro C hk hl x
  let f (y : V) := weight S d y - ∑ K ∈ C, ind (pts K) y
  have hz (ξ : Dual V) : walsh f ξ = 0 := by
    have he : walsh f ξ = walsh (weight S d) ξ - ∑ K ∈ C, walsh (ind (pts K)) ξ := by
      simp only [f,walsh, sub_mul, sum_sub_distrib, sum_mul]
      rw [sum_comm (s := univ) (t := C)]
    have hk' (K : Space V) (hK : K ∈ C) :
        ∃ n : ℤ, walsh (ind (pts K)) ξ = (scale r : ℝ) * n := by
      rcases space_character K ξ with h0|h1
      · exact ⟨0, by simp [h0]⟩
      obtain ⟨m,hm⟩ := hk K hK
      exact ⟨m, by rw [h1, hm]; push_cast; rfl⟩
    choose! n hn using hk'
    obtain ⟨z, hZ⟩ := hs.lattice ξ
    have hlat : ∃ a : ℤ, walsh f ξ = (scale r : ℝ) * a := by
      refine ⟨z - ∑ K ∈ C, n K, ?_⟩
      rw [he, hZ, sum_congr rfl hn]
      push_cast
      rw [mul_sub, mul_sum]
    refine (lattice_gap (by positivity) hlat).resolve_right (not_le.mpr ?_)
    apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
    simpa only [abs_mul, sign_abs, mul_one, f] using hl
  have hh := invert_sum ho f x
  simp only [hz,zero_mul,sum_const_zero] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left (by positivity))
end Kurz
