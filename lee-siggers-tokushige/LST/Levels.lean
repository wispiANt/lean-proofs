module

public import LST.Bands

@[expose] public section

namespace LST
open Finset
variable {n i j K s : ℕ} {p z x y u U W : ℝ} {A B : Family n}

theorem threshold_mass (p : ℝ) (hi : i ≤ n) :
    μ p (threshold n (n-i)) = H p n i := by
  unfold μ H
  have maps : ∀ a ∈ threshold n (n-i), n-a.card ∈ range (i+1) := by
    intro a ha
    rw [mem_threshold] at ha
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  have hkn : k ≤ n := by omega
  have fiber : (threshold n (n-i)).filter (fun a => n-a.card = k) =
      (univ : Point n).powersetCard (n-k) := by
    ext a
    rw [mem_filter,mem_threshold,mem_powersetCard_univ]
    have : a.card ≤ n := by simpa using card_le_univ a
    omega
  rw [fiber]
  calc
    _ = ∑ _a ∈ (univ : Point n).powersetCard (n-k), p^(n-k) * (1-p)^k := by
      refine sum_congr rfl fun a ha => ?_
      rw [mem_powersetCard_univ.mp ha,Nat.sub_sub_self hkn]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin,
        Nat.choose_symm hkn,mul_assoc]

theorem lower_mass (p : ℝ) (hi : i ≤ n) :
    μ p (threshold n (n-i+1)) = H p n i - atom p n i := by
  cases i with
  | zero =>
    have e : threshold n (n-0+1) = ∅ := by
      ext a
      have : a.card ≤ n := by simpa using a.card_le_univ
      simp [this]
    rw [e]; simp [μ,H,atom]
  | succ i =>
    rw [show n-(i+1)+1 = n-i by omega,threshold_mass p (by omega : i ≤ n),H_step]
    ring

theorem μ_bounds (hp : 0 < p) (hq : p < 1) (A : Family n) : 0 ≤ μ p A ∧ μ p A ≤ 1 := by
  simpa using mass_bounds hp hq univ A

theorem μ_mono (hp : 0 < p) (hq : p < 1) (h : A ⊆ B) : μ p A ≤ μ p B := by
  have : 0 < 1-p := by linarith
  exact sum_le_sum_of_subset_of_nonneg h (by intros; positivity)

theorem μ_min (hp : 0 < p) (hq : p < 1) (ha : Increasing A) (hn : A.Nonempty) :
    p^n ≤ μ p A := by
  obtain ⟨a,ha'⟩ := hn
  have e := μ_mono hp hq (singleton_subset_iff.mpr (ha a ha' univ (subset_univ _)))
  simpa [μ] using e

theorem jump_level (hp : 0 < p) (hq : p < 1) (he : Extends A B) (hb : Increasing B)
    (hne : ∅ ∉ A) (hi : i < n) (hx : μ p A ≤ level p n i u) :
    μ p B ≤ level p n (i+1) u ∧
    (μ p B = level p n (i+1) u → μ p A = level p n i u ∧
      ∃ j, B = threshold n j ∧ A = threshold n (j+1)) := by
  have h := jump hp hq he hne hb (n-i) (by omega)
  dsimp only at h
  rw [threshold_mass p hi.le,lower_mass p hi.le,
    show (n:ℝ)+1-↑(n-i) = (i:ℝ)+1 by rw [Nat.cast_sub hi.le];ring] at h
  have eq : ((i:ℝ)+1)*p*level p n (i+1) u - (↑(n-i):ℝ)*(1-p)*level p n i u =
      ((i:ℝ)+1)*p*H p n i - (↑(n-i):ℝ)*(1-p)*(H p n i - atom p n i) := by
    rw [level_succ,level]
    linear_combination u*atom_ratio hi p
  rw [← eq] at h
  have h1 : 0 < ((i:ℝ)+1)*p := by positivity
  have h2 : 0 < (↑(n-i):ℝ)*(1-p) := mul_pos (by exact_mod_cast Nat.sub_pos_of_lt hi) (by linarith)
  constructor
  · exact (mul_le_mul_iff_right₀ h1).mp
      (by linarith only [h.1,mul_le_mul_of_nonneg_left hx h2.le])
  · intro hy
    rw [hy] at h
    have ee := le_antisymm hx ((mul_le_mul_iff_right₀ h2).mp (by linarith only [h.1]))
    exact ⟨ee,h.2 (by rw [ee])⟩

theorem weight_edge (h : Bias p z K s) {A B : Family (K+s)}
    (he : Extends A B) (hb : Increasing B) (hne : ∅ ∉ A)
    (ha : Weight p z K s (μ p A) U) (hw : Weight p z K s (μ p B) W) :
    z^2*W ≤ U := by
  obtain ⟨i,u,hi⟩ := ha
  have hz := h.zpos
  rcases hi.index.eq_or_lt with eq|lt
  · have h1 := h.knot_weight (show K+s ≤ K+s from le_rfl)
    rw [H_full] at h1
    have h2 := (h.weight_order hw h1).mpr (μ_bounds h.pos h.unit B).2
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (z^2)^i)).mp
    rw [hi.weight,mul_assoc,eq]
    have h3 := (le_div_iff₀ (by positivity)).mp h2
    exact (mul_le_mul_of_nonneg_left h3 (sq_nonneg z)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (h.scale_bounds hi.pos hi.le).1.le (by positivity))
  · have hl := (jump_level h.pos h.unit he hb hne lt hi.height.le).1
    have wh : Weight p z K s (level p (K+s) (i+1) u) (U/(z^2)) := by
      refine ⟨i+1,u,lt,hi.pos,hi.le,rfl,?_⟩
      rw [pow_succ _ i,← hi.weight]
      field_simp
    exact (mul_comm _ _).le.trans ((le_div_iff₀ (by positivity)).mp ((h.weight_order hw wh).mpr hl))
end LST
