module

public import FixedProof.Packets.Stage1
public import FixedProof.Packets.Stage2

@[expose] public section

/-!
# Both stages together
-/

open Finset LastTools
open scoped RealInnerProductSpace

namespace Packets

section
variable {H κ : Type*} [Fintype H] [DecidableEq H] [Fintype κ] [DecidableEq κ] {r : ℕ} [NeZero r] (S₀ : Finset H)

/-- a permutation of the free positions -/
lemma mv_ext {M : Type*} [Fintype M] [DecidableEq M] {m : ℕ} (π : Equiv.Perm (H ⊕ M)) (ρ : Equiv.Perm M) (Y : Sl M m) :
    mv π (ext S₀ (mv ρ Y)) = mv (π * Equiv.Perm.sumCongr 1 ρ) (ext S₀ Y) := by
  rw [mv_mul]; congr 1
  apply Subtype.ext; ext z
  obtain ⟨z, rfl⟩ := (Equiv.Perm.sumCongr (1 : Equiv.Perm H) ρ).surjective z
  rw [mem_mv]
  rcases z with z | z
  · simp [ext]
  · simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, mem_ext_inr]; exact mem_mv ρ Y z

lemma qt_nonneg (Λ : Type*) [Fintype Λ] [DecidableEq Λ] (d : ℕ) : 0 ≤ qt Λ d := by unfold qt; positivity

/-- means over all permutations and free sets -/
lemma sum_ext {M : Type*} [Fintype M] [DecidableEq M] {m : ℕ} (f : Fs (H ⊕ M) (S₀.card + m)) :
    ∑ π : Equiv.Perm (H ⊕ M), ∑ Y : Sl M m, f (mv π (ext S₀ Y)) ^ 2 = Fintype.card (Sl M m) * qt (H ⊕ M) (S₀.card + m) * ‖f‖ ^ 2 := by
  rw [sum_comm, sum_congr rfl fun Y _ => sum_mv (fun X => f X ^ 2) (ext S₀ Y), sum_const, card_univ, nsmul_eq_mul, norm_eq]
  unfold qt; ring

/-- additional permutations of the free positions -/
lemma rst_Rt {M : Type*} [Fintype M] [DecidableEq M] {m : ℕ} (f : Fs (H ⊕ M) (S₀.card + m)) (π : Equiv.Perm (H ⊕ M)) (ρ : Equiv.Perm M) :
    Rt ρ (rst S₀ (Rt π f)) = rst S₀ (Rt (π * Equiv.Perm.sumCongr 1 ρ) f) := by
  ext Y; simp only [Rt_apply, rst_apply]; rw [mv_ext]

lemma add_perms {M : Type*} [Fintype M] [DecidableEq M] {m : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : Fs M m →ₗ[ℝ] F) (f : Fs (H ⊕ M) (S₀.card + m)) :
    (Fintype.card (Equiv.Perm M) : ℝ) * ∑ π : Equiv.Perm (H ⊕ M), ‖L (rst S₀ (Rt π f))‖ ^ 2 =
      ∑ π : Equiv.Perm (H ⊕ M), ∑ ρ : Equiv.Perm M, ‖L (Rt ρ (rst S₀ (Rt π f)))‖ ^ 2 := by
  rw [sum_comm]
  have : ∀ ρ : Equiv.Perm M, ∑ π : Equiv.Perm (H ⊕ M), ‖L (Rt ρ (rst S₀ (Rt π f)))‖ ^ 2 = ∑ π : Equiv.Perm (H ⊕ M), ‖L (rst S₀ (Rt π f))‖ ^ 2 := fun ρ => by
    simp only [rst_Rt]
    exact Equiv.sum_comp (Equiv.mulRight (Equiv.Perm.sumCongr 1 ρ)) fun π => ‖L (rst S₀ (Rt π f))‖ ^ 2
  rw [sum_congr rfl fun ρ _ => this ρ, sum_const, card_univ, nsmul_eq_mul]

/-- the first stage for one placement of the other positions -/
lemma one_place {a : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : Fs (κ × Fin r) (Fintype.card κ) →ₗ[ℝ] F) (hL : ∀ f, ‖L f‖ ^ 2 ≤ um fun ω : κ → Fin r => f (sel ω) ^ 2) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ h ∈ Lv (κ × Fin r) (Fintype.card κ) a, ∀ k, (∀ u ∈ Lv (κ × Fin r) (Fintype.card κ) a, ⟪k, u⟫ = 0) →
      ∑ π : Equiv.Perm (κ × Fin r), ‖L (Rt π (h + k))‖ ^ 2 ≤ ∑ π : Equiv.Perm (κ × Fin r), ‖L (Rt π h)‖ ^ 2 +
        ε * qt (κ × Fin r) (Fintype.card κ) * ‖k‖ ^ 2) (g : Fs (κ × Fin r) (Fintype.card κ)) :
    ∑ ρ : Equiv.Perm (κ × Fin r), ‖L (Rt ρ g)‖ ^ 2 ≤
      qt (κ × Fin r) (Fintype.card κ) * (‖(Lv (κ × Fin r) (Fintype.card κ) a).starProjection g‖ ^ 2 + ε * ‖g‖ ^ 2) := by
  have qm := qt_nonneg (κ × Fin r) (Fintype.card κ)
  have e2 : ∀ g : Fs (κ × Fin r) (Fintype.card κ), ∑ ρ : Equiv.Perm (κ × Fin r), ‖L (Rt ρ g)‖ ^ 2 ≤ qt (κ × Fin r) (Fintype.card κ) * ‖g‖ ^ 2 := fun g => by
    refine (sum_le_sum fun ρ _ => hL _).trans (le_of_eq ?_)
    rw [← um_sum]
    have : ∀ ω : κ → Fin r, ∑ ρ : Equiv.Perm (κ × Fin r), Rt ρ g (sel ω) ^ 2 = qt (κ × Fin r) (Fintype.card κ) * ‖g‖ ^ 2 := fun ω => by
      rw [norm_eq]; exact sum_mv (fun X => g X ^ 2) (sel ω)
    simp only [this]; exact um_one _
  set p := (Lv (κ × Fin r) (Fintype.card κ) a).starProjection g with hp
  have gd : g = p + (g - p) := by abel
  have m1 : p ∈ Lv (κ × Fin r) (Fintype.card κ) a := Submodule.starProjection_apply_mem _ _
  have m2 : ∀ u ∈ Lv (κ × Fin r) (Fintype.card κ) a, ⟪g - p, u⟫ = 0 := fun u hu =>
    (Submodule.mem_orthogonal' _ _).1 (Submodule.sub_starProjection_mem_orthogonal (K := Lv (κ × Fin r) (Fintype.card κ) a) g) u hu
  have h1 := hs _ m1 _ m2
  rw [← gd] at h1
  have h2 := e2 p
  have h3 : ‖g - p‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    have o := m2 _ m1
    have : ‖g‖ ^ 2 = ‖p‖ ^ 2 + ‖g - p‖ ^ 2 := by
      conv_lhs => rw [gd]
      rw [norm_add_sq_real, real_inner_comm, o]; ring
    rw [this]; linarith [sq_nonneg ‖p‖]
  have h5 : ε * qt (κ × Fin r) (Fintype.card κ) * ‖g - p‖ ^ 2 ≤ ε * qt (κ × Fin r) (Fintype.card κ) * ‖g‖ ^ 2 := by gcongr
  linarith

lemma collect {x q n qQ e2 e s t h k f : ℝ} (h0 : 0 < q * n) (hq : 0 ≤ q) (hn : 0 ≤ n) (hQ : 0 ≤ qQ) (h2 : 0 ≤ e2)
    (a8 : q * n * x ≤ q * (s + e * (n * qQ * f))) (a4 : s ≤ t + n * qQ * e2 * k) (a5 : t ≤ n * qQ * h) (a6 : k ≤ f) :
    x ≤ qQ * (h + (e2 + e) * f) := by
  refine le_of_mul_le_mul_left ?_ h0
  have b1 : n * qQ * e2 * k ≤ n * qQ * e2 * f := by gcongr
  have b2 : q * (s + e * (n * qQ * f)) ≤ q * ((n * qQ * h + n * qQ * e2 * f) + e * (n * qQ * f)) := by gcongr; linarith
  refine a8.trans (b2.trans (le_of_eq (by ring)))

/-- **Two stages.** -/
theorem two_stages {a : ℕ} (ha : a ≤ 1) (had : a ≤ S₀.card + Fintype.card κ)
    (hn : 2 * (S₀.card + Fintype.card κ) ≤ Fintype.card (H ⊕ κ × Fin r)) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : Fs (κ × Fin r) (Fintype.card κ) →ₗ[ℝ] F) (hL : ∀ f, ‖L f‖ ^ 2 ≤ um fun ω : κ → Fin r => f (sel ω) ^ 2) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ h ∈ Lv (κ × Fin r) (Fintype.card κ) a, ∀ k, (∀ u ∈ Lv (κ × Fin r) (Fintype.card κ) a, ⟪k, u⟫ = 0) →
      ∑ π : Equiv.Perm (κ × Fin r), ‖L (Rt π (h + k))‖ ^ 2 ≤ ∑ π : Equiv.Perm (κ × Fin r), ‖L (Rt π h)‖ ^ 2 +
        ε * qt (κ × Fin r) (Fintype.card κ) * ‖k‖ ^ 2)
    {h k : Fs (H ⊕ κ × Fin r) (S₀.card + Fintype.card κ)} (hh : h ∈ Lv _ _ a)
    (hk : ∀ u ∈ Lv (H ⊕ κ × Fin r) (S₀.card + Fintype.card κ) a, ⟪k, u⟫ = 0) :
    ∑ π : Equiv.Perm (H ⊕ κ × Fin r), ‖L (rst S₀ (Rt π (h + k)))‖ ^ 2 ≤
      qt (H ⊕ κ × Fin r) (S₀.card + Fintype.card κ) *
        (‖h‖ ^ 2 + (4 * (Fintype.card H / ((S₀.card + Fintype.card κ : ℕ) : ℝ)) + ε) * ‖h + k‖ ^ 2) := by
  have P0 : (0 : ℝ) < Fintype.card (Equiv.Perm (κ × Fin r)) := by exact_mod_cast Fintype.card_pos
  have s0 : (0 : ℝ) < Fintype.card (Sl (κ × Fin r) (Fintype.card κ)) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨sel fun _ : κ => (0 : Fin r)⟩
  have qs : qt (κ × Fin r) (Fintype.card κ) * Fintype.card (Sl (κ × Fin r) (Fintype.card κ)) = Fintype.card (Equiv.Perm (κ × Fin r)) := by
    unfold qt; exact div_mul_cancel₀ _ s0.ne'
  have a1 := add_perms S₀ L (h + k)
  have a3 : ∀ π : Equiv.Perm (H ⊕ κ × Fin r), ∑ ρ : Equiv.Perm (κ × Fin r), ‖L (Rt ρ (rst S₀ (Rt π (h + k))))‖ ^ 2 ≤
      qt (κ × Fin r) (Fintype.card κ) * (‖L2 S₀ a (Rt π (h + k))‖ ^ 2 +
        ε * ∑ Y : Sl (κ × Fin r) (Fintype.card κ), (h + k) (mv π (ext S₀ Y)) ^ 2) := fun π => by
    have h1 := one_place L hL hε hs (rst S₀ (Rt π (h + k)))
    rw [norm_eq (rst S₀ (Rt π (h + k)))] at h1
    exact h1
  have a4 := stage2 S₀ (M := κ × Fin r) (m := Fintype.card κ) ha had hn hh hk
  have a5 : ∑ π : Equiv.Perm (H ⊕ κ × Fin r), ‖L2 S₀ a (Rt π h)‖ ^ 2 ≤
      Fintype.card (Sl (κ × Fin r) (Fintype.card κ)) * qt (H ⊕ κ × Fin r) (S₀.card + Fintype.card κ) * ‖h‖ ^ 2 :=
    (sum_le_sum fun π _ => L2_le S₀ a (Rt π h)).trans (le_of_eq (sum_ext S₀ h))
  have a6 : ‖k‖ ^ 2 ≤ ‖h + k‖ ^ 2 := by
    have o := hk h hh
    rw [norm_add_sq_real, real_inner_comm, o]; linarith [sq_nonneg ‖h‖]
  have a7 : e2 H (κ × Fin r) S₀ (Fintype.card κ) = Fintype.card (Sl (κ × Fin r) (Fintype.card κ)) * qt (H ⊕ κ × Fin r) (S₀.card + Fintype.card κ) *
      (4 * (Fintype.card H / ((S₀.card + Fintype.card κ : ℕ) : ℝ))) := by unfold e2 qt; ring
  rw [a7] at a4
  have a8 := sum_le_sum fun π (_ : π ∈ (univ : Finset (Equiv.Perm (H ⊕ κ × Fin r)))) => a3 π
  rw [← a1, ← mul_sum, sum_add_distrib, ← mul_sum, sum_ext S₀ (h + k), ← qs] at a8
  exact collect (by rw [qs]; exact P0) (qt_nonneg _ _) s0.le (qt_nonneg _ _) (by positivity) a8 a4 a5 a6
end
end Packets
