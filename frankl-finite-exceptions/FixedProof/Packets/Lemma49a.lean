module

public import FixedProof.Packets.Lemma48
public import FixedProof.Packets.Design

@[expose] public section

/-!
# Lemma 49, inequality (16.7)
-/

open Finset LastTools
open scoped RealInnerProductSpace

namespace Packets

section
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {d : ℕ}

/-- a function of sets on the slice -/
def tf (d : ℕ) (g : Finset Λ → ℝ) : Fs Λ d := WithLp.toLp 2 fun X => g X.1
@[simp] lemma tf_apply (g : Finset Λ → ℝ) (X : Sl Λ d) : tf d g X = g X.1 := rfl

lemma sum_Sl (g : Finset Λ → ℝ) : ∑ X ∈ powersetCard d univ, g X = ∑ X : Sl Λ d, g X.1 := by
  refine sum_subtype _ (fun X => ?_) g
  rw [mem_powersetCard]; simp

lemma card_Sl : #(powersetCard d (univ : Finset Λ)) = Fintype.card (Sl Λ d) := by
  have := sum_Sl (Λ := Λ) (d := d) fun _ => 1
  rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at this
  exact_mod_cast this

lemma sliceMean_eq (g : Finset Λ → ℝ) : Mod16.sliceMean d g = (∑ X : Sl Λ d, g X.1) / Fintype.card (Sl Λ d) := by
  unfold Mod16.sliceMean; rw [sum_Sl, card_Sl]

lemma affine_mem {l : Finset Λ → ℝ} (h : Mod16.Affine l) : tf d l ∈ Lv Λ d 1 := by
  obtain ⟨c0, c, h⟩ := h
  have : tf d l = c0 • (one ∅ : Fs Λ d) + ∑ x, c x • (one {x} : Fs Λ d) := by
    ext X; simp [h, ← sum_filter]
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (one_mem (by simp))) (Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (one_mem (by simp)))

lemma mem_affine {f : Fs Λ d} (hf : f ∈ Lv Λ d 1) : ∃ l : Finset Λ → ℝ, Mod16.Affine l ∧ f = tf d l := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨J, hJ, rfl⟩ := hf
    rcases Nat.lt_or_ge J.card 1 with h | h
    · obtain rfl : J = ∅ := card_eq_zero.1 (by omega)
      exact ⟨fun _ => 1, ⟨1, fun _ => 0, fun X => by simp⟩, by ext X; simp⟩
    · obtain ⟨x, rfl⟩ := card_eq_one.1 (by omega : J.card = 1)
      exact ⟨fun X => if x ∈ X then 1 else 0, ⟨0, fun y => if y = x then 1 else 0, fun X => by simp⟩, by ext X; simp⟩
  | zero => exact ⟨fun _ => 0, ⟨0, fun _ => 0, fun X => by simp⟩, by ext X; simp⟩
  | add u v _ _ h1 h2 =>
    obtain ⟨l1, ⟨a1, c1, e1⟩, rfl⟩ := h1; obtain ⟨l2, ⟨a2, c2, e2⟩, rfl⟩ := h2
    exact ⟨fun X => l1 X + l2 X, ⟨a1 + a2, fun x => c1 x + c2 x, fun X => by beta_reduce; rw [e1, e2, sum_add_distrib]; ring⟩, by ext X; simp⟩
  | smul c u _ h1 =>
    obtain ⟨l1, ⟨a1, c1, e1⟩, rfl⟩ := h1
    exact ⟨fun X => c * l1 X, ⟨c * a1, fun x => c * c1 x, fun X => by beta_reduce; rw [e1, ← mul_sum]; ring⟩, by ext X; simp⟩

/-- the projection exists -/
theorem exists_proj (d : ℕ) (g : Finset Λ → ℝ) : ∃ h, Mod16.IsProj d g h := by
  obtain ⟨h, h1, h2⟩ := mem_affine (Submodule.starProjection_apply_mem (Lv Λ d 1) (tf d g))
  refine ⟨h, h1, fun l hl => ?_⟩
  have := (Submodule.mem_orthogonal' _ _).1 (Submodule.sub_starProjection_mem_orthogonal (K := Lv Λ d 1) (tf d g)) _ (affine_mem hl)
  rw [h2, inner_eq] at this
  rw [sliceMean_eq]
  have e : ∑ X : Sl Λ d, (g X.1 - h X.1) * l X.1 = 0 := this
  rw [e, zero_div]
end

section
variable {H κ Λ : Type*} [Fintype H] [DecidableEq H] [Fintype κ] [DecidableEq κ] [Fintype Λ] [DecidableEq Λ] {r : ℕ} [NeZero r] (S₀ : Finset H)

/-- moving sets of positions to labels -/
def mvL {Q : Type*} [Fintype Q] [DecidableEq Q] {d : ℕ} (σ : Q ≃ Λ) : Sl Q d ≃ Sl Λ d where
  toFun X := ⟨X.1.map σ.toEmbedding, by rw [card_map, X.2]⟩
  invFun X := ⟨X.1.map σ.symm.toEmbedding, by rw [card_map, X.2]⟩
  left_inv X := by apply Subtype.ext; ext z; simp
  right_inv X := by apply Subtype.ext; ext z; simp

/-- pull back to positions -/
def pb {Q : Type*} [Fintype Q] [DecidableEq Q] (σ : Q ≃ Λ) (g : Finset Λ → ℝ) : Finset Q → ℝ := fun X => g (X.map σ.toEmbedding)

lemma pb_norm {Q : Type*} [Fintype Q] [DecidableEq Q] {d : ℕ} (σ : Q ≃ Λ) (g : Finset Λ → ℝ) :
    ‖tf d (pb σ g)‖ ^ 2 = Fintype.card (Sl Q d) * Mod16.sliceMean d fun X => g X ^ 2 := by
  have e : ∑ X : Sl Q d, (pb σ g X.1) ^ 2 = ∑ X : Sl Λ d, g X.1 ^ 2 := Equiv.sum_comp (mvL σ) fun X : Sl Λ d => g X.1 ^ 2
  rw [norm_eq, sliceMean_eq, Fintype.card_congr (mvL (d := d) σ)]; simp only [tf_apply]; rw [e]
  rcases isEmpty_or_nonempty (Sl Λ d) with he | he
  · simp
  · have : (Fintype.card (Sl Λ d) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

lemma row_eq (σ₀ : H ⊕ κ × Fin r ≃ Λ) (π : Equiv.Perm (H ⊕ κ × Fin r)) (ω : κ → Fin r) :
    Mod16.row S₀ (π.trans σ₀) ω = (mv π (ext S₀ (sel ω))).1.map σ₀.toEmbedding := by
  unfold Mod16.row mv ext; rw [map_map]
  congr 1
  congr 1; simp only [sel]; ext q; simp only [mem_image, mem_map, mem_univ, true_and]; exact Iff.rfl

lemma sum_design (σ₀ : H ⊕ κ × Fin r ≃ Λ) (F : (H ⊕ κ × Fin r ≃ Λ) → ℝ) : Mod16.mean F = (∑ π : Equiv.Perm (H ⊕ κ × Fin r), F (π.trans σ₀)) / Fintype.card (Equiv.Perm (H ⊕ κ × Fin r)) := by
  let e : Equiv.Perm (H ⊕ κ × Fin r) ≃ (H ⊕ κ × Fin r ≃ Λ) := Equiv.equivCongr (Equiv.refl _) σ₀
  unfold Mod16.mean
  rw [← Fintype.card_congr e, ← Equiv.sum_comp e]; rfl

/-- the constant -/
noncomputable def c49 (r : ℕ) : ℝ := 12 + 8 * r + 2 * r * cS1 r
lemma c49_ge : 12 ≤ c49 r := by have := cS1_pos (r := r); unfold c49; have : 0 ≤ 2 * r * cS1 r := by positivity
                                have : (0 : ℝ) ≤ 8 * r := by positivity
                                linarith

/-- the error of the two stages -/
lemma err_le (hr : 3 ≤ r) {s a K : ℕ} (has : a ≤ s) (h : 12 * (s + 1) ≤ s + K * r) :
    4 * ((s : ℝ) / ((a + K : ℕ) : ℝ)) + cS1 r / K ≤ c49 r * (((s : ℝ) + 1) / ((s + K * r : ℕ) : ℝ)) := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : (12 : ℝ) * (s + 1) ≤ s + K * r := by exact_mod_cast h
  have hc := cS1_pos (r := r)
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have K0 : (0 : ℝ) < K := by
    have : (0 : ℝ) < K * r := by linarith
    exact pos_of_mul_pos_left this (by linarith)
  push_cast
  set n : ℝ := s + K * r with hn
  have n0 : 0 < n := by positivity
  have k1 : n ≤ 2 * r * K := by linarith
  have b1 : 1 / (K : ℝ) ≤ 2 * r / n := by rw [div_le_div_iff₀ K0 n0]; linarith
  have b2 : (s : ℝ) / (a + K) ≤ s * (2 * r / n) := by
    have : (s : ℝ) / (a + K) ≤ s / K := by gcongr; linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    refine this.trans ?_
    rw [div_eq_mul_one_div]; gcongr
  have b3 : cS1 r / K ≤ cS1 r * (2 * r / n) := by rw [div_eq_mul_one_div]; gcongr
  calc _ ≤ 4 * (s * (2 * r / n)) + cS1 r * (2 * r / n) := by gcongr
    _ = (8 * r * s + 2 * r * cS1 r) / n := by ring
    _ ≤ (c49 r * (s + 1)) / n := by
        gcongr; unfold c49
        have z1 : 0 ≤ 2 * r * cS1 r * s := by positivity
        linarith
    _ = _ := by ring

/-- (16.7) for a form `L` -/
lemma form49 (hr : 3 ≤ r) {a : ℕ} (ha : a ≤ 1) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : Fs (κ × Fin r) (Fintype.card κ) →ₗ[ℝ] F) (hL : ∀ f, ‖L f‖ ^ 2 ≤ um fun ω : κ → Fin r => f (sel ω) ^ 2)
    (hs : a ≤ Fintype.card κ → ∀ h ∈ Lv (κ × Fin r) (Fintype.card κ) a, ∀ k, (∀ u ∈ Lv (κ × Fin r) (Fintype.card κ) a, ⟪k, u⟫ = 0) →
      ∑ π : Equiv.Perm (κ × Fin r), ‖L (Rt π (h + k))‖ ^ 2 ≤ ∑ π : Equiv.Perm (κ × Fin r), ‖L (Rt π h)‖ ^ 2 +
        cS1 r / Fintype.card κ * qt (κ × Fin r) (Fintype.card κ) * ‖k‖ ^ 2)
    (Φ : ((κ → Fin r) → ℝ) → ℝ) (hΦ : ∀ f, ‖L f‖ ^ 2 = Φ fun ω => f (sel ω)) (g h : Finset Λ → ℝ)
    (hh : ∀ σ₀ : H ⊕ κ × Fin r ≃ Λ, tf (S₀.card + Fintype.card κ) (pb σ₀ h) ∈ Lv _ _ a)
    (hk : ∀ σ₀ : H ⊕ κ × Fin r ≃ Λ, ∀ u ∈ Lv (H ⊕ κ × Fin r) (S₀.card + Fintype.card κ) a,
      ⟪tf (S₀.card + Fintype.card κ) (pb σ₀ g) - tf (S₀.card + Fintype.card κ) (pb σ₀ h), u⟫ = 0) :
    Mod16.mean (fun σ : H ⊕ κ × Fin r ≃ Λ => Φ fun ω => g (Mod16.row S₀ σ ω)) ≤
      Mod16.sliceMean (S₀.card + Fintype.card κ) (fun X => h X ^ 2) +
        c49 r * (((Fintype.card H : ℝ) + 1) / Fintype.card (H ⊕ κ × Fin r)) * Mod16.sliceMean (S₀.card + Fintype.card κ) fun X => g X ^ 2 := by
  have c0 := c49_ge (r := r)
  have m0 : ∀ g : Finset Λ → ℝ, 0 ≤ Mod16.sliceMean (S₀.card + Fintype.card κ) fun X => g X ^ 2 := fun g =>
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have r0 : 0 ≤ c49 r * (((Fintype.card H : ℝ) + 1) / Fintype.card (H ⊕ κ × Fin r)) := by positivity
  rcases isEmpty_or_nonempty (H ⊕ κ × Fin r ≃ Λ) with he | ⟨⟨σ₀⟩⟩
  · have : Mod16.mean (fun σ : H ⊕ κ × Fin r ≃ Λ => Φ fun ω => g (Mod16.row S₀ σ ω)) = 0 := by unfold Mod16.mean; simp
    rw [this]; exact add_nonneg (m0 h) (mul_nonneg r0 (m0 g))
  set d := S₀.card + Fintype.card κ with hd
  set G : Fs (H ⊕ κ × Fin r) d := tf d (pb σ₀ g) with hG
  set h' : Fs (H ⊕ κ × Fin r) d := tf d (pb σ₀ h) with hh'
  have e1 : ∀ π : Equiv.Perm (H ⊕ κ × Fin r), (Φ fun ω => g (Mod16.row S₀ (π.trans σ₀) ω)) = ‖L (rst S₀ (Rt π G))‖ ^ 2 := fun π => by
    rw [hΦ]; congr 1; funext ω; rw [row_eq]; rfl
  have P0 : (0 : ℝ) < Fintype.card (Equiv.Perm (H ⊕ κ × Fin r)) := by exact_mod_cast Fintype.card_pos
  have N0 : (0 : ℝ) < Fintype.card (Sl (H ⊕ κ × Fin r) d) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨ext S₀ (sel fun _ : κ => (0 : Fin r))⟩
  rw [sum_design σ₀, div_le_iff₀ P0]; simp only [e1]
  have nG := pb_norm (d := d) σ₀ g
  have nh := pb_norm (d := d) σ₀ h
  have cn : Fintype.card (H ⊕ κ × Fin r) = Fintype.card H + Fintype.card κ * r := by simp
  have cS : S₀.card ≤ Fintype.card H := card_le_univ _
  rcases Nat.lt_or_ge (Fintype.card H + Fintype.card κ * r) (12 * (Fintype.card H + 1)) with hc | hc
  · -- trivial range
    have t1 : ∑ π : Equiv.Perm (H ⊕ κ × Fin r), ‖L (rst S₀ (Rt π G))‖ ^ 2 ≤ Fintype.card (Equiv.Perm (H ⊕ κ × Fin r)) * Mod16.sliceMean d fun X => g X ^ 2 := by
      refine (sum_le_sum fun π _ => hL _).trans (le_of_eq ?_)
      rw [← um_sum]
      have : ∀ ω : κ → Fin r, ∑ π : Equiv.Perm (H ⊕ κ × Fin r), rst S₀ (Rt π G) (sel ω) ^ 2 =
          Fintype.card (Equiv.Perm (H ⊕ κ × Fin r)) * Mod16.sliceMean d fun X => g X ^ 2 := fun ω => by
        refine (sum_mv (fun X => G X ^ 2) (ext S₀ (sel ω))).trans ?_
        rw [← norm_eq, nG]; field_simp
      simp only [this]; exact um_one _
    refine t1.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ P0.le
    rcases Nat.eq_zero_or_pos (Fintype.card (H ⊕ κ × Fin r)) with hz | hz
    · -- no labels at all
      have d0 : d = 0 := by
        have h1 : Fintype.card H = 0 := by omega
        have h2 : Fintype.card κ * r = 0 := by omega
        have h3 : Fintype.card κ = 0 := (Nat.mul_eq_zero.1 h2).resolve_right (by omega)
        omega
      have top : G - h' ∈ Lv (H ⊕ κ × Fin r) d a := Lv_mono (Nat.zero_le a) (by
        have := Lv_top (Λ := H ⊕ κ × Fin r) (d := d)
        rw [← d0] at *; rw [this]; trivial)
      have eq := inner_self_eq_zero.1 (hk σ₀ _ top)
      rw [sub_eq_zero.1 eq, nh] at nG
      rw [← mul_left_cancel₀ N0.ne' nG]
      exact le_add_of_nonneg_right (mul_nonneg r0 (m0 h))
    · have n0 : (0 : ℝ) < Fintype.card (H ⊕ κ × Fin r) := by exact_mod_cast hz
      have t2 : 1 ≤ c49 r * (((Fintype.card H : ℝ) + 1) / Fintype.card (H ⊕ κ × Fin r)) := by
        rw [mul_div_assoc', le_div_iff₀ n0, one_mul, cn]
        have h1 : ((Fintype.card H + Fintype.card κ * r : ℕ) : ℝ) ≤ 12 * (Fintype.card H + 1) := by exact_mod_cast hc.le
        exact h1.trans (by gcongr)
      have t3 := mul_le_mul_of_nonneg_right t2 (m0 g)
      have t4 := m0 h
      linarith
  · have hK : 1 ≤ Fintype.card κ := by
      by_contra hh; have : Fintype.card κ = 0 := by omega
      rw [this] at hc; omega
    have hKr : Fintype.card κ * 3 ≤ Fintype.card κ * r := Nat.mul_le_mul_left _ hr
    have key := two_stages S₀ ha (by omega) (by rw [cn]; omega) L hL (div_nonneg (cS1_pos (r := r)).le (Nat.cast_nonneg _)) (hs (by omega)) (hh σ₀) (hk σ₀)
    rw [add_sub_cancel] at key
    refine key.trans ?_
    have er := err_le hr cS hc
    rw [← cn] at er
    rw [nG, nh]; unfold qt
    have e3 : ∀ A B : ℝ, (Fintype.card (Equiv.Perm (H ⊕ κ × Fin r)) : ℝ) / Fintype.card (Sl (H ⊕ κ × Fin r) d) *
        (Fintype.card (Sl (H ⊕ κ × Fin r) d) * A + B * (Fintype.card (Sl (H ⊕ κ × Fin r) d) * Mod16.sliceMean d fun X => g X ^ 2)) =
        (A + B * Mod16.sliceMean d fun X => g X ^ 2) * Fintype.card (Equiv.Perm (H ⊕ κ × Fin r)) := fun A B => by field_simp
    rw [e3]
    have := m0 g
    gcongr

lemma pb_mem {Q : Type*} [Fintype Q] [DecidableEq Q] {d : ℕ} {h : Finset Λ → ℝ} (hg : Mod16.Affine h) (σ₀ : Q ≃ Λ) :
    tf d (pb σ₀ h) ∈ Lv Q d 1 := by
  obtain ⟨c0, c, hc⟩ := hg
  exact affine_mem ⟨c0, fun q => c (σ₀ q), fun X => by unfold pb; rw [hc, sum_map]; rfl⟩

/-- pulled back projections -/
lemma proj_orth {Q : Type*} [Fintype Q] [DecidableEq Q] {d : ℕ} {g h : Finset Λ → ℝ} (hg : Mod16.IsProj d g h) (σ₀ : Q ≃ Λ)
    (u : Fs Q d) (hu : u ∈ Lv Q d 1) : ⟪tf d (pb σ₀ g) - tf d (pb σ₀ h), u⟫ = 0 := by
  obtain ⟨l, ⟨c0, c, hc⟩, rfl⟩ := mem_affine hu
  have h1 := hg.2 (fun X => c0 + ∑ x ∈ X, c (σ₀.symm x)) ⟨c0, fun x => c (σ₀.symm x), fun X => rfl⟩
  rw [sliceMean_eq, div_eq_zero_iff] at h1
  have h2 : ∑ X : Sl Λ (d), (g X.1 - h X.1) * (c0 + ∑ x ∈ X.1, c (σ₀.symm x)) = 0 := by
    rcases h1 with h1 | h1
    · exact h1
    · have : IsEmpty (Sl Λ (d)) := Fintype.card_eq_zero_iff.1 (by exact_mod_cast h1)
      simp
  rw [inner_eq, ← h2]
  refine Eq.trans ?_ (Equiv.sum_comp (mvL σ₀) fun X : Sl Λ (d) => (g X.1 - h X.1) * (c0 + ∑ x ∈ X.1, c (σ₀.symm x)))
  refine sum_congr rfl fun X _ => ?_
  change (g (X.1.map σ₀.toEmbedding) - h (X.1.map σ₀.toEmbedding)) * l X.1 = _ * (c0 + ∑ x ∈ X.1.map σ₀.toEmbedding, c (σ₀.symm x))
  rw [hc, sum_map]; simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]; rfl

/-- **Lemma 49, (16.7)**, both inequalities -/
theorem lemma49a (hr : 3 ≤ r) (S₀ : Finset H) (g h : Finset Λ → ℝ) (hg : Mod16.IsProj (S₀.card + Fintype.card κ) g h) :
    Mod16.mean (fun σ : H ⊕ κ × Fin r ≃ Λ => Mod16.mean fun ω => Mod16.P₁ (fun ω => g (Mod16.row S₀ σ ω)) ω ^ 2) ≤
      Mod16.sliceMean (S₀.card + Fintype.card κ) (fun X => h X ^ 2) +
        c49 r * (((Fintype.card H : ℝ) + 1) / Fintype.card (H ⊕ κ × Fin r)) * Mod16.sliceMean (S₀.card + Fintype.card κ) fun X => g X ^ 2 := by
  simp only [P1_degOne]
  have k1 : ∀ f : Fs (κ × Fin r) (Fintype.card κ), ‖L1 f‖ ^ 2 ≤ um fun ω : κ → Fin r => f (sel ω) ^ 2 := fun f => by rw [L1_norm]; exact degOne_le _
  have k2 := fun (hK : 1 ≤ Fintype.card κ) (h : Fs (κ × Fin r) (Fintype.card κ)) (hh : h ∈ Lv (κ × Fin r) (Fintype.card κ) 1)
    (k : Fs (κ × Fin r) (Fintype.card κ)) (hk : ∀ u ∈ Lv (κ × Fin r) (Fintype.card κ) 1, ⟪k, u⟫ = 0) => stage1 hr hK hh hk
  have q := form49 (H := H) (Λ := Λ) (κ := κ) (r := r) (a := 1) (F := EuclideanSpace ℝ (Option (κ × Fin r))) S₀ hr le_rfl L1 k1 k2 degOne (fun f => L1_norm f) g h
  exact q (fun σ₀ => pb_mem hg.1 σ₀) (fun σ₀ => proj_orth hg σ₀)

theorem lemma49a' (hr : 3 ≤ r) (S₀ : Finset H) (g : Finset Λ → ℝ) :
    Mod16.mean (fun σ : H ⊕ κ × Fin r ≃ Λ => Mod16.mean (fun ω => g (Mod16.row S₀ σ ω)) ^ 2) ≤
      Mod16.sliceMean (S₀.card + Fintype.card κ) g ^ 2 +
        c49 r * (((Fintype.card H : ℝ) + 1) / Fintype.card (H ⊕ κ × Fin r)) * Mod16.sliceMean (S₀.card + Fintype.card κ) fun X => g X ^ 2 := by
  simp only [mean_um]
  set m := Mod16.sliceMean (S₀.card + Fintype.card κ) g with hm
  have c0 := c49_ge (r := r)
  rcases isEmpty_or_nonempty (Sl Λ (S₀.card + Fintype.card κ)) with he | he
  · have : IsEmpty (H ⊕ κ × Fin r ≃ Λ) := ⟨fun σ => he.false (mvL σ (ext S₀ (sel fun _ : κ => (0 : Fin r))))⟩
    have h1 : Mod16.mean (fun σ : H ⊕ κ × Fin r ≃ Λ => um (fun ω => g (Mod16.row S₀ σ ω)) ^ 2) = 0 := by unfold Mod16.mean; simp
    rw [h1]
    have : 0 ≤ Mod16.sliceMean (S₀.card + Fintype.card κ) fun X => g X ^ 2 := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    positivity
  have N0 : (Fintype.card (Sl Λ (S₀.card + Fintype.card κ)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e1 : m ^ 2 = Mod16.sliceMean (S₀.card + Fintype.card κ) fun _ : Finset Λ => m ^ 2 := by
    rw [sliceMean_eq, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ N0]
  rw [e1]
  refine form49 (H := H) (Λ := Λ) (κ := κ) (r := r) (a := 0) (F := ℝ) S₀ hr (Nat.zero_le 1) L0 (fun f => ?_) (fun _ h' hh k hk => stage1' hr hh hk) (fun f => um f ^ 2) (fun f => ?_) g (fun _ => m)
    (fun σ₀ => ?_) (fun σ₀ => ?_)
  · rw [Real.norm_eq_abs, sq_abs]
    refine le_trans ?_ (degOne_le _)
    rw [degOne_sq1]; exact le_add_of_nonneg_right (sq1_nonneg _)
  · rw [Real.norm_eq_abs, sq_abs]; rfl
  · have : tf (S₀.card + Fintype.card κ) (pb σ₀ fun _ => m) = m • (one ∅ : Fs (H ⊕ κ × Fin r) _) := by ext X; simp [pb]
    rw [this]; exact Submodule.smul_mem _ _ (one_mem (by simp))
  · refine orth_Lv fun J hJ => ?_
    obtain rfl : J = ∅ := card_eq_zero.1 (Nat.le_zero.1 hJ)
    have h1 : ∑ X : Sl (H ⊕ κ × Fin r) (S₀.card + Fintype.card κ), pb σ₀ g X.1 = ∑ X : Sl Λ (S₀.card + Fintype.card κ), g X.1 :=
      Equiv.sum_comp (mvL σ₀) fun X : Sl Λ (S₀.card + Fintype.card κ) => g X.1
    have h2 : m * Fintype.card (Sl Λ (S₀.card + Fintype.card κ)) = ∑ X : Sl Λ (S₀.card + Fintype.card κ), g X.1 := by
      rw [hm, sliceMean_eq, div_mul_cancel₀ _ N0]
    rw [inner_eq]
    have e : ∀ X : Sl (H ⊕ κ × Fin r) (S₀.card + Fintype.card κ), (tf (S₀.card + Fintype.card κ) (pb σ₀ g) -
        tf (S₀.card + Fintype.card κ) (pb σ₀ fun _ => m) : Fs (H ⊕ κ × Fin r) _) X * one ∅ X = pb σ₀ g X.1 - m := fun X => by simp [pb]
    rw [sum_congr rfl fun X _ => e X, sum_sub_distrib, h1, ← h2, sum_const, card_univ, nsmul_eq_mul, Fintype.card_congr (mvL σ₀)]; ring
end
end Packets
