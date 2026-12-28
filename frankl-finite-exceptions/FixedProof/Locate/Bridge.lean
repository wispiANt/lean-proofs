module

public import FixedProof.Locate.Words
public import FixedProof.Locate.Slice
public import FixedProof.Packets.Lemma48
public import FixedProof.Packets.Lemma49

@[expose] public section

/-!
# Lemmas 48 and 49 in the form used here

`PacketComparison r` and `DesignAveraging r` follow from `Packets.lemma48` and `Packets.lemma49`.
-/

open Finset
open scoped BigOperators

namespace Locate

lemma mean_eq {α : Type*} [Fintype α] (g : α → ℝ) : Mod16.mean g = 𝔼 x, g x := by
  unfold Mod16.mean; rw [expect_eq_sum_div_card, card_univ]

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} [NeZero r]

lemma condMean_eq (g : (ι → Fin r) → ℝ) (p : ι) (j : Fin r) : Mod16.condMean g p j = letter g p j := by
  have r0 : (r : ℝ) ≠ 0 := NeZero.ne _
  have h : ∀ f : (ι → Fin r) → ℝ, (∑ x with x p = j, f x) / Fintype.card (ι → Fin r) = letter f p j / r := fun f => by
    have := ex_letter f (fun i => if i = j then 1 else 0) p
    simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul] at this
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card, ← sum_filter, sum_ite_eq' univ j, card_univ, card_univ, Fintype.card_fin] at this
    simpa using this
  have h1 := h g
  have h2 := h fun _ => 1
  have h3 : letter (fun _ : ι → Fin r => (1 : ℝ)) p j = 1 := by unfold letter; exact Fintype.expect_const _
  rw [h3, sum_const, nsmul_eq_mul, mul_one] at h2
  have N0 : (Fintype.card (ι → Fin r) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have c0 : ((univ.filter fun x : ι → Fin r => x p = j).card : ℝ) = Fintype.card (ι → Fin r) / r := by field_simp at h2 ⊢; linarith
  unfold Mod16.condMean
  rw [c0]
  field_simp at h1 ⊢; linarith

lemma P1_sq (hr : 3 ≤ r) (g : (ι → Fin r) → ℝ) : Mod16.mean (fun x => Mod16.P₁ g x ^ 2) = wordSq g := by
  rw [mean_eq, ← ex_proj_sq hr]
  refine expect_congr rfl fun ω _ => ?_
  unfold Mod16.P₁ proj aff; simp only [condMean_eq, mean_eq]

end

/-- **Lemma 48** -/
theorem packetComparison {r : ℕ} (hr : 3 ≤ r) : PacketComparison r := by
  haveI : NeZero r := ⟨by omega⟩
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨δr, h0, H⟩ := Packets.lemma48.{0} r hr
  refine ⟨δr, h0, fun δ d0 d1 => ?_⟩
  obtain ⟨C, c', C0, c0, H⟩ := H δ d0 d1
  refine ⟨C, c', C0, c0, fun ι _ _ v o τ f z n t oi ov up ag fr => ?_⟩
  have T : Mod16.Tests v δ fun i => (f i : Set (ι → Fin r)) :=
    { mono := fun i x y h hx => by
        -- replace the letters one after the other
        have h' : ∀ p, o p (x p) ≤ o p (y p) := fun p => by
          rcases h p with e | e
          · rw [e]
          · by_contra hc; exact absurd (ov p _ _ (not_le.1 hc).le) (not_le.2 e)
        have key : ∀ s : Finset ι, (fun p => if p ∈ s then y p else x p) ∈ f i := fun s => by
          induction s using Finset.induction_on with
          | empty => simpa using hx
          | insert p s hp ih =>
            have := up i _ ih p (y p) (by simpa [hp] using h' p)
            convert this using 1
            ext q; by_cases hq : q = p
            · subst hq; simp
            · simp [hq, mem_insert]
        simpa using key univ
      agree := fun i x h => by
        rw [not_and_or, not_le, not_le] at h
        rcases h with h | h
        · exact iff_of_false ((ag i x).1 h) (not_le.2 (lt_trans h (by linarith)))
        · exact iff_of_true ((ag i x).2 h) (le_of_lt (lt_trans (mul_pos (by linarith) d0) h))
      forbidden := by
        rintro ⟨W, h1, h2⟩
        exact fr W (fun p => Finite.injective_iff_bijective.1 (h1 p)) h2 }
  have := H ι v τ z n t (fun i => (f i : Set (ι → Fin r))) T
  have e : ∀ i, Mod16.diff v (f i : Set (ι → Fin r)) = fun ω => test (f i) ω - sgn v ω := fun i => by
    ext ω; unfold Mod16.diff test sgn; simp [Set.indicator_apply]; rfl
  simp only [e, mean_eq, P1_sq hr] at this
  simp only [← mean_eq, P1_sq hr] at this
  simp only [mean_eq] at this
  have ed : ∀ g : Fin r → ℝ, 𝔼 i, g i = (∑ i, g i) / r := fun g => by rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin]
  rw [ed, ed, ed]
  exact this

/-! ## Lemma 49 -/

section
variable {n d : ℕ}

lemma sliceMean_eq' (g : Finset (Fin n) → ℝ) : Mod16.sliceMean d g = E d g := by
  unfold Mod16.sliceMean E; rw [LastTools.smean, expect_eq_sum_div_card]

/-- the projection of `g` to affine functions -/
noncomputable def affProj (d : ℕ) (g : Finset (Fin n) → ℝ) (X : Finset (Fin n)) : ℝ := E d g + ∑ x ∈ X, cen d g x / vf n d

lemma E_lin_mul (h : d ≤ n) {c : Fin n → ℝ} (hc : ∑ x, c x = 0) (e : Fin n → ℝ) :
    E d (fun X => Last.lin c X * Last.lin e X) = vf n d * ∑ x, c x * e x := by
  have := LastTools.smean_mul (M := (univ : Finset (Fin n))) (k := d) (by simpa using h) (c := c) (by simpa using hc) e
  unfold E Last.lin vf; rw [this, card_univ, Fintype.card_fin]

lemma affProj_sq (h0 : 0 < d) (h : d < n) (g : Finset (Fin n) → ℝ) : E d (fun X => affProj d g X ^ 2) = layerSq d g := by
  have v0 := vf_pos h0 h
  have s0 : ∑ x, cen d g x / vf n d = 0 := by rw [← sum_div, sum_cen g (by omega), zero_div]
  have e : ∀ X, affProj d g X ^ 2 = E d g ^ 2 + 2 * E d g * Last.lin (fun x => cen d g x / vf n d) X + Last.lin (fun x => cen d g x / vf n d) X ^ 2 := fun X => by
    unfold affProj Last.lin; ring
  simp only [e]
  rw [E_add, E_add, E_const h.le, E_mul, E_lin h.le s0, E_lin_sq h.le s0]
  unfold layerSq; simp only [div_pow, ← sum_div]; field_simp; ring

lemma affProj_isProj (h0 : 0 < d) (h : d < n) (g : Finset (Fin n) → ℝ) : Mod16.IsProj d g (affProj d g) := by
  have v0 := vf_pos h0 h
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have s0 : ∑ x, cen d g x / vf n d = 0 := by rw [← sum_div, sum_cen g (by omega), zero_div]
  refine ⟨⟨_, _, fun X => rfl⟩, ?_⟩
  rintro l ⟨c₀, c, hl⟩
  rw [sliceMean_eq']
  set m := (∑ x, c x) / n with hm
  have cs : ∑ x, (c x - m) = 0 := by rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm]; field_simp; ring
  set L := Last.lin fun x => cen d g x / vf n d with hL
  have e : ∀ X : Finset (Fin n), X.card = d → (g X - affProj d g X) * l X =
      (c₀ + d * m) * g X - (c₀ + d * m) * E d g - (c₀ + d * m) * L X + (g X * Last.lin (fun x => c x - m) X) -
        E d g * Last.lin (fun x => c x - m) X - L X * Last.lin (fun x => c x - m) X := fun X hX => by
    have h1 : ∑ x ∈ X, c x = d * m + Last.lin (fun x => c x - m) X := by
      unfold Last.lin; rw [sum_sub_distrib, sum_const, hX, nsmul_eq_mul]; ring
    have h2 : affProj d g X = E d g + L X := rfl
    rw [hl, h1, h2]; ring
  rw [E_congr e, E_sub, E_sub, E_add, E_sub, E_sub, E_mul, E_mul, E_mul, E_const h.le, E_lin h.le s0, E_mul, E_lin h.le cs, E_lin_mul h.le s0, ← inner_cen cs]
  have : vf n d * ∑ x, cen d g x / vf n d * (c x - m) = ∑ x, (c x - m) * cen d g x := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by field_simp
  rw [this]; ring

end

/-- **Lemma 49**, (16.7) -/
theorem designAveraging {r : ℕ} (hr : 3 ≤ r) : DesignAveraging r := by
  haveI : NeZero r := ⟨by omega⟩
  obtain ⟨C, C0, H⟩ := Packets.lemma49.{0, 0, 0} r hr
  intro p₀ hp0
  refine ⟨C, C0, fun n d ι _ _ S₀ pk hS hd h1 h2 g => ?_⟩
  classical
  have n0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at h1; linarith
    · exact h
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have d0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp at h1; linarith
    · exact h
  have dn : d < n := by
    have : (d : ℝ) / n < 1 := by linarith
    rw [div_lt_one n0'] at this; exact_mod_cast this
  let Q := {q : Fin n // q ∉ Set.range pk}
  let e0 : Q ⊕ ι × Fin r ≃ Fin n := (Equiv.sumComm _ _).trans
    (((Equiv.ofInjective pk pk.injective).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range pk)))
  have el : ∀ q : Q, e0 (Sum.inl q) = q.1 := fun q => rfl
  have er : ∀ z, e0 (Sum.inr z) = pk z := fun z => rfl
  let S₁ : Finset Q := univ.filter fun q => q.1 ∈ S₀
  have c1 : S₁.card = S₀.card := by
    refine card_bij (fun q _ => q.1) (fun q hq => by simpa [S₁] using hq) (fun q _ q' _ h => Subtype.ext h) fun q hq => ?_
    exact ⟨⟨q, by rintro ⟨z, rfl⟩; exact hS z hq⟩, by simp [S₁, hq], rfl⟩
  have c2 : (Fintype.card Q : ℝ) = n - r * Fintype.card ι := by
    have h := Fintype.card_congr e0
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    have : (Fintype.card Q : ℝ) + Fintype.card ι * r = n := by exact_mod_cast h
    linarith
  obtain ⟨-, -, H1, H2, -⟩ := H Q ι (Fin n) S₁
  rw [c1, hd] at H1 H2
  have hrow : ∀ (σ : Equiv.Perm (Fin n)) (ω : ι → Fin r), Mod16.row S₁ (e0.trans σ) ω = (row S₀ pk ω).image σ := fun σ ω => by
    ext y
    unfold Mod16.row row
    simp only [mem_map, mem_disjSum, mem_image, mem_union, mem_univ, true_and, Equiv.coe_toEmbedding, Equiv.trans_apply]
    constructor
    · rintro ⟨z, (⟨q, hq, rfl⟩ | ⟨w, ⟨k, rfl⟩, rfl⟩), rfl⟩
      · exact ⟨q.1, Or.inl (by simpa [S₁] using hq), rfl⟩
      · exact ⟨pk (k, ω k), Or.inr ⟨k, rfl⟩, rfl⟩
    · rintro ⟨x, (hx | ⟨k, rfl⟩), rfl⟩
      · exact ⟨Sum.inl ⟨x, by rintro ⟨z, rfl⟩; exact hS z hx⟩, Or.inl ⟨_, by simp [S₁, hx], rfl⟩, rfl⟩
      · exact ⟨Sum.inr (k, ω k), Or.inr ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
  let T : Equiv.Perm (Fin n) ≃ (Q ⊕ ι × Fin r ≃ Fin n) :=
    { toFun := fun σ => e0.trans σ, invFun := fun τ => e0.symm.trans τ, left_inv := fun σ => by ext; simp, right_inv := fun τ => by ext; simp }
  have tr : ∀ F : (Q ⊕ ι × Fin r ≃ Fin n) → ℝ, Mod16.mean F = 𝔼 σ : Equiv.Perm (Fin n), F (e0.trans σ) := fun F => by
    rw [mean_eq]; exact (Fintype.expect_equiv T _ _ fun σ => rfl).symm
  have h3 := H1 g _ (affProj_isProj d0 dn g)
  have h4 := H2 g
  simp only [P1_sq hr, tr, hrow, sliceMean_eq', affProj_sq d0 dn, Fintype.card_fin, c2] at h3
  simp only [tr, hrow, sliceMean_eq', Fintype.card_fin, c2, mean_eq] at h4
  exact ⟨h3, h4⟩

end Locate
