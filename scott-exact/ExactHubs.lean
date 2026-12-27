module

public import Target

@[expose] public section

/- Adapted from TwoColours.of_hubBound in the earlier asymptotic proof.
Use a fixed cutoff depending on the degree fraction. Simplicity bounds
all discarded edges by an absolute constant after this cutoff is fixed. -/
open Finset TwoColours
namespace ExactSplit

theorem large {r : ℕ} (hr : 4 ≤ r) (input : EqualSaving r)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ M : ℕ, ∀ (X : Type) [Fintype X] [DecidableEq X] (H : Family X),
    M ≤ H.card → (∀ e ∈ H, e.card = r) →
    (∃ i, ρ * H.card < deg H i) → Good r H := by
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let ε := (ρ/2)^2 / (2560 * 2^r)
  have hε : 0 < ε := by unfold ε; positivity
  let δ := min ρ ((ε/2)^2 / (2*r))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((r:ℝ) / δ)
  obtain ⟨M,hM⟩ := exists_nat_gt ((2:ℝ)^n / (min ε ρ/2))
  refine ⟨M, ?_⟩
  intro X _ _ H hm he hv
  obtain ⟨v,hv⟩ := hv
  have budget : (2:ℝ)^n ≤ min ε ρ/2 * H.card := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < min ε ρ/2)).mp
      (hM.le.trans (Nat.cast_le.mpr hm))
  have hbudget : (2:ℝ)^n ≤ ε/2 * H.card := budget.trans (by gcongr; exact min_le_left _ _)
  have hsmall : (2:ℝ)^n ≤ ρ/2 * H.card := budget.trans (by gcongr; exact min_le_right _ _)
  have hm' : 0 < (H.card : ℝ) := lt_of_le_of_ne (by positivity) (by
    intro h
    rw [← h, mul_zero] at hbudget
    exact not_lt_of_ge hbudget (by positivity))
  let D := univ.filter fun i => δ * H.card < deg H i
  have hc : D.card ≤ n := by
    have ht : (D.card:ℝ) * (δ * H.card) ≤ r * (H.card:ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact (sum_le_sum fun i hi => (mem_filter.mp hi).2.le).trans (total_deg H he D)
    rw [← mul_assoc] at ht
    exact Nat.cast_le (α := ℝ) |>.mp ((le_div_iff₀ hd).mpr
      ((mul_le_mul_iff_left₀ hm').mp ht) |>.trans hn.le)
  let G := H.filter fun e => ¬ e ⊆ D
  have hD : v ∈ D := mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hm'.le) hv⟩
  have h2 : (2:ℝ)^D.card ≤ 2^n := pow_le_pow_right₀ (by norm_num) hc
  let U := G.filter (v ∈ ·)
  have hu : ρ/2 * H.card < (U.card : ℝ) := by
    have sub : H.filter (v ∈ ·) ⊆ U ∪ D.powerset := by
      intro e h
      obtain ⟨hh,hv'⟩ := mem_filter.mp h
      by_cases hd' : e ⊆ D
      · exact mem_union_right _ (mem_powerset.mpr hd')
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hh,hd'⟩,hv'⟩)
    have bound := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card sub).trans (card_union_le _ _))
    simp only [card_powerset, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at bound
    unfold deg at hv
    linarith
  let P := (G ×ˢ G).filter fun ef => ((ef.1 ∩ D) ∩ (ef.2 ∩ D)).Nonempty
  have hP : (ρ/2 * H.card)^2 ≤ (P.card : ℝ) := by
    have sub : U ×ˢ U ⊆ P := by
      intro ef h
      obtain ⟨h₁,h₂⟩ := mem_product.mp h
      obtain ⟨a,b⟩ := mem_filter.mp h₁
      obtain ⟨c,d⟩ := mem_filter.mp h₂
      exact mem_filter.mpr ⟨mem_product.mpr ⟨a,c⟩, v,
        mem_inter.mpr ⟨mem_inter.mpr ⟨b,hD⟩,mem_inter.mpr ⟨d,hD⟩⟩⟩
    have hb := Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub)
    rw [card_product, Nat.cast_mul, ← sq] at hb
    exact le_trans (by gcongr) hb
  have hG : 0 < (G.card : ℝ) := lt_of_lt_of_le
    (lt_trans (by positivity) hu) (Nat.cast_le.mpr (card_filter_le _ _))
  have hGH : (G.card : ℝ) ≤ H.card := Nat.cast_le.mpr (card_filter_le _ _)
  obtain ⟨x,_,hx,_,hi,_,ha,hb'⟩ := input X G D
    (fun e h => he e (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have hv : ∑ i ∈ Dᶜ, 2 * deg H i ^ 2 ≤ (ε/2 * H.card)^2 := by
    calc
      _ ≤ ∑ i ∈ Dᶜ, 2 * (δ * H.card) * deg H i := by
        refine sum_le_sum fun i h => ?_
        have hi' : deg H i ≤ δ * H.card := le_of_not_gt fun h' =>
          mem_compl.mp h (mem_filter.mpr ⟨mem_univ _, h'⟩)
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by gcongr) (by unfold deg; positivity)
      _ ≤ 2 * (δ * H.card) * (r * (H.card:ℝ)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (total_deg H he _) (by positivity)
      _ ≤ 2 * ((ε/2)^2 / (2*r) * H.card) * (r * (H.card:ℝ)) := by
        gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  obtain ⟨y,hy,hy'⟩ := round H (load H x) (load H (blue x)) Dᶜ x hx
    (fun i h => hi i (by simpa using h))
  simp only [loss, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add] at hy'
  have hsq := hy'.trans hv
  have hbound (z : X → ℝ) (hz : valid z) (a : ℝ)
      (hg : 2^r * load G z * G.card ≤ (G.card : ℝ)^2 - P.card / (2560 : ℝ))
      (ha' : (a - load H z)^2 ≤ (ε/2 * H.card)^2) :
      2^r * a ≤ H.card := by
    have h1 : a - load H z ≤ ε/2 * H.card :=
      le_of_sq_le_sq ha' (by positivity)
    have h4 : load H z ≤ load G z + (2:ℝ)^D.card := load_restore H D hz
    have h5 : a ≤ load G z + ε * H.card := by linarith only [h1,h4,h2,hbudget]
    have h6 : 2^r * (ε * H.card) * G.card ≤ (P.card : ℝ) / 2560 := by
      calc
        _ ≤ 2^r * (ε * H.card) * (H.card : ℝ) := by gcongr
        _ = (ρ/2 * H.card)^2 / 2560 := by unfold ε; field_simp
        _ ≤ _ := by gcongr
    apply (mul_le_mul_iff_left₀ hG).mp
    have h7 := mul_le_mul_of_nonneg_right hGH hG.le
    have h8 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (2:ℝ)^r)) hG.le
    linarith only [h6,h7,h8,hg]
  let A := univ.filter fun i => y i = 1
  have eqA : (fun i => if i ∈ A then (1:ℝ) else 0) = y := by
    funext i
    rcases hy i with h | h <;> simp [A,h]
  have eqB : (fun i => if i ∈ Aᶜ then (1:ℝ) else 0) = blue y := by
    funext i
    rcases hy i with h | h <;> simp [A,h,blue]
  refine ⟨A, ?_, ?_⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← integral_load, eqA]
    exact hbound x hx _ ha ((le_add_of_nonneg_right (sq_nonneg _)).trans hsq)
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← integral_load, eqB]
    exact hbound _ (flip_valid hx) _ hb' ((le_add_of_nonneg_left (sq_nonneg _)).trans hsq)

end ExactSplit
