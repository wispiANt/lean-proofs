module

public import LargeN.CoverDefs

@[expose] public section

/-! # Steps 3 (second half) and 4: the weights `y` and the packing `M₀` -/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type}

lemma stLdU_symm (U : Finset V) (x : Finset V → ℝ) (u v : V) : ldU U x u v = ldU U x v u := by
  simp only [ldU, and_comm]

/-- The load as a sum over the third vertex. -/
lemma stLdU_eq {U : Finset V} {y : Finset V → ℝ} (hy : ∀ T, y T ≠ 0 → #T = 3 ∧ T ⊆ U) {u v : V}
    (hu : u ∈ U) (hv : v ∈ U) (n : u ≠ v) : ldU U y u v = ∑ w ∈ U, y {u, v, w} := by
  symm
  have key : ∀ w, y {u, v, w} ≠ 0 → w ≠ u ∧ w ≠ v := by
    intro w h
    have h3 := (hy _ h).1
    constructor <;> rintro rfl
    · have : ({w, v, w} : Finset V) = {w, v} := by ext; simp; tauto
      rw [this, card_pair n] at h3; omega
    · have : ({u, w, w} : Finset V) = {u, w} := by ext; simp
      rw [this, card_pair n] at h3; omega
  refine sum_bij_ne_zero (fun w _ _ => {u, v, w}) ?_ ?_ ?_ ?_
  · intro w hw _
    rw [mem_filter, mem_powerset]
    refine ⟨?_, by simp, by simp⟩
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  · intro w _ h w' _ h' e
    have : w ∈ ({u, v, w'} : Finset V) := by rw [← e]; simp
    simp only [mem_insert, mem_singleton] at this
    have := key w h; tauto
  · intro T hT h
    obtain ⟨-, a, b⟩ := mem_filter.1 hT
    obtain ⟨h3, hs⟩ := hy T h
    have h2 : #((T.erase u).erase v) = 1 := by
      rw [card_erase_of_mem (mem_erase.2 ⟨n.symm, b⟩), card_erase_of_mem a, h3]
    obtain ⟨w, hw⟩ := card_eq_one.1 h2
    have hwT : w ∈ (T.erase u).erase v := by rw [hw]; simp
    have e : ({u, v, w} : Finset V) = T := by
      rw [← insert_erase a, ← insert_erase (mem_erase.2 ⟨n.symm, b⟩), hw]
    exact ⟨w, hs (mem_of_mem_erase (mem_of_mem_erase hwT)), by rw [e]; exact h, e⟩
  · intros; rfl

/-- The weights `y`. -/
def stY (W : Finset V) (R : V → V → Prop) (x : Finset V → ℝ) (b₀ b₁ κ : ℝ) (T : Finset V) : ℝ :=
  if Disjoint T W then b₀ * x T / (1 + κ) else
    if #(T ∩ W) = 1 ∧ ∀ a ∈ T, ∀ b ∈ T, ¬ R a b then b₁ * x T / (1 + κ) else 0

section

variable {W U : Finset V} {R G : V → V → Prop} {x : Finset V → ℝ} {b₀ b₁ κ : ℝ}

lemma stY_ne {T : Finset V} (h : stY W R x b₀ b₁ κ T ≠ 0) : x T ≠ 0 := by
  intro e; apply h; simp [stY, e]

lemma stY_bd {T : Finset V} {c : ℝ} (hx : 0 ≤ x T ∧ x T ≤ c) (h0 : 0 ≤ b₀ ∧ b₀ ≤ 2)
    (h1 : 0 ≤ b₁ ∧ b₁ ≤ 2) (hκ : 0 ≤ κ) :
    0 ≤ stY W R x b₀ b₁ κ T ∧ stY W R x b₀ b₁ κ T ≤ 2 * c := by
  have hc : 0 ≤ c := hx.1.trans hx.2
  have key : ∀ b : ℝ, 0 ≤ b ∧ b ≤ 2 → 0 ≤ b * x T / (1 + κ) ∧ b * x T / (1 + κ) ≤ 2 * c := by
    intro b hb
    have h2 : 0 ≤ b * x T := mul_nonneg hb.1 hx.1
    exact ⟨by positivity, (div_le_self h2 (by linarith)).trans
      (mul_le_mul hb.2 hx.2 hx.1 (by norm_num))⟩
  unfold stY
  split_ifs
  · exact key _ h0
  · exact key _ h1
  · exact ⟨le_rfl, by linarith⟩

/-- A triple of positive weight has all its pairs in `J`. -/
lemma stY_JJ (hs : ∀ T, x T ≠ 0 → ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G u v)
    (hR : ∀ v w, R v w → w ∈ W) {T : Finset V}
    (h : stY W R x b₀ b₁ κ T ≠ 0) : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → JJ G R W u v := by
  intro u hu v hv n
  refine ⟨hs T (stY_ne h) u hu v hv n, ?_⟩
  by_cases hd : Disjoint T W
  · have a := disjoint_left.1 hd hu
    have b := disjoint_left.1 hd hv
    exact ⟨fun c => a c.1, fun c => b (hR _ _ c), fun c => a (hR _ _ c)⟩
  · simp only [stY, if_neg hd] at h
    by_cases h1 : #(T ∩ W) = 1 ∧ ∀ a ∈ T, ∀ b ∈ T, ¬ R a b
    · refine ⟨fun c => ?_, h1.2 u hu v hv, h1.2 v hv u hu⟩
      have := one_lt_card.2 ⟨u, mem_inter.2 ⟨hu, c.1⟩, v, mem_inter.2 ⟨hv, c.2⟩, n⟩
      omega
    · rw [if_neg h1] at h; exact absurd rfl h

/-- Load of a pair outside `W`. -/
lemma stY_load0 (hκ : 0 ≤ κ) (hW : W ⊆ U) (hR : ∀ v w, R v w → v ∈ U \ W ∧ w ∈ W)
    (hx : ∀ T, x T ≠ 0 → #T = 3 ∧ T ⊆ U) {u v : V} (hu : u ∈ U \ W) (hv : v ∈ U \ W)
    (n : u ≠ v) : (1 + κ) * ldU U (stY W R x b₀ b₁ κ) u v =
      b₀ * ∑ w ∈ U \ W, x {u, v, w} + b₁ * ∑ w ∈ W with ¬ R u w ∧ ¬ R v w, x {u, v, w} := by
  have hk : 1 + κ ≠ 0 := by positivity
  rw [stLdU_eq (fun T h => hx T (stY_ne h)) (mem_sdiff.1 hu).1 (mem_sdiff.1 hv).1 n,
    ← sum_sdiff hW, mul_add, mul_sum, mul_sum, mul_sum, mul_sum, sum_filter]
  have hu' := (mem_sdiff.1 hu).2
  have hv' := (mem_sdiff.1 hv).2
  congr 1
  · refine sum_congr rfl fun w hw => ?_
    have hw' := (mem_sdiff.1 hw).2
    have : Disjoint ({u, v, w} : Finset V) W := by simp [hu', hv', hw']
    rw [stY, if_pos this]; field_simp
  · refine sum_congr rfl fun w hw => ?_
    have h1 : ¬ Disjoint ({u, v, w} : Finset V) W := by simp [hw]
    have h2 : ({u, v, w} : Finset V) ∩ W = {w} := by
      ext a; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, h⟩ <;> tauto
      · rintro rfl; tauto
    have h3 : (∀ a ∈ ({u, v, w} : Finset V), ∀ b ∈ ({u, v, w} : Finset V), ¬ R a b) ↔
        (¬ R u w ∧ ¬ R v w) := by
      constructor
      · intro h; exact ⟨h u (by simp) w (by simp), h v (by simp) w (by simp)⟩
      · rintro ⟨p, q⟩ a ha b hb hab
        have h4 := hR a b hab
        have h5 := (mem_sdiff.1 h4.1).2
        simp only [mem_insert, mem_singleton] at ha hb
        rcases hb with rfl | rfl | rfl
        · exact hu' h4.2
        · exact hv' h4.2
        · rcases ha with rfl | rfl | rfl
          · exact p hab
          · exact q hab
          · exact h5 hw
    rw [stY, if_neg h1, h2, card_singleton]
    by_cases h : ¬ R u w ∧ ¬ R v w
    · rw [if_pos ⟨rfl, h3.2 h⟩, if_pos h]; field_simp
    · rw [if_neg (fun c => h (h3.1 c.2)), if_neg h, mul_zero]

/-- Load of a pair with one end in `W`. -/
lemma stY_load1 (hκ : 0 ≤ κ) (hW : W ⊆ U) (hR : ∀ v w, R v w → v ∈ U \ W ∧ w ∈ W)
    (hx : ∀ T, x T ≠ 0 → #T = 3 ∧ T ⊆ U) {u v : V} (hu : u ∈ U \ W) (hv : v ∈ W)
    (huv : ¬ R u v) : (1 + κ) * ldU U (stY W R x b₀ b₁ κ) u v =
      b₁ * ∑ w ∈ U \ W with ¬ R w v, x {u, v, w} := by
  have hk : 1 + κ ≠ 0 := by positivity
  have hu' := (mem_sdiff.1 hu).2
  have n : u ≠ v := fun e => hu' (e ▸ hv)
  have hd : ∀ w, ¬ Disjoint ({u, v, w} : Finset V) W := fun w h =>
    disjoint_left.1 h (by simp : v ∈ _) hv
  have h0 : ∑ w ∈ W, stY W R x b₀ b₁ κ {u, v, w} = 0 := by
    refine sum_eq_zero fun w hw => ?_
    by_contra h
    have h3 := (hx _ (stY_ne h)).1
    have nw : v ≠ w := by
      rintro rfl
      have : ({u, v, v} : Finset V) = {u, v} := by ext; simp
      rw [this, card_pair n] at h3; omega
    have := one_lt_card.2 ⟨v, mem_inter.2 ⟨(by simp : v ∈ ({u, v, w} : Finset V)), hv⟩, w,
      mem_inter.2 ⟨(by simp : w ∈ ({u, v, w} : Finset V)), hw⟩, nw⟩
    rw [stY, if_neg (hd w), if_neg (by omega)] at h
    exact h rfl
  rw [stLdU_eq (fun T h => hx T (stY_ne h)) (mem_sdiff.1 hu).1 (hW hv) n,
    ← sum_sdiff hW, h0, add_zero, mul_sum, mul_sum, sum_filter]
  refine sum_congr rfl fun w hw => ?_
  have hw' := (mem_sdiff.1 hw).2
  have h2 : ({u, v, w} : Finset V) ∩ W = {v} := by
    ext a; simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩ <;> tauto
    · rintro rfl; tauto
  have h3 : (∀ a ∈ ({u, v, w} : Finset V), ∀ b ∈ ({u, v, w} : Finset V), ¬ R a b) ↔
      ¬ R w v := by
    constructor
    · intro h; exact h w (by simp) v (by simp)
    · intro p a ha b hb hab
      have h4 := hR a b hab
      have h5 := (mem_sdiff.1 h4.1).2
      simp only [mem_insert, mem_singleton] at ha hb
      rcases hb with rfl | rfl | rfl
      · exact hu' h4.2
      · rcases ha with rfl | rfl | rfl
        · exact huv hab
        · exact h5 hv
        · exact p hab
      · exact hw' h4.2
  rw [stY, if_neg (hd w), h2, card_singleton]
  by_cases h : ¬ R w v
  · rw [if_pos ⟨rfl, h3.2 h⟩, if_pos h]; field_simp
  · rw [if_neg (fun c => h (h3.1 c.2)), if_neg h, mul_zero]

end

/-- The `y`-loads of `J` are the `x`-loads up to `6κ₀`. -/
lemma stY_load {adj H G R : V → V → Prop} {U W : Finset V} {x : Finset V → ℝ}
    {τ z ε δ' b₀ b₁ κ₀ : ℝ} (hw : WROK adj U H G x τ z ε δ' W R)
    (hG : ∀ a b, G a b → G b a) (hGs : ∀ a b, G a b → a ∈ U ∧ b ∈ U ∧ a ≠ b)
    (hx : ∀ T, x T ≠ 0 → #T = 3 ∧ T ⊆ U)
    (hκ : κ₀ = (#U : ℝ) ^ (-(1 / 20) : ℝ)) (h0 : 0 ≤ b₀ ∧ b₀ ≤ 2) (h1 : 0 ≤ b₁ ∧ b₁ ≤ 2)
    (e1 : b₁ * ((1 - rho #U) * (1 - rr #U)) = 1)
    (e0 : b₀ * (1 - rho #U) + b₁ * (rho #U * (1 - rr #U) ^ 2) = 1) {u v : V}
    (huv : JJ G R W u v) :
    |(1 + 6 * κ₀) * ldU U (stY W R x b₀ b₁ (6 * κ₀)) u v - ldU U x u v| ≤ 6 * κ₀ := by
  have hk : 0 ≤ κ₀ := by rw [hκ]; positivity
  have hRR : ∀ v w, R v w → v ∈ U \ W ∧ w ∈ W := fun v w h =>
    ⟨(hw.rsub v w h).1, (hw.rsub v w h).2.1⟩
  have one : ∀ a b, G a b → a ∈ U \ W → b ∈ W → ¬ R a b →
      |(1 + 6 * κ₀) * ldU U (stY W R x b₀ b₁ (6 * κ₀)) a b - ldU U x a b| ≤ 6 * κ₀ := by
    intro a b g ha hb hab
    rw [stY_load1 (by positivity) hw.sub hRR hx ha hb hab]
    have l := hw.l3 a ha b hb g
    rw [← hκ] at l
    set S := ∑ w ∈ U \ W with ¬ R w b, x {a, b, w}
    set L := ldU U x a b
    have e : b₁ * S - L = b₁ * (S - (1 - rho #U) * (1 - rr #U) * L) := by
      linear_combination L * e1
    rw [e, abs_mul, abs_of_nonneg h1.1]
    nlinarith [abs_nonneg (S - (1 - rho #U) * (1 - rr #U) * L)]
  obtain ⟨g, nW, r1, r2⟩ := huv
  obtain ⟨hu, hv, n⟩ := hGs u v g
  by_cases huW : u ∈ W
  · have hvW : v ∉ W := fun c => nW ⟨huW, c⟩
    rw [stLdU_symm U _ u v, stLdU_symm U x u v]
    exact one v u (hG _ _ g) (mem_sdiff.2 ⟨hv, hvW⟩) huW r2
  by_cases hvW : v ∈ W
  · exact one u v g (mem_sdiff.2 ⟨hu, huW⟩) hvW r1
  have hu' := mem_sdiff.2 ⟨hu, huW⟩
  have hv' := mem_sdiff.2 ⟨hv, hvW⟩
  rw [stY_load0 (by positivity) hw.sub hRR hx hu' hv' n]
  have l := hw.l1 u hu v hv g
  have l' := hw.l2 u hu' v hv' g
  rw [← hκ] at l l'
  set S := ∑ w ∈ U \ W, x {u, v, w}
  set S' := ∑ w ∈ W with ¬ R u w ∧ ¬ R v w, x {u, v, w}
  set L := ldU U x u v
  have e : b₀ * S + b₁ * S' - L = b₀ * (S - (1 - rho #U) * L) +
      b₁ * (S' - rho #U * (1 - rr #U) ^ 2 * L) := by linear_combination L * e0
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h0.1]
  nlinarith [abs_nonneg (S - (1 - rho #U) * L), abs_nonneg (S' - rho #U * (1 - rr #U) ^ 2 * L)]

/-- Everything needed about large `m`. -/
lemma stage_large : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 8 ≤ m ∧ 0 < rho m ∧ rho m ≤ 1 / 25 ∧ 0 < rr m ∧
    rr m ≤ 1 / 25 ∧
    24 * (m : ℝ) ^ (-(1 / 20) : ℝ) + (m : ℝ) ^ (-10 * ea) ≤ (m : ℝ) ^ (-9 * ea) := by
  have ha : (0 : ℝ) < ea := by norm_num [ea]
  have t := (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop (α := ℕ)
  obtain ⟨m₁, h₁⟩ := Filter.eventually_atTop.1
    (t.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 25 by norm_num)))
  refine ⟨max m₁ 8, fun m hm => ?_⟩
  have h8 : 8 ≤ m := (le_max_right _ _).trans hm
  have h := h₁ m ((le_max_left _ _).trans hm)
  simp only [Function.comp] at h
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have m0 : (0 : ℝ) < m := by linarith
  refine ⟨h8, by unfold rho; positivity, h, by unfold rr; positivity,
    (Real.rpow_le_rpow_of_exponent_le m1 (by linarith)).trans h, ?_⟩
  have e1 : (m : ℝ) ^ (-10 * ea) = (m : ℝ) ^ (-9 * ea) * (m : ℝ) ^ (-ea) := by
    rw [← Real.rpow_add m0]; ring_nf
  have e2 : (m : ℝ) ^ (-(1 / 20) : ℝ) ≤ (m : ℝ) ^ (-9 * ea) * (m : ℝ) ^ (-ea) := by
    rw [← Real.rpow_add m0]
    exact Real.rpow_le_rpow_of_exponent_le m1 (by norm_num [ea])
  have p : 0 < (m : ℝ) ^ (-9 * ea) := by positivity
  rw [e1]; nlinarith

/-- The constants `b₀`, `b₁`. -/
lemma stage_b {ρ r : ℝ} (h1 : 0 < ρ) (h2 : ρ ≤ 1 / 25) (h3 : 0 < r) (h4 : r ≤ 1 / 25) :
    ∃ b₀ b₁ : ℝ, (0 ≤ b₀ ∧ b₀ ≤ 2) ∧ (0 ≤ b₁ ∧ b₁ ≤ 2) ∧ b₁ * ((1 - ρ) * (1 - r)) = 1 ∧
      b₀ * (1 - ρ) + b₁ * (ρ * (1 - r) ^ 2) = 1 := by
  have p : 0 < 1 - ρ := by linarith
  have q : 0 < 1 - r := by linarith
  have hq : ρ * (1 - r) / (1 - ρ) ≤ 1 := by rw [div_le_one p]; nlinarith
  have hq0 : 0 ≤ ρ * (1 - r) / (1 - ρ) := by positivity
  refine ⟨1 / (1 - ρ) * (1 - ρ * (1 - r) / (1 - ρ)), 1 / ((1 - ρ) * (1 - r)),
    ⟨mul_nonneg (by positivity) (by linarith), ?_⟩, ⟨by positivity, ?_⟩, ?_, ?_⟩
  · have : 1 / (1 - ρ) ≤ 2 := by rw [div_le_iff₀ p]; linarith
    have : 0 < 1 / (1 - ρ) := by positivity
    nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · field_simp
  · field_simp; ring

/-- The dyadic sets of `dag3`. -/
def stD (adj : V → V → Prop) (U W : Finset V) (s : Bool) (j : ℕ) : Finset V :=
  {u ∈ U \ W | 2 ^ j ≤ #(nb adj U s u) ∧ #(nb adj U s u) < 2 ^ (j + 1)}

/-- The list of the sets `D`. -/
def stFam (adj : V → V → Prop) (U W : Finset V) : Finset (Finset V) :=
  ((univ ×ˢ U).image fun p : Bool × V => nb adj (U \ W) p.1 p.2) ∪
  ((univ ×ˢ U).image fun p : Bool × V => nb adj W p.1 p.2) ∪
  ((univ ×ˢ range (#U + 1)).image fun p : Bool × ℕ => stD adj U W p.1 p.2)

lemma stNb_sub (adj : V → V → Prop) (U : Finset V) (s : Bool) (v : V) : nb adj U s v ⊆ U := by
  unfold nb; split_ifs <;> exact filter_subset _ _

lemma stFam_card (adj : V → V → Prop) (U W : Finset V) (h : 8 ≤ #U) :
    #(stFam adj U W) ≤ #U ^ 2 := by
  have a := card_image_le (s := (univ : Finset Bool) ×ˢ U) (f := fun p => nb adj (U \ W) p.1 p.2)
  have b := card_image_le (s := (univ : Finset Bool) ×ˢ U) (f := fun p => nb adj W p.1 p.2)
  have c := card_image_le (s := (univ : Finset Bool) ×ˢ range (#U + 1))
    (f := fun p => stD adj U W p.1 p.2)
  simp only [card_product, card_univ, Fintype.card_bool, card_range] at a b c
  have d : #(stFam adj U W) ≤ 2 * #U + 2 * #U + 2 * (#U + 1) :=
    (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add a b)) c)
  nlinarith

lemma stFam_sub (adj : V → V → Prop) {U W : Finset V} (h : W ⊆ U) :
    ∀ D ∈ stFam adj U W, D ⊆ U := by
  intro D hD
  simp only [stFam, mem_union, mem_image] at hD
  rcases hD with (⟨p, -, rfl⟩ | ⟨p, -, rfl⟩) | ⟨p, -, rfl⟩
  · exact (stNb_sub _ _ _ _).trans sdiff_subset
  · exact (stNb_sub _ _ _ _).trans h
  · exact (filter_subset _ _).trans sdiff_subset

/-- Steps 3 and 4. -/
theorem stage (hR : RoundStmt) : StageStmt := by
  obtain ⟨m₁, hR⟩ := hR
  obtain ⟨m₂, hL⟩ := stage_large
  intro B hB
  refine ⟨2 * B + 1, by linarith, max m₁ m₂, ?_⟩
  intro V adj H G R U W x τ z ε δ' k₀ hT hm hG hX hw
  obtain ⟨h8, r1, r2, r3, r4, hbig⟩ := hL #U ((le_max_right _ _).trans hm)
  obtain ⟨b₀, b₁, h0, h1, e1, e0⟩ := stage_b r1 r2 r3 r4
  have hm0 : (0 : ℝ) < #U := by exact_mod_cast (by omega : 0 < #U)
  set K : ℝ := (#U : ℝ) ^ (1 / 8 : ℝ) with hK
  have K0 : 0 < K := by positivity
  set κ₀ : ℝ := (#U : ℝ) ^ (-(1 / 20) : ℝ) with hκ
  have k0 : 0 < κ₀ := by positivity
  set y := stY W R x b₀ b₁ (6 * κ₀) with hy
  have hGs : ∀ a b, G a b → a ∈ U ∧ b ∈ U ∧ a ≠ b := fun a b g =>
    ⟨(hG.sub a b g).1, (hG.sub a b g).2.1, (hG.sub a b g).2.2.1⟩
  have hx3 : ∀ T, x T ≠ 0 → #T = 3 ∧ T ⊆ U := fun T h =>
    ⟨hT.card_tr (hX.supp T h).2.1, (hX.supp T h).1⟩
  have hyJ : ∀ T, y T ≠ 0 → ∀ u ∈ T, ∀ v ∈ T, u ≠ v → JJ G R W u v := fun T h =>
    stY_JJ (fun T h => (hX.supp T h).2.2) (fun a b h => (hw.rsub a b h).2.1) h
  have hl : ∀ u v, JJ G R W u v → |(1 + 6 * κ₀) * ldU U y u v - ldU U x u v| ≤ 6 * κ₀ :=
    fun u v h => stY_load hw hG.symm hGs hx3 hκ h0 h1 e1 e0 h
  have hl1 : ∀ u v, JJ G R W u v → ldU U y u v ≤ 1 := fun u v h => by
    have a := (abs_le.1 (hl u v h)).2
    have b := hX.load u v h.1
    by_contra c; nlinarith [not_le.1 c]
  obtain ⟨M, hM, hM1, hM2⟩ := hR V U (JJ G R W) y (stFam adj U W) ((le_max_left _ _).trans hm)
    (stFam_card adj U W h8) (stFam_sub adj hw.sub)
    (fun u v h => ⟨hG.symm _ _ h.1, fun c => h.2.1 c.symm, h.2.2.2, h.2.2.1⟩)
    (fun u v h => hGs u v h.1)
    (fun T => by
      have b := stY_bd (W := W) (R := R) (hX.bd T) h0 h1 (by positivity : 0 ≤ 6 * κ₀)
      refine ⟨b.1, b.2.trans ?_⟩
      rw [← mul_div_assoc]; gcongr; norm_num)
    (fun T h => ⟨(hx3 T (stY_ne h)).1, (hx3 T (stY_ne h)).2, hyJ T h⟩) hl1
  have key : ∀ v ∈ U, ∀ D ∈ stFam adj U W, (#{u ∈ D | JJ G R W v u ∧ ¬ Cov M v u} : ℝ) ≤
      (2 * B + 1) * K + (#U : ℝ) ^ (-9 * ea) * #D := by
    intro v hv D hD
    refine (hM2 v hv D hD).trans ?_
    have s1 : ∑ u ∈ D with JJ G R W v u, (1 - ldU U y v u) ≤
        ∑ u ∈ D with JJ G R W v u, ((1 - ldU U x v u) + 12 * κ₀) := by
      refine sum_le_sum fun u hu => ?_
      have j := (mem_filter.1 hu).2
      have a := (abs_le.1 (hl v u j)).1
      nlinarith [hl1 v u j]
    have s2 : ∑ u ∈ D with JJ G R W v u, (1 - ldU U x v u) ≤ B * K := by
      refine (sum_le_sum_of_subset_of_nonneg ?_ ?_).trans (hX.star v hv)
      · intro u hu
        have j := (mem_filter.1 hu).2
        exact mem_filter.2 ⟨(hGs _ _ j.1).2.1, j.1⟩
      · intro u hu _
        linarith [hX.load v u (mem_filter.1 hu).2]
    have s3 : (#{u ∈ D | JJ G R W v u} : ℝ) ≤ #D := by exact_mod_cast card_filter_le _ _
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at s1
    have s4 := mul_le_mul_of_nonneg_right s3 (by positivity : 0 ≤ 12 * κ₀)
    have s5 := mul_le_mul_of_nonneg_right hbig (Nat.cast_nonneg (α := ℝ) #D)
    linarith
  refine ⟨M, ⟨fun T h => ?_, hM1⟩, ?_, ?_, ?_, ?_⟩
  · have := hX.supp T (stY_ne (hM T h)); exact ⟨this.1, this.2.1⟩
  · rintro a b ⟨n, T, h, ha, hb⟩; exact hyJ T (hM T h) a ha b hb n
  · intro v hv s
    refine key v hv _ (mem_union_left _ (mem_union_left _ (mem_image.2 ⟨(s, v), ?_, rfl⟩)))
    simp [hv]
  · intro v hv s
    have hv := (mem_sdiff.1 hv).1
    refine key v hv _ (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨(s, v), ?_, rfl⟩)))
    simp [hv]
  · intro v hv s j
    rw [← filter_filter]
    change (#{u ∈ stD adj U W s j | _} : ℝ) ≤ _ + _ * (#(stD adj U W s j) : ℝ)
    by_cases hj : j ≤ #U
    · refine key v hv _ (mem_union_right _ (mem_image.2 ⟨(s, j), ?_, rfl⟩))
      simp; omega
    · have : stD adj U W s j = ∅ := by
        refine filter_eq_empty_iff.2 fun u _ h => ?_
        have := card_le_card (stNb_sub adj U s u)
        have := Nat.lt_two_pow_self (n := j)
        omega
      rw [this]; simp; positivity

end LargeN
