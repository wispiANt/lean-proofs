module

public import LargeN.CoverDefs

@[expose] public section

/-! # Step 8: pairing inside `W` (proof of `InsideStmt`) -/

open Finset Filter
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type}

/-! ## Large `m` -/

/-- Smaller powers lose against larger ones. -/
lemma ins_ev {α β : ℝ} (h : α < β) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, C * (m : ℝ) ^ α ≤ (m : ℝ) ^ β := by
  have h1 := ((tendsto_rpow_atTop (sub_pos.2 h)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop C
  filter_upwards [h1, eventually_ge_atTop 1] with m hm h0
  have hp : (0 : ℝ) < m := by exact_mod_cast h0
  calc C * (m : ℝ) ^ α ≤ (m : ℝ) ^ (β - α) * (m : ℝ) ^ α :=
        mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by rw [← Real.rpow_add hp]; congr 1; ring

/-- The exponential term is small. -/
lemma ins_exp : ∀ᶠ m : ℕ in atTop,
    3 * (m : ℝ) ^ 4 * Real.exp (-(m : ℝ) ^ (1 / 20 : ℝ) / 2) ≤ 1 / 4 := by
  have h1 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 80 (1 / 2) (by norm_num)).comp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually_le_const
    (show (0 : ℝ) < 1 / 12 by norm_num)
  filter_upwards [h1] with m hm
  simp only [Function.comp] at hm
  rw [← Real.rpow_mul (by positivity)] at hm
  norm_num at hm
  have e : -(m : ℝ) ^ (1 / 20 : ℝ) / 2 = -(1 / 2 * (m : ℝ) ^ (1 / 20 : ℝ)) := by ring
  rw [e]; norm_num; linarith

/-- All inequalities that need a large `m`. -/
structure InsBig (c₀ : ℝ) (k₀ j m : ℕ) (ψ t : ℝ) : Prop where
  one : 1 ≤ m
  ψ0 : 0 ≤ ψ
  t0 : 0 ≤ t
  rate : 22 * (m : ℝ) ^ (-ea / 2) + 2 / c₀ * (m : ℝ) ^ (-(4 / 5) : ℝ) ≤ ψ
  deg : ∀ s : ℝ, (m : ℝ) ^ (2 / 5 : ℝ) ≤ s →
    0.02 * s + (2 * ψ * s + t) ≤ (s - 1) / 10 ∧ 4 * (j : ℝ) + 41 ≤ s
  cr : ∀ s : ℝ, (m : ℝ) ^ (9 / 10 : ℝ) ≤ s → 2 * ψ * s + t ≤ c₀ / 2 * s
  fin : ((m : ℝ) ^ (2 * k₀) * 2 ^ (k₀ ^ 2)) * ψ ^ j + 3 * (m : ℝ) ^ 4 * Real.exp (-t / 2) < 1
  out : 2 * ψ ≤ (m : ℝ) ^ (-ea / 4) ∧ t ≤ (m : ℝ) ^ (1 / 10 : ℝ)

lemma ins_big (c₀ : ℝ) (k₀ j : ℕ) (hc : 0 < c₀) (hj : 2 * (k₀ : ℝ) < ea / 3 * j) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
      InsBig c₀ k₀ j m ((m : ℝ) ^ (-ea / 3)) ((m : ℝ) ^ (1 / 20 : ℝ)) := by
  have he : ea = 1 / 10 ^ 5 := rfl
  have ha : 0 < ea := by rw [he]; positivity
  rw [← eventually_atTop]
  filter_upwards [eventually_ge_atTop 1,
    ins_ev (show -ea / 2 < -ea / 3 by linarith) 44,
    ins_ev (show (-(4 / 5) : ℝ) < -ea / 3 by rw [he]; norm_num) (4 / c₀),
    ins_ev (show -ea / 3 < 0 by linarith) 100,
    ins_ev (show -ea / 3 < 0 by linarith) (8 / c₀),
    ins_ev (show (1 / 20 : ℝ) < 2 / 5 by norm_num) 40,
    ins_ev (show (0 : ℝ) < 2 / 5 by norm_num) (4 * j + 41),
    ins_ev (show (1 / 20 : ℝ) < 9 / 10 by norm_num) (4 / c₀),
    ins_ev (show 2 * (k₀ : ℝ) + -ea / 3 * j < 0 by linarith) (4 * 2 ^ (k₀ ^ 2)),
    ins_exp,
    ins_ev (show -ea / 3 < -ea / 4 by linarith) 2,
    ins_ev (show (1 / 20 : ℝ) < 1 / 10 by norm_num) 1]
    with m h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have hp : (0 : ℝ) < m := by exact_mod_cast h1
  rw [Real.rpow_zero] at h4 h5 h7 h9
  have hψ : 0 ≤ (m : ℝ) ^ (-ea / 3) := by positivity
  have ht : 0 ≤ (m : ℝ) ^ (1 / 20 : ℝ) := by positivity
  refine ⟨h1, hψ, ht, ?_, ?_, ?_, ?_, h11, by linarith⟩
  · have : 4 / c₀ * (m : ℝ) ^ (-(4 / 5) : ℝ) = 2 * (2 / c₀ * (m : ℝ) ^ (-(4 / 5) : ℝ)) := by ring
    linarith
  · intro s hs
    have h0 : 41 ≤ s := by have : (0 : ℝ) ≤ j := by positivity
                           linarith
    have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ s by linarith)
    constructor <;> linarith
  · intro s hs
    have hs0 : 0 ≤ s := le_trans (by positivity) hs
    have a1 : (m : ℝ) ^ (-ea / 3) ≤ c₀ / 8 := by
      rw [div_mul_eq_mul_div, div_le_one hc] at h5; linarith
    have a2 : (m : ℝ) ^ (1 / 20 : ℝ) ≤ c₀ / 4 * s := by
      have := h8.trans hs
      rw [div_mul_eq_mul_div, div_le_iff₀ hc] at this; linarith
    have := mul_le_mul_of_nonneg_right a1 hs0
    linarith
  · have e : (m : ℝ) ^ (2 * k₀) * ((m : ℝ) ^ (-ea / 3)) ^ j = (m : ℝ) ^ (2 * (k₀ : ℝ) + -ea / 3 * j) := by
      rw [show 2 * (k₀ : ℝ) = ((2 * k₀ : ℕ) : ℝ) by push_cast; ring, Real.rpow_add hp,
        Real.rpow_natCast, Real.rpow_mul hp.le, Real.rpow_natCast]
    have : (m : ℝ) ^ (2 * k₀) * 2 ^ (k₀ ^ 2) * ((m : ℝ) ^ (-ea / 3)) ^ j ≤ 1 / 4 := by
      rw [mul_right_comm, e]; linarith
    linarith

/-! ## Test sets and matchings -/

/-- The pairs from `w` to `Y`. -/
def tT (w : V) (Y : Finset V) : Finset (Finset V) := (Y.erase w).image fun y => {w, y}

lemma pair_inj {w x y : V} (h : ({w, x} : Finset V) = {w, y}) : x = y := by
  have h1 : x ∈ ({w, y} : Finset V) := h ▸ by simp
  have h2 : y ∈ ({w, x} : Finset V) := h ▸ by simp
  simp only [mem_insert, mem_singleton] at h1 h2
  rcases h1 with rfl | h1
  · rcases h2 with h2 | h2 <;> exact h2.symm
  · exact h1

lemma tT_card_le (w : V) (Y : Finset V) : #(tT w Y) ≤ #Y :=
  card_image_le.trans (card_le_card (erase_subset _ _))

lemma tT_mem {w : V} {Y : Finset V} {e : Finset V} (h : e ∈ tT w Y) : w ∈ e := by
  obtain ⟨y, -, rfl⟩ := mem_image.1 h; simp

lemma tT_inter (U : Finset (Finset V)) (w : V) (Y : Finset V) :
    #(U ∩ tT w Y) = #{y ∈ Y | w ≠ y ∧ {w, y} ∈ U} := by
  rw [← card_image_of_injOn (f := fun y => ({w, y} : Finset V)) fun x _ y _ h => pair_inj h]
  congr 1; ext e
  simp only [tT, mem_inter, mem_image, mem_erase, mem_filter]
  constructor
  · rintro ⟨h, y, ⟨a, b⟩, rfl⟩; exact ⟨y, ⟨b, a.symm, h⟩, rfl⟩
  · rintro ⟨y, ⟨a, b, c⟩, rfl⟩; exact ⟨c, y, ⟨b.symm, a⟩, rfl⟩

lemma pms_edge {Γ : V → V → Prop} {X : Finset V} {M : Finset (Finset V)} (h : M ∈ pms Γ X)
    {e : Finset V} (he : e ∈ M) : ∃ x y, x ≠ y ∧ Γ x y ∧ e = {x, y} ∧ x ∈ X ∧ y ∈ X := by
  obtain ⟨h1, h2, -⟩ := mem_filter.1 h
  obtain ⟨x, y, n, g, rfl⟩ := h2 e he
  have := mem_powerset.1 (mem_powerset.1 h1 he)
  exact ⟨x, y, n, g, rfl, this (by simp), this (by simp)⟩

lemma pms_sub {Γ : V → V → Prop} {X : Finset V} {M : Finset (Finset V)} (h : M ∈ pms Γ X)
    {e : Finset V} (he : e ∈ M) : e ⊆ X :=
  mem_powerset.1 (mem_powerset.1 (mem_filter.1 h).1 he)

/-- What is needed of the family of choices of one step. -/
structure ChOK (𝓜 : Finset (Finset (Finset V))) (U : Finset (Finset V))
    (𝓣 : Finset (Finset (Finset V))) (q : Finset V → ℝ) (j : ℕ) : Prop where
  ne : 𝓜.Nonempty
  disj : ∀ M ∈ 𝓜, Disjoint M U
  one : ∀ M ∈ 𝓜, ∀ T ∈ 𝓣, #(M ∩ T) ≤ 1
  pr : ∀ J : Finset (Finset V), #J ≤ j → (#{M ∈ 𝓜 | J ⊆ M} : ℝ) ≤ (∏ b ∈ J, q b) * #𝓜

lemma chOK_triv (U : Finset (Finset V)) (𝓣 : Finset (Finset (Finset V))) (q : Finset V → ℝ) (j : ℕ)
    (hq : ∀ b, 0 ≤ q b) : ChOK {∅} U 𝓣 q j := by
  refine ⟨by simp, by simp, by simp, fun J _ => ?_⟩
  rcases J.eq_empty_or_nonempty with rfl | h
  · simp
  · rw [filter_false_of_mem]
    · simpa using prod_nonneg fun b _ => hq b
    · intro M hM; rw [mem_singleton.1 hM, subset_empty]; exact h.ne_empty

/-- The pairs neither in `H` nor used. -/
def iG (H : V → V → Prop) (U : Finset (Finset V)) (x y : V) : Prop := ¬ H x y ∧ {x, y} ∉ U

/-- A matching step. -/
lemma chOK_match (hM : MatchStmt) {H : V → V → Prop} {U : Finset (Finset V)} {S X : Finset V}
    {𝓣 : Finset (Finset (Finset V))} {j : ℕ} {ψ t : ℝ} (hs : ∀ x y, H x y → H y x)
    (hX : X ⊆ S) (hE : Even #X) (hc : #S ≤ #X + 1)
    (hb : 0.02 * (#S : ℝ) + (2 * ψ * #S + t) ≤ (#S - 1) / 10) (hj : 4 * (j : ℝ) + 41 ≤ #S)
    (hd : ∀ w ∈ S, (#{y ∈ S | H w y} : ℝ) ≤ 0.02 * #S)
    (hu : ∀ w ∈ S, (#{y ∈ S | w ≠ y ∧ {w, y} ∈ U} : ℝ) ≤ 2 * ψ * #S + t)
    (hT : ∀ T ∈ 𝓣, ∃ w Y, T = tT w Y) :
    ChOK (pms (iG H U) X) U 𝓣 (fun e => if e ⊆ S ∧ #e = 2 then 11 / (#S : ℝ) else 0) j := by
  have hc' : (#S : ℝ) ≤ #X + 1 := by exact_mod_cast hc
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have h40 : 40 ≤ #X := by
    have : (40 : ℝ) ≤ #X := by linarith
    exact_mod_cast this
  obtain ⟨h1, h2⟩ := hM V (iG H U) X (fun x y h => ⟨fun h' => h.1 (hs _ _ h'), by
    rw [pair_comm]; exact h.2⟩) hE h40 fun x hx => by
      have : #{y ∈ X | y ≠ x ∧ ¬ iG H U x y} ≤
          #{y ∈ S | H x y} + #{y ∈ S | x ≠ y ∧ {x, y} ∈ U} := by
        refine (card_le_card fun y hy => ?_).trans (card_union_le _ _)
        simp only [mem_filter, mem_union] at hy ⊢
        simp only [iG] at hy
        have := hX hy.1; have := hy.2.1.symm; tauto
      have : (#{y ∈ X | y ≠ x ∧ ¬ iG H U x y} : ℝ) ≤
          #{y ∈ S | H x y} + #{y ∈ S | x ≠ y ∧ {x, y} ∈ U} := by exact_mod_cast this
      have := hd x (hX hx); have := hu x (hX hx); linarith
  refine ⟨h1, fun M hM => ?_, fun M hM T hT' => ?_, fun J hJ => ?_⟩
  · rw [disjoint_left]; intro e he
    obtain ⟨x, y, -, g, rfl, -⟩ := pms_edge hM he
    exact g.2
  · obtain ⟨w, Y, rfl⟩ := hT T hT'
    refine card_le_one.2 fun e he e' he' => ?_
    rw [mem_inter] at he he'
    have hw := tT_mem he.2; have hw' := tT_mem he'.2
    exact ((mem_filter.1 hM).2.2 w (pms_sub hM he.1 hw)).unique ⟨he.1, hw⟩ ⟨he'.1, hw'⟩
  · rcases ({M ∈ pms (iG H U) X | J ⊆ M} : Finset _).eq_empty_or_nonempty with h0 | ⟨M, hM⟩
    · rw [h0]; simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (prod_nonneg fun b _ => by split_ifs <;> positivity) (by positivity)
    · obtain ⟨hM, hJM⟩ := mem_filter.1 hM
      have hJ' : (#J : ℝ) ≤ j := by exact_mod_cast hJ
      refine (h2 J ?_).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      · have : (4 * #J : ℝ) ≤ #X := by linarith
        exact_mod_cast this
      · rw [prod_congr rfl fun b hb => if_pos ⟨(pms_sub hM (hJM hb)).trans hX, by
          obtain ⟨x, y, n, -, rfl, -⟩ := pms_edge hM (hJM hb); exact card_pair n⟩, prod_const]
        have hx0 : (0 : ℝ) < #X := by linarith
        refine pow_le_pow_left₀ (by positivity) ?_ _
        rw [div_le_div_iff₀ hx0 (by linarith)]; linarith

/-- The used cross pairs are few. -/
lemma cross_used {U : Finset (Finset V)} {A B : Finset V} {Cr : Finset (V × V)} {c b : ℝ}
    (hCr : Cr ⊆ A ×ˢ B) (hd : Disjoint A B)
    (hu : ∀ w ∈ A, (#{y ∈ B | w ≠ y ∧ {w, y} ∈ U} : ℝ) ≤ b) (hb : b ≤ c / 2 * #B)
    (hc : c * #A * #B ≤ #Cr) : (#Cr : ℝ) ≤ 2 * #{p ∈ Cr | {p.1, p.2} ∉ U} := by
  have h1 : #{p ∈ Cr | {p.1, p.2} ∈ U} ≤ ∑ w ∈ A, #{y ∈ B | w ≠ y ∧ {w, y} ∈ U} := by
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun p => ⟨p.1, p.2⟩) (fun p hp => ?_) fun p _ p' _ h => ?_
    · obtain ⟨hp, hp'⟩ := mem_filter.1 hp
      have := mem_product.1 (hCr hp)
      exact mem_sigma.2 ⟨this.1, mem_filter.2 ⟨this.2,
        fun h : p.1 = p.2 => disjoint_left.1 hd this.1 (h ▸ this.2), hp'⟩⟩
    · simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Prod.ext h.1 h.2
  have h2 : (#{p ∈ Cr | {p.1, p.2} ∈ U} : ℝ) ≤ #A * (c / 2 * #B) := by
    calc _ ≤ ((∑ w ∈ A, #{y ∈ B | w ≠ y ∧ {w, y} ∈ U} : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ w ∈ A, c / 2 * #B := by push_cast; exact sum_le_sum fun w hw => (hu w hw).trans hb
      _ = _ := by simp
  have h3 : (#{p ∈ Cr | {p.1, p.2} ∈ U} + #{p ∈ Cr | {p.1, p.2} ∉ U} : ℝ) = #Cr := by
    exact_mod_cast card_filter_add_card_filter_not (s := Cr) fun p => ({p.1, p.2} : Finset V) ∈ U
  linarith

/-- The pair determines the ordered pair. -/
lemma cross_inj {A B : Finset V} (hd : Disjoint A B) {p p' : V × V} (hp : p ∈ A ×ˢ B)
    (hp' : p' ∈ A ×ˢ B) (h : ({p.1, p.2} : Finset V) = {p'.1, p'.2}) : p = p' := by
  rw [mem_product] at hp hp'
  have h1 : p.1 ∈ ({p'.1, p'.2} : Finset V) := h ▸ by simp
  have h2 : p.2 ∈ ({p'.1, p'.2} : Finset V) := h ▸ by simp
  simp only [mem_insert, mem_singleton] at h1 h2
  refine Prod.ext (h1.resolve_right fun e => ?_) (h2.resolve_left fun e => ?_)
  · exact disjoint_left.1 hd hp.1 (e ▸ hp'.2)
  · exact disjoint_left.1 hd hp'.1 (e ▸ hp.2)

/-- A cross step. -/
lemma chOK_cross {U : Finset (Finset V)} {A B : Finset V} {Cr : Finset (V × V)} {c b qc : ℝ}
    {𝓣 : Finset (Finset (Finset V))} {j : ℕ}
    (hCr : Cr ⊆ A ×ˢ B) (hd : Disjoint A B)
    (hu : ∀ w ∈ A, (#{y ∈ B | w ≠ y ∧ {w, y} ∈ U} : ℝ) ≤ b) (hb : b ≤ c / 2 * #B)
    (hc : c * #A * #B ≤ #Cr) (hq0 : 0 ≤ qc) (hq : 2 ≤ qc * #Cr) :
    ChOK ({p ∈ Cr | {p.1, p.2} ∉ U}.image fun p => ({{p.1, p.2}} : Finset (Finset V))) U 𝓣
      (fun _ => qc) j := by
  have h1 := cross_used hCr hd hu hb hc
  have hcard : #({p ∈ Cr | {p.1, p.2} ∉ U}.image fun p => ({{p.1, p.2}} : Finset (Finset V))) =
      #{p ∈ Cr | {p.1, p.2} ∉ U} := card_image_of_injOn fun p hp p' hp' h =>
    cross_inj hd (hCr (mem_filter.1 hp).1) (hCr (mem_filter.1 hp').1) (singleton_injective h)
  have h2 : 1 ≤ qc * #{p ∈ Cr | {p.1, p.2} ∉ U} := by
    have := mul_le_mul_of_nonneg_left h1 hq0; linarith
  refine ⟨?_, fun M hM => ?_, fun M hM T _ => ?_, fun J _ => ?_⟩
  · rw [← card_pos, hcard]
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0] at h2; norm_num at h2
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hM
    exact disjoint_singleton_left.2 (mem_filter.1 hp).2
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hM
    exact (card_le_card inter_subset_left).trans (by simp)
  · rw [prod_const, hcard]
    rcases J.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · simp [hcard]
    set F := ({M ∈ {p ∈ Cr | {p.1, p.2} ∉ U}.image fun p => ({{p.1, p.2}} : Finset (Finset V))
      | J ⊆ M} : Finset _) with hF
    have key : ∀ M ∈ F, M = {e} := fun M hM => by
      obtain ⟨hM, hJ⟩ := mem_filter.1 hM
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hM
      rw [mem_singleton.1 (hJ he)]
    rcases F.eq_empty_or_nonempty with h0 | ⟨M, hM⟩
    · rw [h0]; simp only [card_empty, Nat.cast_zero]; positivity
    · have hJ : J = {e} := by
        have := (mem_filter.1 hM).2
        rw [key M hM] at this
        exact this.antisymm (singleton_subset_iff.2 he)
      have : #F ≤ 1 := card_le_one.2 fun M hM M' hM' => (key M hM).trans (key M' hM').symm
      have : (#F : ℝ) ≤ 1 := by exact_mod_cast this
      rw [hJ, card_singleton, pow_one]; linarith

/-! ## The process

Step `3k` chooses the cross pair of the `k`-th vertex, steps `3k + 1`, `3k + 2` the matchings on
what is left of `S k true`, `S k false`. A state records the pairs chosen in every step. -/

/-- The hypotheses of step 8 after inserting a large `m`; the vertices of `I` are numbered. -/
structure IHyp (W : Finset V) (H : V → V → Prop) (S : ℕ → Bool → Finset V)
    (Cr : ℕ → Finset (V × V)) (n j : ℕ) (c₀ ψ t qc : ℝ) : Prop where
  symm : ∀ x y, H x y → H y x
  sub : ∀ k < n, ∀ s, S k s ⊆ W
  disj : ∀ k < n, Disjoint (S k true) (S k false)
  big : ∀ k < n, ∀ s, S k s = ∅ ∨
    (0.02 * (#(S k s) : ℝ) + (2 * ψ * #(S k s) + t) ≤ (#(S k s) - 1) / 10 ∧
      4 * (j : ℝ) + 41 ≤ #(S k s))
  hdeg : ∀ k < n, ∀ s, ∀ w ∈ W, (#{y ∈ S k s | H w y} : ℝ) ≤ 0.02 * #(S k s)
  par : ∀ k < n, (Even #(S k true) ∧ Even #(S k false)) ∨
    (Odd #(S k true) ∧ Odd #(S k false) ∧ Cr k ⊆ S k false ×ˢ S k true ∧
      (∀ p ∈ Cr k, ¬ H p.1 p.2) ∧ 2 ≤ qc * #(Cr k) ∧
      2 * ψ * #(S k true) + t ≤ c₀ / 2 * #(S k true) ∧
      c₀ * #(S k false) * #(S k true) ≤ #(Cr k))
  ψ0 : 0 ≤ ψ
  t0 : 0 ≤ t
  qc0 : 0 ≤ qc
  rate : ∀ b : Finset V, ∑ k ∈ range n, (qc + (if b ⊆ S k true ∧ #b = 2 then 11 / (#(S k true) : ℝ)
    else 0) + if b ⊆ S k false ∧ #b = 2 then 11 / (#(S k false) : ℝ) else 0) ≤ ψ

/-- The used pairs. -/
def iA (n : ℕ) (f : ℕ → Finset (Finset V)) : Finset (Finset V) := (range (3 * n)).biUnion f

/-- What the cross pair leaves of `A`. -/
def iX (A : Finset V) (C : Finset (Finset V)) : Finset V := {w ∈ A | ∀ e ∈ C, w ∉ e}

/-- Choices of a cross step. -/
def crossCh (S : ℕ → Bool → Finset V) (Cr : ℕ → Finset (V × V)) (U : Finset (Finset V)) (k : ℕ) :
    Finset (Finset (Finset V)) :=
  if Even #(S k true) then {∅} else
    {p ∈ Cr k | {p.1, p.2} ∉ U}.image fun p => ({{p.1, p.2}} : Finset (Finset V))

/-- Choices of a matching step. -/
def matchCh (H : V → V → Prop) (A : Finset V) (U C : Finset (Finset V)) :
    Finset (Finset (Finset V)) :=
  if Even #(iX A C) ∧ #A ≤ #(iX A C) + 1 ∧ A ≠ ∅ then pms (iG H U) (iX A C) else {∅}

/-- Choices of step `i`. -/
def iCh (H : V → V → Prop) (S : ℕ → Bool → Finset V) (Cr : ℕ → Finset (V × V)) (n i : ℕ)
    (f : ℕ → Finset (Finset V)) : Finset (Finset (Finset V)) :=
  if i % 3 = 0 then crossCh S Cr (iA n f) (i / 3) else
    matchCh H (S (i / 3) (decide (i % 3 = 1))) (iA n f) (f (3 * (i / 3)))

/-- The next states. -/
def iNx (H : V → V → Prop) (S : ℕ → Bool → Finset V) (Cr : ℕ → Finset (V × V)) (n i : ℕ)
    (f : ℕ → Finset (Finset V)) : Finset (ℕ → Finset (Finset V)) :=
  (iCh H S Cr n i f).image fun M => Function.update f i (f i ∪ M)

/-- The rates. -/
def iq (S : ℕ → Bool → Finset V) (qc : ℝ) (i : ℕ) (e : Finset V) : ℝ :=
  if i % 3 = 0 then qc else
    if e ⊆ S (i / 3) (decide (i % 3 = 1)) ∧ #e = 2 then
      11 / (#(S (i / 3) (decide (i % 3 = 1))) : ℝ) else 0

lemma iq_nonneg {S : ℕ → Bool → Finset V} {qc : ℝ} (h : 0 ≤ qc) (i : ℕ) (e : Finset V) :
    0 ≤ iq S qc i e := by
  unfold iq; split_ifs <;> positivity

lemma sum_three (g : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (3 * n), g i = ∑ k ∈ range n, (g (3 * k) + g (3 * k + 1) + g (3 * k + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih, show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, sum_range_succ,
      sum_range_succ, sum_range_succ]; ring

lemma idx0 (k : ℕ) : 3 * k % 3 = 0 ∧ 3 * k / 3 = k := by omega
lemma idx1 (k : ℕ) : (3 * k + 1) % 3 = 1 ∧ (3 * k + 1) / 3 = k := by omega
lemma idx2 (k : ℕ) : (3 * k + 2) % 3 = 2 ∧ (3 * k + 2) / 3 = k := by omega

lemma iq_sum {W : Finset V} {H : V → V → Prop} {S : ℕ → Bool → Finset V}
    {Cr : ℕ → Finset (V × V)} {n j : ℕ} {c₀ ψ t qc : ℝ} (h : IHyp W H S Cr n j c₀ ψ t qc)
    (b : Finset V) : ∑ i ∈ range (3 * n), iq S qc i b ≤ ψ := by
  rw [sum_three]
  refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) (h.rate b)
  simp [iq, idx0, idx1, idx2]

lemma iA_update {n i : ℕ} (hi : i < 3 * n) (f : ℕ → Finset (Finset V)) (M : Finset (Finset V)) :
    iA n (Function.update f i (f i ∪ M)) = iA n f ∪ M := by
  ext e
  simp only [iA, mem_biUnion, mem_union, mem_range]
  constructor
  · rintro ⟨k, hk, he⟩
    by_cases h : k = i
    · subst h; rw [Function.update_self, mem_union] at he
      exact he.imp (fun he => ⟨k, hk, he⟩) id
    · rw [Function.update_of_ne h] at he; exact Or.inl ⟨k, hk, he⟩
  · rintro (⟨k, hk, he⟩ | he)
    · refine ⟨k, hk, ?_⟩
      by_cases h : k = i
      · subst h; rw [Function.update_self]; exact mem_union_left _ he
      · rwa [Function.update_of_ne h]
    · exact ⟨i, hi, by rw [Function.update_self]; exact mem_union_right _ he⟩

/-- Every step satisfies the conditions, if the state is sparse. -/
lemma iCh_ok (hM : MatchStmt) {W : Finset V} {H : V → V → Prop} {S : ℕ → Bool → Finset V}
    {Cr : ℕ → Finset (V × V)} {n j : ℕ} {c₀ ψ t qc : ℝ} (h : IHyp W H S Cr n j c₀ ψ t qc)
    {𝓣 : Finset (Finset (Finset V))} (hT : ∀ T ∈ 𝓣, ∃ w Y, T = tT w Y)
    (hT' : ∀ w ∈ W, ∀ k < n, ∀ s, tT w (S k s) ∈ 𝓣) {i : ℕ} (hi : i < 3 * n)
    {f : ℕ → Finset (Finset V)} (hf : ∀ T ∈ 𝓣, (#(iA n f ∩ T) : ℝ) < 2 * ψ * #T + t) :
    ChOK (iCh H S Cr n i f) (iA n f) 𝓣 (iq S qc i) j := by
  have hk : i / 3 < n := by omega
  have hu : ∀ w ∈ W, ∀ s, (#{y ∈ S (i / 3) s | w ≠ y ∧ {w, y} ∈ iA n f} : ℝ) ≤
      2 * ψ * #(S (i / 3) s) + t := fun w hw s => by
    have h1 := hf _ (hT' w hw _ hk s)
    rw [tT_inter] at h1
    have h2 : (#(tT w (S (i / 3) s)) : ℝ) ≤ #(S (i / 3) s) := by exact_mod_cast tT_card_le _ _
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two h.ψ0)
    linarith
  have hq := iq_nonneg (S := S) h.qc0 i
  by_cases h0 : i % 3 = 0
  · have e : iq S qc i = fun _ => qc := by funext e; simp [iq, h0]
    rw [iCh, if_pos h0, crossCh]
    split_ifs with hE
    · exact chOK_triv _ _ _ _ hq
    · rw [e]
      rcases h.par _ hk with a | ⟨-, -, a, -, b, c, d⟩
      · exact absurd a.1 hE
      · exact chOK_cross a (h.disj _ hk).symm (fun w hw => hu w (h.sub _ hk _ hw) true) c d h.qc0 b
  · rw [iCh, if_neg h0, matchCh]
    split_ifs with hE
    · have e : iq S qc i = fun e => if e ⊆ S (i / 3) (decide (i % 3 = 1)) ∧ #e = 2 then
        11 / (#(S (i / 3) (decide (i % 3 = 1))) : ℝ) else 0 := by funext e; simp [iq, h0]
      rw [e]
      obtain ⟨a, b⟩ := (h.big _ hk _).resolve_left hE.2.2
      exact chOK_match hM h.symm (filter_subset _ _) hE.1 hE.2.1 a b
        (fun w hw => h.hdeg _ hk _ w (h.sub _ hk _ hw))
        (fun w hw => hu w (h.sub _ hk _ hw) _) hT
    · exact chOK_triv _ _ _ _ hq

/-- `ChOK` gives the conditions of `SpreadRunStmt`. -/
lemma iNx_ok {H : V → V → Prop} {S : ℕ → Bool → Finset V}
    {Cr : ℕ → Finset (V × V)} {n j : ℕ} {𝓣 : Finset (Finset (Finset V))} {q : Finset V → ℝ}
    {i : ℕ} (hi : i < 3 * n) {f : ℕ → Finset (Finset V)}
    (h : ChOK (iCh H S Cr n i f) (iA n f) 𝓣 q j) :
    (iNx H S Cr n i f).Nonempty ∧
      (∀ s' ∈ iNx H S Cr n i f, iA n f ⊆ iA n s' ∧ ∀ T ∈ 𝓣, #((iA n s' \ iA n f) ∩ T) ≤ 1) ∧
      ∀ J : Finset (Finset V), #J ≤ j →
        (#{s' ∈ iNx H S Cr n i f | J ⊆ iA n s' \ iA n f} : ℝ) ≤
          (∏ b ∈ J, q b) * #(iNx H S Cr n i f) := by
  have hd : ∀ M ∈ iCh H S Cr n i f,
      iA n (Function.update f i (f i ∪ M)) \ iA n f = M := fun M hM => by
    rw [iA_update hi, union_sdiff_left, sdiff_eq_self_of_disjoint (h.disj M hM)]
  refine ⟨h.ne.image _, fun s' hs' => ?_, fun J hJ => ?_⟩
  · obtain ⟨M, hM, rfl⟩ := mem_image.1 hs'
    refine ⟨by rw [iA_update hi]; exact subset_union_left, fun T hT => ?_⟩
    rw [hd M hM]; exact h.one M hM T hT
  · have h1 : #(iNx H S Cr n i f) = #(iCh H S Cr n i f) :=
      card_image_of_injOn fun M hM M' hM' e => by
        rw [← hd M hM, ← hd M' hM']; exact congrArg (fun g => iA n g \ iA n f) e
    rw [h1]
    refine le_trans ?_ (h.pr J hJ)
    have : #{s' ∈ iNx H S Cr n i f | J ⊆ iA n s' \ iA n f} ≤
        #{M ∈ iCh H S Cr n i f | J ⊆ M} := by
      refine (card_le_card fun s' hs' => ?_).trans
        (card_image_le (f := fun M => Function.update f i (f i ∪ M)))
      obtain ⟨a, b⟩ := mem_filter.1 hs'
      obtain ⟨M, hM, rfl⟩ := mem_image.1 a
      rw [hd M hM] at b
      exact mem_image.2 ⟨M, mem_filter.2 ⟨hM, b⟩, rfl⟩
    exact_mod_cast this

/-- `SpreadRunStmt` for any decidable equality. -/
lemma spread_dec (hP : SpreadRunStmt) {S E : Type} [i1 : DecidableEq E] (N : ℕ)
    (next : ℕ → S → Finset S) (A : S → Finset E) (q : ℕ → E → ℝ)
    (ψ t : ℝ) (𝓨 𝓙 : Finset (Finset E)) (j : ℕ) (s₀ : S)
    (h1 : ∀ i b, 0 ≤ q i b) (h2 : ∀ b, ∑ i ∈ range N, q i b ≤ ψ) (h3 : A s₀ = ∅) (h4 : 1 ≤ j)
    (h5 : ∀ J ∈ 𝓙, #J = j) (h6 : 0 ≤ t)
    (h7 : (#𝓙 : ℝ) * ψ ^ j + #𝓨 * Real.exp (-t / 2) < 1)
    (h8 : ∀ i < N, ∀ s, (∀ T ∈ 𝓨, (#(A s ∩ T) : ℝ) < 2 * ψ * #T + t) → (next i s).Nonempty ∧
      (∀ s' ∈ next i s, A s ⊆ A s' ∧ ∀ T ∈ 𝓨, #((A s' \ A s) ∩ T) ≤ 1) ∧
      ∀ J : Finset E, #J ≤ j →
        (#{s' ∈ next i s | J ⊆ A s' \ A s} : ℝ) ≤ (∏ b ∈ J, q i b) * #(next i s)) :
    ∃ σ : ℕ → S, σ 0 = s₀ ∧ (∀ i < N, σ (i + 1) ∈ next i (σ i)) ∧
      (∀ i ≤ N, ∀ T ∈ 𝓨, (#(A (σ i) ∩ T) : ℝ) < 2 * ψ * #T + t) ∧ ∀ J ∈ 𝓙, ¬ J ⊆ A (σ N) := by
  obtain rfl : i1 = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact hP S E N next A q ψ t 𝓨 𝓙 j s₀ h1 h2 h3 h4 h5 h6 h7 h8

/-- The state after `i` steps with choices `M`. -/
def iSt (M : ℕ → Finset (Finset V)) (i k : ℕ) : Finset (Finset V) := if k < i then M k else ∅

/-- A run is given by its choices. -/
lemma run_form {H : V → V → Prop} {S : ℕ → Bool → Finset V} {Cr : ℕ → Finset (V × V)} {n N : ℕ}
    {σ : ℕ → ℕ → Finset (Finset V)} (h0 : σ 0 = fun _ => ∅)
    (h : ∀ i < N, σ (i + 1) ∈ iNx H S Cr n i (σ i)) :
    ∃ M : ℕ → Finset (Finset V), (∀ i < N, M i ∈ iCh H S Cr n i (iSt M i)) ∧ σ N = iSt M N := by
  have : ∀ i, ∃ M, i < N → M ∈ iCh H S Cr n i (σ i) ∧
      σ (i + 1) = Function.update (σ i) i (σ i i ∪ M) := fun i => by
    by_cases hi : i < N
    · obtain ⟨M, hM, e⟩ := mem_image.1 (h i hi); exact ⟨M, fun _ => ⟨hM, e.symm⟩⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose M hM using this
  have key : ∀ i ≤ N, σ i = iSt M i := by
    intro i
    induction i with
    | zero => intro _; rw [h0]; funext k; simp [iSt]
    | succ i ih =>
      intro hi
      rw [(hM i hi).2, ih (by omega)]
      funext k
      by_cases hk : k = i
      · subst hk; simp [iSt]
      · rw [Function.update_of_ne hk]; simp only [iSt]
        by_cases h' : k < i
        · rw [if_pos h', if_pos (by omega)]
        · rw [if_neg h', if_neg (by omega)]
  exact ⟨M, fun i hi => key i hi.le ▸ (hM i hi).1, key N le_rfl⟩

lemma iA_iSt (M : ℕ → Finset (Finset V)) (n : ℕ) :
    iA n (iSt M (3 * n)) = (range (3 * n)).biUnion M :=
  biUnion_congr rfl fun k hk => if_pos (mem_range.1 hk)

/-- The run. -/
lemma inside_run (hP : SpreadRunStmt) (hM : MatchStmt) {W : Finset V} {H : V → V → Prop}
    {S : ℕ → Bool → Finset V} {Cr : ℕ → Finset (V × V)} {n j : ℕ} {c₀ ψ t qc : ℝ}
    (h : IHyp W H S Cr n j c₀ ψ t qc) {𝓣 𝓙 : Finset (Finset (Finset V))}
    (hT : ∀ T ∈ 𝓣, ∃ w Y, T = tT w Y) (hT' : ∀ w ∈ W, ∀ k < n, ∀ s, tT w (S k s) ∈ 𝓣)
    (hj : 1 ≤ j) (hJ : ∀ J ∈ 𝓙, #J = j)
    (hs : (#𝓙 : ℝ) * ψ ^ j + #𝓣 * Real.exp (-t / 2) < 1) :
    ∃ M : ℕ → Finset (Finset V), (∀ i < 3 * n, M i ∈ iCh H S Cr n i (iSt M i)) ∧
      (∀ T ∈ 𝓣, (#((range (3 * n)).biUnion M ∩ T) : ℝ) < 2 * ψ * #T + t) ∧
      ∀ J ∈ 𝓙, ¬ J ⊆ (range (3 * n)).biUnion M := by
  obtain ⟨σ, h0, h1, h2, h3⟩ := spread_dec hP (3 * n) (iNx H S Cr n) (iA n) (iq S qc) ψ t 𝓣 𝓙 j
    (fun _ => ∅) (iq_nonneg h.qc0) (iq_sum h) (by ext; simp [iA]) hj hJ h.t0 hs
    fun i hi f hf => iNx_ok hi (iCh_ok hM h hT hT' hi hf)
  obtain ⟨M, hM, e⟩ := run_form h0 h1
  have h2 := h2 _ le_rfl
  rw [e, iA_iSt] at h2 h3
  exact ⟨M, hM, h2, h3⟩

/-! ## Reading off the pairs -/

lemma iCh_disj {H : V → V → Prop} {S : ℕ → Bool → Finset V} {Cr : ℕ → Finset (V × V)} {n i : ℕ}
    {f : ℕ → Finset (Finset V)} {M : Finset (Finset V)} (h : M ∈ iCh H S Cr n i f) :
    Disjoint M (iA n f) := by
  unfold iCh crossCh matchCh at h
  split_ifs at h
  · rw [mem_singleton.1 h]; exact disjoint_empty_left _
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
    exact disjoint_singleton_left.2 (mem_filter.1 hp).2
  · rw [disjoint_left]; intro e he
    obtain ⟨x, y, -, g, rfl, -⟩ := pms_edge h he
    exact g.2
  · rw [mem_singleton.1 h]; exact disjoint_empty_left _

lemma run_disj {H : V → V → Prop} {S : ℕ → Bool → Finset V} {Cr : ℕ → Finset (V × V)} {n : ℕ}
    {M : ℕ → Finset (Finset V)} (h : ∀ i < 3 * n, M i ∈ iCh H S Cr n i (iSt M i)) {i i' : ℕ}
    (hi : i < 3 * n) (hi' : i' < 3 * n) (hn : i ≠ i') : Disjoint (M i) (M i') := by
  wlog hl : i < i' generalizing i i'
  · exact (this hi' hi hn.symm (by omega)).symm
  · refine ((iCh_disj (h i' hi')).mono_right fun e he => ?_).symm
    exact mem_biUnion.2 ⟨i, mem_range.2 hi, by rwa [iSt, if_pos hl]⟩

/-- The pairs chosen for the `k`-th vertex. -/
def iN (M : ℕ → Finset (Finset V)) (k : ℕ) : Finset (Finset V) :=
  M (3 * k) ∪ M (3 * k + 1) ∪ M (3 * k + 2)

/-- The step of the matching on `S k s`. -/
def mi (k : ℕ) (s : Bool) : ℕ := if s then 3 * k + 1 else 3 * k + 2

lemma mem_iN {M : ℕ → Finset (Finset V)} {k : ℕ} {e : Finset V} :
    e ∈ iN M k ↔ e ∈ M (3 * k) ∨ ∃ s, e ∈ M (mi k s) := by
  simp [iN, mi, or_assoc, or_comm]

lemma iN_exists {M : ℕ → Finset (Finset V)} {k : ℕ} {e : Finset V} (h : e ∈ iN M k) :
    ∃ r < 3, e ∈ M (3 * k + r) := by
  simp only [iN, mem_union] at h
  rcases h with (h | h) | h
  exacts [⟨0, by omega, h⟩, ⟨1, by omega, h⟩, ⟨2, by omega, h⟩]

lemma iN_disj {H : V → V → Prop} {S : ℕ → Bool → Finset V} {Cr : ℕ → Finset (V × V)} {n : ℕ}
    {M : ℕ → Finset (Finset V)} (h : ∀ i < 3 * n, M i ∈ iCh H S Cr n i (iSt M i)) {k k' : ℕ}
    (hk : k < n) (hk' : k' < n) (hn : k ≠ k') : Disjoint (iN M k) (iN M k') := by
  rw [disjoint_left]; intro e he he'
  obtain ⟨r, hr, he⟩ := iN_exists he
  obtain ⟨r', hr', he'⟩ := iN_exists he'
  exact disjoint_left.1 (run_disj h (by omega) (by omega) (by omega)) he he'

lemma mem_all {M : ℕ → Finset (Finset V)} {n : ℕ} {e : Finset V} :
    e ∈ (range (3 * n)).biUnion M ↔ ∃ k < n, e ∈ iN M k := by
  simp only [mem_biUnion, mem_range]
  constructor
  · rintro ⟨i, hi, he⟩
    refine ⟨i / 3, by omega, ?_⟩
    have : i = 3 * (i / 3) ∨ i = 3 * (i / 3) + 1 ∨ i = 3 * (i / 3) + 2 := by omega
    simp only [iN, mem_union]
    rcases this with a | a | a <;> rw [a] at he
    exacts [Or.inl (Or.inl he), Or.inl (Or.inr he), Or.inr he]
  · rintro ⟨k, hk, he⟩
    obtain ⟨r, hr, he⟩ := iN_exists he
    exact ⟨_, by omega, he⟩

section
variable {W : Finset V} {H : V → V → Prop} {S : ℕ → Bool → Finset V}
  {Cr : ℕ → Finset (V × V)} {n j : ℕ} {c₀ ψ t qc : ℝ} (h : IHyp W H S Cr n j c₀ ψ t qc)
  {M : ℕ → Finset (Finset V)} (hM : ∀ i < 3 * n, M i ∈ iCh H S Cr n i (iSt M i))
include h hM

lemma cross_form {k : ℕ} (hk : k < n) :
    ((∀ s, Even #(S k s)) ∧ M (3 * k) = ∅) ∨ ((∀ s, Odd #(S k s)) ∧ ∃ p ∈ Cr k,
      M (3 * k) = {{p.1, p.2}} ∧ p.1 ∈ S k false ∧ p.2 ∈ S k true ∧ ¬ H p.1 p.2) := by
  have h1 := hM (3 * k) (by omega)
  rw [iCh, if_pos (idx0 k).1, (idx0 k).2, crossCh] at h1
  rcases h.par k hk with ⟨a, b⟩ | ⟨a, b, c, d, -⟩
  · rw [if_pos a, mem_singleton] at h1
    exact Or.inl ⟨fun s => by cases s <;> assumption, h1⟩
  · rw [if_neg (Nat.not_even_iff_odd.2 a)] at h1
    obtain ⟨p, hp, e⟩ := mem_image.1 h1
    have hp := (mem_filter.1 hp).1
    have := mem_product.1 (c hp)
    exact Or.inr ⟨fun s => by cases s <;> assumption, p, hp, e.symm, this.1, this.2, d p hp⟩

lemma iX_card {k : ℕ} (hk : k < n) (s : Bool) :
    Even #(iX (S k s) (M (3 * k))) ∧ #(S k s) ≤ #(iX (S k s) (M (3 * k))) + 1 := by
  rcases cross_form h hM hk with ⟨a, b⟩ | ⟨a, p, -, e, h1, h2, -⟩
  · have : iX (S k s) (M (3 * k)) = S k s := by rw [b]; simp [iX]
    rw [this]; exact ⟨a s, by omega⟩
  · obtain ⟨w, hw, e'⟩ : ∃ w ∈ S k s, iX (S k s) (M (3 * k)) = (S k s).erase w := by
      have hd := disjoint_left.1 (h.disj k hk)
      cases s
      · refine ⟨p.1, h1, ?_⟩
        ext x; simp only [iX, e, mem_filter, mem_singleton, forall_eq, mem_insert, mem_erase]
        constructor
        · rintro ⟨a, b⟩; exact ⟨fun h => b (Or.inl h), a⟩
        · rintro ⟨a, b⟩; exact ⟨b, fun h => h.elim a fun h => hd h2 (h ▸ b)⟩
      · refine ⟨p.2, h2, ?_⟩
        ext x; simp only [iX, e, mem_filter, mem_singleton, forall_eq, mem_insert, mem_erase]
        constructor
        · rintro ⟨a, b⟩; exact ⟨fun h => b (Or.inr h), a⟩
        · rintro ⟨a, b⟩; exact ⟨b, fun h => h.elim (fun h => hd b (h ▸ h1)) a⟩
    have h3 := card_erase_of_mem hw
    have h4 := card_pos.2 ⟨w, hw⟩
    rw [e', h3]
    exact ⟨Nat.Odd.sub_odd (a s) odd_one, by omega⟩

lemma match_form {k : ℕ} (hk : k < n) (s : Bool) :
    (S k s = ∅ ∧ M (mi k s) = ∅) ∨
      ∃ U, M (mi k s) ∈ pms (iG H U) (iX (S k s) (M (3 * k))) := by
  have hi : mi k s < 3 * n := by unfold mi; split_ifs <;> omega
  have h1 := hM _ hi
  have e1 : mi k s % 3 ≠ 0 := by unfold mi; split_ifs <;> omega
  have e2 : mi k s / 3 = k := by unfold mi; split_ifs <;> omega
  have e3 : decide (mi k s % 3 = 1) = s := by cases s <;> simp [mi, idx1, idx2]
  have e4 : iSt M (mi k s) (3 * k) = M (3 * k) :=
    if_pos (by unfold mi; split_ifs <;> omega)
  rw [iCh, if_neg e1, e2, e3, e4, matchCh] at h1
  by_cases h0 : S k s = ∅
  · rw [if_neg (fun h => h.2.2 h0), mem_singleton] at h1; exact Or.inl ⟨h0, h1⟩
  · obtain ⟨a, b⟩ := iX_card h hM hk s
    rw [if_pos ⟨a, b, h0⟩] at h1; exact Or.inr ⟨_, h1⟩

lemma match_edge {k : ℕ} (hk : k < n) {s : Bool} {e : Finset V} (he : e ∈ M (mi k s)) :
    ∃ x y, x ≠ y ∧ ¬ H x y ∧ e = {x, y} ∧ x ∈ iX (S k s) (M (3 * k)) ∧
      y ∈ iX (S k s) (M (3 * k)) := by
  rcases match_form h hM hk s with ⟨-, a⟩ | ⟨U, a⟩
  · rw [a] at he; simp at he
  · obtain ⟨x, y, n, g, e, hx, hy⟩ := pms_edge a he
    exact ⟨x, y, n, g.1, e, hx, hy⟩

lemma match_sub {k : ℕ} (hk : k < n) {s : Bool} {e : Finset V} (he : e ∈ M (mi k s)) :
    e ⊆ iX (S k s) (M (3 * k)) := by
  obtain ⟨x, y, -, -, rfl, hx, hy⟩ := match_edge h hM hk he
  intro z hz; simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

lemma iN_form {k : ℕ} (hk : k < n) {e : Finset V} (he : e ∈ iN M k) :
    ∃ w w', w ≠ w' ∧ e = {w, w'} ∧ ¬ H w w' ∧
      ((∃ s, w ∈ S k s ∧ w' ∈ S k s) ∨ (w, w') ∈ Cr k) := by
  rcases mem_iN.1 he with he | ⟨s, he⟩
  · rcases cross_form h hM hk with ⟨-, b⟩ | ⟨-, p, hp, e', h1, h2, h3⟩
    · rw [b] at he; simp at he
    · rw [e', mem_singleton] at he
      exact ⟨p.1, p.2, fun h' => disjoint_left.1 (h.disj k hk) h2 (h' ▸ h1), he, h3, Or.inr hp⟩
  · obtain ⟨x, y, a, b, c, hx, hy⟩ := match_edge h hM hk he
    exact ⟨x, y, a, c, b, Or.inl ⟨s, (mem_filter.1 hx).1, (mem_filter.1 hy).1⟩⟩

lemma iN_uniq {k : ℕ} (hk : k < n) {s : Bool} {w : V} (hw : w ∈ S k s) :
    ∃! e, e ∈ iN M k ∧ w ∈ e := by
  have h1 : ∀ s' e, e ∈ M (mi k s') → w ∈ e → s' = s := fun s' e he hwe => by
    have h2 := (mem_filter.1 (match_sub h hM hk he hwe)).1
    have hd := disjoint_left.1 (h.disj k hk)
    cases s <;> cases s' <;> first | rfl | exact (hd hw h2).elim | exact (hd h2 hw).elim
  by_cases hc : ∃ e ∈ M (3 * k), w ∈ e
  · obtain ⟨e, he, hwe⟩ := hc
    refine ⟨e, ⟨mem_iN.2 (Or.inl he), hwe⟩, fun e' ⟨he', hwe'⟩ => ?_⟩
    rcases mem_iN.1 he' with he' | ⟨s', he'⟩
    · rcases cross_form h hM hk with ⟨-, b⟩ | ⟨-, p, -, b, -⟩
      · rw [b] at he; simp at he
      · rw [b, mem_singleton] at he he'; rw [he, he']
    · exact ((mem_filter.1 (match_sub h hM hk he' hwe')).2 e he hwe).elim
  · push Not at hc
    rcases match_form h hM hk s with ⟨a, -⟩ | ⟨U, a⟩
    · rw [a] at hw; simp at hw
    · obtain ⟨e, ⟨he, hwe⟩, hu⟩ := (mem_filter.1 a).2.2 w (mem_filter.2 ⟨hw, hc⟩)
      refine ⟨e, ⟨mem_iN.2 (Or.inr ⟨s, he⟩), hwe⟩, fun e' ⟨he', hwe'⟩ => ?_⟩
      rcases mem_iN.1 he' with he' | ⟨s', he'⟩
      · exact (hc e' he' hwe').elim
      · obtain rfl := h1 s' e' he' hwe'; exact hu e' ⟨he', hwe'⟩

end

/-! ## Averaging for (H2) -/

/-- Some `k₀`-subset has at least the average. -/
lemma avg_sub (f : V → ℝ) (c : ℝ) (k₀ : ℕ) (hk : 1 ≤ k₀) (X : Finset V) (hX : k₀ ≤ #X)
    (h : c * #X < ∑ x ∈ X, f x) : ∃ X₀ ⊆ X, #X₀ = k₀ ∧ c * k₀ < ∑ x ∈ X₀, f x := by
  induction X using Finset.strongInduction with
  | H X ih =>
    by_cases hc : ∃ x ∈ X, f x ≤ c
    · obtain ⟨x, hx, hfx⟩ := hc
      rcases hX.eq_or_lt with e | hl
      · exact ⟨X, Subset.rfl, e.symm, by rw [e]; exact h⟩
      · have h1 := card_erase_add_one hx
        have h2 : (#(X.erase x) : ℝ) + 1 = #X := by exact_mod_cast h1
        have h3 := add_sum_erase X f hx
        obtain ⟨X₀, a, b, d⟩ := ih _ (erase_ssubset hx) (by omega) (by
          rw [← h2] at h; linarith)
        exact ⟨X₀, a.trans (erase_subset _ _), b, d⟩
    · push Not at hc
      obtain ⟨X₀, a, b⟩ := exists_subset_card_eq hX
      refine ⟨X₀, a, b, ?_⟩
      calc c * k₀ = ∑ _x ∈ X₀, c := by rw [sum_const, b, nsmul_eq_mul, mul_comm]
        _ < _ := sum_lt_sum_of_nonempty (card_pos.1 (by omega)) fun x hx => hc x (a hx)

lemma pairs_sum (r : V → V → Prop) (X Z : Finset V) :
    (#{p ∈ X ×ˢ Z | r p.1 p.2} : ℝ) = ∑ x ∈ X, (#{z ∈ Z | r x z} : ℝ) ∧
    (#{p ∈ X ×ˢ Z | r p.1 p.2} : ℝ) = ∑ z ∈ Z, (#{x ∈ X | r x z} : ℝ) := by
  constructor
  · simp only [card_filter]; push_cast; rw [sum_product]
  · simp only [card_filter]; push_cast; rw [sum_product_right]

lemma avg_pairs (r : V → V → Prop) (c : ℝ) (k₀ : ℕ) (hk : 1 ≤ k₀) (X Z : Finset V)
    (hX : k₀ ≤ #X) (hZ : k₀ ≤ #Z) (h : c * #X * #Z < #{p ∈ X ×ˢ Z | r p.1 p.2}) :
    ∃ X₀ ⊆ X, ∃ Z₀ ⊆ Z, #X₀ = k₀ ∧ #Z₀ = k₀ ∧ c * k₀ ^ 2 < #{p ∈ X₀ ×ˢ Z₀ | r p.1 p.2} := by
  rw [(pairs_sum r X Z).1] at h
  obtain ⟨X₀, a, b, d⟩ := avg_sub _ (c * #Z) k₀ hk X hX (by linarith)
  rw [← (pairs_sum r X₀ Z).1, (pairs_sum r X₀ Z).2] at d
  obtain ⟨Z₀, a', b', d'⟩ := avg_sub _ (c * k₀) k₀ hk Z hZ (by linarith)
  rw [← (pairs_sum r X₀ Z₀).2] at d'
  exact ⟨X₀, a, Z₀, a', b, b', by linarith⟩

/-- The 2-sets with one element in `X` and one in `Z`. -/
def twos (X Z : Finset V) : Finset (Finset V) := (X ×ˢ Z).image fun p => {p.1, p.2}

/-- All `j`-sets of pairs between two `k₀`-subsets of `W`. -/
def iJ (W : Finset V) (k₀ j : ℕ) : Finset (Finset (Finset V)) :=
  (W.powersetCard k₀ ×ˢ W.powersetCard k₀).biUnion fun P => (twos P.1 P.2).powersetCard j

lemma iJ_card {W : Finset V} {m : ℕ} (hW : #W ≤ m) (k₀ j : ℕ) :
    (#(iJ W k₀ j) : ℝ) ≤ (m : ℝ) ^ (2 * k₀) * 2 ^ (k₀ ^ 2) := by
  have h1 : #(W.powersetCard k₀) ≤ m ^ k₀ := by
    rw [card_powersetCard]; exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hW _)
  have : #(iJ W k₀ j) ≤ m ^ (2 * k₀) * 2 ^ (k₀ ^ 2) := by
    refine (card_biUnion_le_card_mul _ _ (2 ^ (k₀ ^ 2)) fun P hP => ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · obtain ⟨a, b⟩ := mem_product.1 hP
      rw [card_powersetCard]
      refine (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
      refine card_image_le.trans ?_
      rw [card_product, (mem_powersetCard.1 a).2, (mem_powersetCard.1 b).2, sq]
    · rw [card_product, two_mul, pow_add]; exact Nat.mul_le_mul h1 h1
  exact_mod_cast this

/-- If (H2) fails for the used pairs, a member of `iJ` is used completely. -/
lemma h2_of_iJ {W : Finset V} {U : Finset (Finset V)} {k₀ j : ℕ} {z : ℝ} (hk : 1 ≤ k₀)
    (hj : (j : ℝ) < z * k₀ ^ 2 / 2 + 1) (hJ : ∀ J ∈ iJ W k₀ j, ¬ J ⊆ U) {X Z : Finset V}
    (hX : X ⊆ W) (hZ : Z ⊆ W) (h1 : k₀ ≤ #X) (h2 : k₀ ≤ #Z) :
    (#{p ∈ X ×ˢ Z | p.1 ≠ p.2 ∧ {p.1, p.2} ∈ U} : ℝ) ≤ z * #X * #Z := by
  by_contra hc
  obtain ⟨X₀, a, Z₀, b, a', b', h3⟩ :=
    avg_pairs (fun x y => x ≠ y ∧ {x, y} ∈ U) z k₀ hk X Z h1 h2
      (by convert not_le.1 hc)
  set P := {p ∈ X₀ ×ˢ Z₀ | p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset V) ∈ U} with hP
  have h3 : z * k₀ ^ 2 < #P := by convert h3
  have h4 : #P ≤ 2 * #(P.image fun p => ({p.1, p.2} : Finset V)) := by
    refine card_le_mul_card_image _ _ fun e he => ?_
    obtain ⟨q, -, rfl⟩ := mem_image.1 he
    refine (card_le_card fun p hp => ?_).trans (card_le_two (a := q) (b := (q.2, q.1)))
    obtain ⟨hp, e⟩ := mem_filter.1 hp
    have hn := (mem_filter.1 hp).2.1
    have h1 : p.1 ∈ ({q.1, q.2} : Finset V) := e ▸ by simp
    have h2 : p.2 ∈ ({q.1, q.2} : Finset V) := e ▸ by simp
    simp only [mem_insert, mem_singleton, Prod.ext_iff] at h1 h2 ⊢
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hn
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hn
  have h4 : (#P : ℝ) ≤ 2 * #(P.image fun p => ({p.1, p.2} : Finset V)) := by exact_mod_cast h4
  have h5 : j ≤ #(P.image fun p => ({p.1, p.2} : Finset V)) := by
    have : (j : ℝ) < #(P.image fun p => ({p.1, p.2} : Finset V)) + 1 := by linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  obtain ⟨J, hJP, hJc⟩ := exists_subset_card_eq h5
  refine hJ J (mem_biUnion.2 ⟨(X₀, Z₀), mem_product.2 ⟨mem_powersetCard.2 ⟨a.trans hX, a'⟩,
    mem_powersetCard.2 ⟨b.trans hZ, b'⟩⟩, mem_powersetCard.2
    ⟨hJP.trans (image_subset_image (filter_subset _ _)), hJc⟩⟩) fun e he => ?_
  obtain ⟨p, hp, rfl⟩ := mem_image.1 (hJP he)
  exact (mem_filter.1 hp).2.2

/-! ## Assembly -/

/-- A numbering of `I`. -/
lemma enum_I {I : Finset V} (hI : I.Nonempty) : ∃ (vt : ℕ → V) (idx : V → ℕ),
    (∀ k < #I, vt k ∈ I ∧ idx (vt k) = k) ∧ ∀ v ∈ I, idx v < #I ∧ vt (idx v) = v := by
  obtain ⟨v₀, -⟩ := hI
  refine ⟨fun k => if h : k < #I then I.equivFin.symm ⟨k, h⟩ else v₀,
    fun v => if h : v ∈ I then I.equivFin ⟨v, h⟩ else 0, fun k hk => ?_, fun v hv => ?_⟩
  · simp [hk]
  · simp [hv]

lemma enum_sum {I : Finset V} {vt : ℕ → V} {idx : V → ℕ}
    (h1 : ∀ k < #I, vt k ∈ I ∧ idx (vt k) = k) (h2 : ∀ v ∈ I, idx v < #I ∧ vt (idx v) = v)
    (g : V → ℝ) : ∑ k ∈ range #I, g (vt k) = ∑ v ∈ I, g v :=
  sum_nbij' vt idx (fun k hk => (h1 k (mem_range.1 hk)).1) (fun v hv => mem_range.2 (h2 v hv).1)
    (fun k hk => (h1 k (mem_range.1 hk)).2) (fun v hv => (h2 v hv).2) fun _ _ => rfl

/-- The sum of the rates over all steps. -/
lemma rate_le {W I : Finset V} {S : V → Bool → Finset V} {b : Finset V} {qc p : ℝ}
    (hS : ∀ v ∈ I, ∀ s, S v s ⊆ W) (hp : 0 ≤ p)
    (h : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ∑ v ∈ I, ∑ s : Bool,
      (if w ∈ S v s ∧ w' ∈ S v s then 1 / (#(S v s) : ℝ) else 0) ≤ p) :
    ∑ v ∈ I, (qc + (if b ⊆ S v true ∧ #b = 2 then 11 / (#(S v true) : ℝ)
      else 0) + if b ⊆ S v false ∧ #b = 2 then 11 / (#(S v false) : ℝ) else 0) ≤
      #I * qc + 11 * p := by
  by_cases hb : b ⊆ W ∧ #b = 2
  · obtain ⟨hb, h2⟩ := hb
    obtain ⟨w, w', hn, rfl⟩ := card_eq_two.1 h2
    have := h w (hb (by simp)) w' (hb (by simp)) hn
    refine le_trans (le_of_eq ?_) (add_le_add_right (mul_le_mul_of_nonneg_left this
      (by norm_num : (0 : ℝ) ≤ 11)) _)
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    simp only [Fintype.sum_bool, h2, and_true, insert_subset_iff, singleton_subset_iff]
    split_ifs <;> ring
  · rw [sum_congr rfl fun v hv => show _ = qc by
      rw [if_neg fun h => hb ⟨h.1.trans (hS v hv _), h.2⟩,
        if_neg fun h => hb ⟨h.1.trans (hS v hv _), h.2⟩]; ring]
    rw [sum_const, nsmul_eq_mul]; linarith

/-- The rate of a cross step. -/
lemma qc_facts {c₀ : ℝ} (hc : 0 < c₀) {m : ℕ} (hm : 1 ≤ m) {x y C : ℝ}
    (hx : (m : ℝ) ^ (9 / 10 : ℝ) ≤ x) (hy : (m : ℝ) ^ (9 / 10 : ℝ) ≤ y) (hC : c₀ * x * y ≤ C) :
    2 ≤ 2 / c₀ * (m : ℝ) ^ (-(9 / 5) : ℝ) * C := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (m : ℝ) ^ (9 / 5 : ℝ) ≤ x * y := by
    rw [show (9 / 5 : ℝ) = 9 / 10 + 9 / 10 by norm_num, Real.rpow_add hp]
    exact mul_le_mul hx hy (by positivity) (le_trans (by positivity) hx)
  have h2 : c₀ * (m : ℝ) ^ (9 / 5 : ℝ) ≤ C := by
    have := mul_le_mul_of_nonneg_left h1 hc.le; linarith
  calc (2 : ℝ) = 2 / c₀ * (m : ℝ) ^ (-(9 / 5) : ℝ) * (c₀ * (m : ℝ) ^ (9 / 5 : ℝ)) := by
        rw [Real.rpow_neg hp.le]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

lemma qc_sum {c₀ : ℝ} (hc : 0 < c₀) {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ m) :
    n * (2 / c₀ * (m : ℝ) ^ (-(9 / 5) : ℝ)) ≤ 2 / c₀ * (m : ℝ) ^ (-(4 / 5) : ℝ) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (n : ℝ) ≤ m := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_right hn' (by positivity)).trans (le_of_eq ?_)
  rw [show (-(4 / 5) : ℝ) = 1 + -(9 / 5) by norm_num, Real.rpow_add hp, Real.rpow_one]; ring

/-- The test sets. -/
def iT (W I : Finset V) (S : V → Bool → Finset V) (𝓨 : Finset (Finset V)) :
    Finset (Finset (Finset V)) :=
  (W ×ˢ (𝓨 ∪ (I ×ˢ (univ : Finset Bool)).image fun p => S p.1 p.2)).image fun p => tT p.1 p.2

lemma iT_card {W I : Finset V} (S : V → Bool → Finset V) {𝓨 : Finset (Finset V)} {m : ℕ}
    (hm : 1 ≤ m) (hW : #W ≤ m) (hI : #I ≤ m) (hY : #𝓨 ≤ m ^ 3) :
    (#(iT W I S 𝓨) : ℝ) ≤ 3 * (m : ℝ) ^ 4 := by
  have h1 : #(𝓨 ∪ (I ×ˢ (univ : Finset Bool)).image fun p => S p.1 p.2) ≤ 3 * m ^ 3 := by
    refine (card_union_le _ _).trans ?_
    have h2 : #((I ×ˢ (univ : Finset Bool)).image fun p => S p.1 p.2) ≤ #I * 2 :=
      card_image_le.trans (by rw [card_product]; simp)
    have h3 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
    omega
  have : #(iT W I S 𝓨) ≤ 3 * m ^ 4 := by
    refine card_image_le.trans ?_
    rw [card_product]
    exact (Nat.mul_le_mul hW h1).trans (le_of_eq (by ring))
  exact_mod_cast this

/-- Step 8. -/
theorem inside (hP : SpreadRunStmt) (hM : MatchStmt) : InsideStmt := by
  intro c₀ z' hc hz
  refine ⟨⌈1200000 / z'⌉₊ + 1, fun k₀ hk => ?_⟩
  have hk1 : 1 ≤ k₀ := by omega
  have hk0 : (0 : ℝ) < k₀ := by exact_mod_cast hk1
  have hk2 : 1200000 < k₀ * z' := by
    rw [← div_lt_iff₀ hz]
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hk)
  set j := ⌈z' * k₀ ^ 2 / 2⌉₊ with hj
  have hj1 : 1 ≤ j := Nat.ceil_pos.2 (by positivity)
  have hj2 : (j : ℝ) < z' * k₀ ^ 2 / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hj3 : 2 * (k₀ : ℝ) < ea / 3 * j := by
    have h1 : z' * k₀ ^ 2 / 2 ≤ j := Nat.le_ceil _
    have h2 := mul_lt_mul_of_pos_right hk2 hk0
    simp only [ea]; norm_num; nlinarith
  obtain ⟨m₀, hm₀⟩ := ins_big c₀ k₀ j hc hj3
  refine ⟨m₀, fun V m W I H S Cr 𝓨 hm hW hI hYc hY hsym hS hd hov hH hpar => ?_⟩
  have B := hm₀ m hm
  set ψ := (m : ℝ) ^ (-ea / 3)
  set t := (m : ℝ) ^ (1 / 20 : ℝ)
  have hmp : (0 : ℝ) < m := by exact_mod_cast B.one
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · refine ⟨fun _ => ∅, by simp, by simp, by simp, fun w _ Y _ => ?_, fun X _ Z _ _ _ => ?_⟩
    · simp; positivity
    · simp; positivity
  obtain ⟨vt, idx, e1, e2⟩ := enum_I hIne
  have hI' : IHyp W H (fun k => S (vt k)) (fun k => Cr (vt k)) #I j c₀ ψ t
      (2 / c₀ * (m : ℝ) ^ (-(9 / 5) : ℝ)) :=
    { symm := hsym
      sub := fun k hk s => (hS _ (e1 k hk).1 s).1
      disj := fun k hk => hd _ (e1 k hk).1
      big := fun k hk s => (hS _ (e1 k hk).1 s).2.imp id fun h => B.deg _ h
      hdeg := fun k hk s => hH _ (e1 k hk).1 s
      par := fun k hk => (hpar _ (e1 k hk).1).imp id fun ⟨a, b, c, d, f, g⟩ =>
        ⟨a, b, d, f, qc_facts hc B.one (c false) (c true) g, B.cr _ (c true), g⟩
      ψ0 := B.ψ0
      t0 := B.t0
      qc0 := by positivity
      rate := fun b => by
        have h1 := rate_le (b := b) (qc := 2 / c₀ * (m : ℝ) ^ (-(9 / 5) : ℝ))
          (fun v hv s => (hS v hv s).1) (by positivity) hov
        rw [← enum_sum e1 e2] at h1
        have h2 := qc_sum hc B.one hI
        have h3 := B.rate
        exact h1.trans (by linarith) }
  obtain ⟨M, hr, hsp, hJ⟩ := inside_run hP hM hI' (𝓣 := iT W I S 𝓨) (𝓙 := iJ W k₀ j)
    (fun T hT => by obtain ⟨p, -, rfl⟩ := mem_image.1 hT; exact ⟨_, _, rfl⟩)
    (fun w hw k hk s => mem_image.2 ⟨(w, S (vt k) s), mem_product.2 ⟨hw, mem_union_right _
      (mem_image.2 ⟨(vt k, s), mem_product.2 ⟨(e1 k hk).1, mem_univ _⟩, rfl⟩)⟩, rfl⟩) hj1
    (fun J hJ => by
      obtain ⟨P, -, h⟩ := mem_biUnion.1 hJ; exact (mem_powersetCard.1 h).2)
    (lt_of_le_of_lt (add_le_add
      (mul_le_mul_of_nonneg_right (iJ_card hW k₀ j) (pow_nonneg B.ψ0 _))
      (mul_le_mul_of_nonneg_right (iT_card S B.one hW hI hYc) (Real.exp_pos _).le)) B.fin)
  have key : ∀ e : Finset V, (∃ v ∈ I, e ∈ iN M (idx v)) ↔ e ∈ (range (3 * #I)).biUnion M := by
    intro e; rw [mem_all]
    constructor
    · rintro ⟨v, hv, h⟩; exact ⟨_, (e2 v hv).1, h⟩
    · rintro ⟨k, hk, h⟩; exact ⟨vt k, (e1 k hk).1, by rwa [(e1 k hk).2]⟩
  refine ⟨fun v => iN M (idx v), fun v hv e he => ?_, fun v hv w hw => ?_, fun v hv v' hv' hn => ?_,
    fun w hw Y hYY => ?_, fun X hX Z hZ h1 h2 => ?_⟩
  · have := iN_form hI' hr (e2 v hv).1 he
    simpa only [(e2 v hv).2] using this
  · rcases mem_union.1 hw with h | h
    · exact iN_uniq hI' hr (e2 v hv).1 (s := true) (by simpa only [(e2 v hv).2] using h)
    · exact iN_uniq hI' hr (e2 v hv).1 (s := false) (by simpa only [(e2 v hv).2] using h)
  · exact iN_disj hr (e2 v hv).1 (e2 v' hv').1 fun h => hn (by
      rw [← (e2 v hv).2, h, (e2 v' hv').2])
  · have h1 := hsp (tT w Y) (mem_image.2 ⟨(w, Y), mem_product.2 ⟨hw, mem_union_left _ hYY⟩, rfl⟩)
    rw [tT_inter] at h1
    have h2 : (#(tT w Y) : ℝ) ≤ #Y := by exact_mod_cast tT_card_le _ _
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two B.ψ0)
    have h4 := mul_le_mul_of_nonneg_right B.out.1 (Nat.cast_nonneg (α := ℝ) #Y)
    have h5 := B.out.2
    simp only [key]
    refine le_trans (le_of_eq ?_) (h1.le.trans (by linarith))
    congr!
  · have := h2_of_iJ hk1 hj2 hJ hX hZ h1 h2
    simp only [key]
    convert this


end LargeN
