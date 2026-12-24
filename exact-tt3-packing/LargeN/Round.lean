module

public import LargeN.CoverDefs
public import RequestProject.Pseudorandom.Theorem12

@[expose] public section

/-! # Step 4: rounding a fractional packing with the Ehard–Glock–Joos theorem -/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type}

/-! ## Random choice -/

/-- The weights of all subsets add up to one. -/
lemma round_total {α : Type} (p : α → ℝ) (S : Finset α) :
    ∑ R ∈ S.powerset, (∏ i ∈ R, p i) * ∏ i ∈ S \ R, (1 - p i) = 1 := by
  rw [← prod_add]; simp

lemma round_bE {α : Type} (p : α → ℝ) (T : α) :
    bE p {T} (fun R => if T ∈ R then (1 : ℝ) else 0) = p T := by
  have : ({T} : Finset α).powerset = {∅, {T}} := by
    ext x; simp [subset_singleton_iff]
  rw [bE, this, sum_pair (by simp [eq_comm])]
  simp

/-- A random subset has nearly the expected size on each member of a small family. -/
lemma round_good (hC : ChernoffStmt) {α ι : Type} (p : α → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (S : Finset α) (P : Finset ι) (A : ι → Finset α) (hA : ∀ i ∈ P, A i ⊆ S) {μ s : ℝ}
    (hs : 0 < s) (hμ : ∀ i ∈ P, ∑ T ∈ A i, p T ≤ μ)
    (h : (#P : ℝ) * (2 * Real.exp (-s ^ 2 / (4 * (μ + s)))) < 1) :
    ∃ R ⊆ S, ∀ i ∈ P, |(#{T ∈ A i | T ∈ R} : ℝ) - ∑ T ∈ A i, p T| < s := by
  by_contra hc
  push Not at hc
  have wn : ∀ R : Finset α, 0 ≤ (∏ i ∈ R, p i) * ∏ i ∈ S \ R, (1 - p i) := fun R =>
    mul_nonneg (prod_nonneg fun i _ => (hp i).1) (prod_nonneg fun i _ => sub_nonneg.2 (hp i).2)
  have h1 : ∀ i ∈ P, bernG p S (fun R => s ≤ |(#{T ∈ A i | T ∈ R} : ℝ) - ∑ T ∈ A i, p T|) ≤
      2 * Real.exp (-s ^ 2 / (4 * (μ + s))) := by
    intro i hi
    have := hC α α p S (A i) (fun T => {T}) (fun T R => if T ∈ R then 1 else 0) 1 s hp
      (fun T hT => singleton_subset_iff.2 (hA i hi hT))
      (fun T _ T' _ n => disjoint_singleton.2 n)
      (fun T R => by split_ifs <;> norm_num) one_pos hs
    simp only [round_bE, mem_inter, mem_singleton, and_true, sum_boole, mul_one] at this
    refine this.trans ?_
    have n : 0 ≤ ∑ T ∈ A i, p T := sum_nonneg fun T _ => (hp T).1
    have := hμ i hi
    gcongr 2 * Real.exp ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    gcongr
  have h2 : 1 ≤ ∑ i ∈ P, bernG p S (fun R => s ≤ |(#{T ∈ A i | T ∈ R} : ℝ) - ∑ T ∈ A i, p T|) := by
    rw [← round_total p S]
    simp only [bernG, sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun R hR => ?_
    obtain ⟨i, hi, hh⟩ := hc R (mem_powerset.1 hR)
    refine le_trans (by rw [if_pos hh]) (single_le_sum (f := fun i =>
      if s ≤ |(#{T ∈ A i | T ∈ R} : ℝ) - ∑ T ∈ A i, p T| then
        (∏ i ∈ R, p i) * ∏ i ∈ S \ R, (1 - p i) else 0) (fun j _ => ?_) hi)
    split_ifs
    · exact wn R
    · exact le_rfl
  have h3 := sum_le_sum h1
  rw [sum_const, nsmul_eq_mul] at h3
  linarith

/-! ## Triples as edges of the hypergraph of pairs -/

/-- The pairs inside `T`, as vertices of the hypergraph. -/
def rphi (U T : Finset V) : Finset {e // e ∈ U.powersetCard 2} :=
  univ.filter fun e => e.1 ⊆ T

lemma rphi_card {U T : Finset V} (h : T ⊆ U) (c : #T = 3) : #(rphi U T) = 3 := by
  have : (rphi U T).map (Function.Embedding.subtype _) = T.powersetCard 2 := by
    ext e
    simp only [rphi, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply,
      Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right, mem_powersetCard]
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, b.2⟩
    · rintro ⟨a, b⟩; exact ⟨a, a.trans h, b⟩
  rw [← card_map, this, card_powersetCard, c]; rfl

lemma rphi_sub {U T T' : Finset V} (h : T ⊆ U) (c : #T = 3) (e : rphi U T ⊆ rphi U T') :
    T ⊆ T' := by
  intro x hx
  obtain ⟨y, hy, n⟩ := exists_mem_ne (by omega : 1 < #T) x
  have hm : ({x, y} : Finset V) ∈ U.powersetCard 2 :=
    mem_powersetCard.2 ⟨by simp [insert_subset_iff, h hx, h hy], card_pair n.symm⟩
  have : ⟨_, hm⟩ ∈ rphi U T := by simp [rphi, insert_subset_iff, hx, hy]
  have := e this
  simp only [rphi, mem_filter] at this
  exact this.2 (by simp)

lemma rphi_disj {U T T' : Finset V} (h : T ⊆ U) (d : Disjoint (rphi U T) (rphi U T')) :
    #(T ∩ T') ≤ 1 := by
  by_contra hc
  obtain ⟨x, hx, y, hy, n⟩ := one_lt_card.1 (not_le.1 hc)
  rw [mem_inter] at hx hy
  have hm : ({x, y} : Finset V) ∈ U.powersetCard 2 :=
    mem_powersetCard.2 ⟨by simp [insert_subset_iff, h hx.1, h hy.1], card_pair n⟩
  have a : ⟨_, hm⟩ ∈ rphi U T := by simp [rphi, insert_subset_iff, hx, hy]
  have b : ⟨_, hm⟩ ∈ rphi U T' := by simp [rphi, insert_subset_iff, hx, hy]
  exact Finset.disjoint_left.1 d a b

/-- The number of pairs `v u`, `u ∈ N`, in the triples of `X`. -/
def rwt (N : Finset V) (v : V) (X : Finset (Finset V)) : ℝ :=
  ∑ T ∈ X, (#{u ∈ N | v ∈ T ∧ u ∈ T} : ℝ)

/-- Theorem 1.2 of Ehard–Glock–Joos for triple systems. -/
lemma round_egj : ∃ Δ₀ : ℝ, ∀ Δ : ℝ, Δ₀ ≤ Δ → 1 ≤ Δ → ∀ (V : Type) (U : Finset V)
    (H : Finset (Finset V)), (∀ T ∈ H, T ⊆ U ∧ #T = 3) →
    (∀ u v, u ≠ v → (#{T ∈ H | u ∈ T ∧ v ∈ T} : ℝ) ≤ Δ) →
    (#H : ℝ) ≤ Real.exp (Δ ^ ((1 / 900 : ℝ) ^ 2)) →
    ∀ (ι : Type) [Fintype ι] (N : ι → Finset V) (v : ι → V), (∀ i, N i ⊆ U ∧ v i ∈ U ∧ v i ∉ N i) →
    (Fintype.card ι : ℝ) ≤ Real.exp (Δ ^ ((1 / 900 : ℝ) ^ 2)) →
    ∃ M ⊆ H, (∀ T ∈ M, ∀ T' ∈ M, T ≠ T' → #(T ∩ T') ≤ 1) ∧
      ∀ i, 3 * Δ ^ (3 / 2 : ℝ) ≤ rwt (N i) (v i) H →
        (1 - Δ ^ (-(1 / 900) : ℝ)) * (rwt (N i) (v i) H / Δ) ≤ rwt (N i) (v i) M := by
  obtain ⟨Δ₀, h0⟩ := Pseudorandom.theorem_1_2 (1 / 2) (by norm_num) (by norm_num) 3 (by norm_num)
  refine ⟨Δ₀, fun Δ hΔ h1 V U H hH hdeg hcard ι _ N v hN hι => ?_⟩
  have e1 : (1 / 2 : ℝ) / (50 * ((3 : ℕ) : ℝ) ^ 2) = 1 / 900 := by norm_num
  have e2 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  have e3 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [e1, e2, e3] at h0
  have inj : Set.InjOn (rphi U) (H : Set (Finset V)) := fun T hT T' hT' e =>
    (rphi_sub (hH T hT).1 (hH T hT).2 e.le).antisymm (rphi_sub (hH T' hT').1 (hH T' hT').2 e.ge)
  let W : ι → Finset {e // e ∈ U.powersetCard 2} → ℝ := fun i E =>
    (#{u ∈ N i | ∃ e ∈ E, e.1 = {v i, u}} : ℝ)
  have hW : ∀ i T, W i (rphi U T) = (#{u ∈ N i | v i ∈ T ∧ u ∈ T} : ℝ) := by
    intro i T
    simp only [W]
    congr 2
    refine filter_congr fun u hu => ?_
    constructor
    · rintro ⟨e, he, h⟩
      have := (mem_filter.1 he).2
      rw [h] at this
      simpa [insert_subset_iff] using this
    · rintro ⟨a, b⟩
      have n : v i ≠ u := fun e => (hN i).2.2 (e ▸ hu)
      exact ⟨⟨{v i, u}, mem_powersetCard.2 ⟨by
        simp [insert_subset_iff, (hN i).2.1, (hN i).1 hu], card_pair n⟩⟩,
        by simp [rphi, insert_subset_iff, a, b], rfl⟩
  have hwt : ∀ i, ∀ X ⊆ H, Pseudorandom.weight (W i) (X.image (rphi U)) = rwt (N i) (v i) X := by
    intro i X hX
    rw [Pseudorandom.weight, sum_image fun a ha b hb e => inj (hX ha) (hX hb) e, rwt]
    exact sum_congr rfl fun T _ => hW i T
  obtain ⟨M', hM', hmat, hM⟩ := h0 Δ hΔ _ (H.image (rphi U)) (by
      intro E hE
      obtain ⟨T, hT, rfl⟩ := mem_image.1 hE
      exact rphi_card (hH T hT).1 (hH T hT).2) (by
      intro e
      obtain ⟨u, w, n, he⟩ := card_eq_two.1 (mem_powersetCard.1 e.2).2
      refine le_trans ?_ (hdeg u w n)
      rw [Pseudorandom.degree, filter_image]
      refine Nat.cast_le.2 (card_image_le.trans (card_le_card fun T hT => ?_))
      simpa [rphi, he, insert_subset_iff] using hT) (by
      intro e f n
      refine le_trans ?_ (Real.one_le_rpow h1 (by norm_num))
      rw [Pseudorandom.codegree, filter_image]
      refine Nat.cast_le_one.2 (card_image_le.trans (card_le_one.2 fun T hT T' hT' => ?_))
      have key : ∀ T ∈ H, e.1 ⊆ T → f.1 ⊆ T → e.1 ∪ f.1 = T := by
        intro T hT a b
        refine eq_of_subset_of_card_le (union_subset a b) ?_
        rw [(hH T hT).2]
        have ce := (mem_powersetCard.1 e.2).2
        have cf := (mem_powersetCard.1 f.2).2
        by_contra hc
        have a1 := eq_of_subset_of_card_le (subset_union_left : e.1 ⊆ e.1 ∪ f.1) (by omega)
        have a2 := eq_of_subset_of_card_le (subset_union_right : f.1 ⊆ e.1 ∪ f.1) (by omega)
        exact n (Subtype.ext (a1.trans a2.symm))
      simp only [rphi, mem_filter, mem_univ, true_and] at hT hT'
      rw [← key T hT.1 hT.2.1 hT.2.2, ← key T' hT'.1 hT'.2.1 hT'.2.2])
    (le_trans (Nat.cast_le.2 card_image_le) hcard) ι W (fun _ _ _ => Nat.cast_nonneg _) hι
  have im : (H.filter fun T => rphi U T ∈ M').image (rphi U) = M' := by
    ext E
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨T, ⟨-, h⟩, rfl⟩; exact h
    · intro h
      obtain ⟨T, hT, rfl⟩ := mem_image.1 (hM' h)
      exact ⟨T, ⟨hT, h⟩, rfl⟩
  refine ⟨H.filter fun T => rphi U T ∈ M', filter_subset _ _, fun T hT T' hT' n => ?_,
    fun i hi => ?_⟩
  · rw [mem_filter] at hT hT'
    exact rphi_disj (hH T hT.1).1 (hmat _ hT.2 _ hT'.2 fun e => n (inj hT.1 hT'.1 e))
  · have := hM i (by
      intro E hE
      obtain ⟨T, hT, rfl⟩ := mem_image.1 hE
      rw [hwt i H subset_rfl]
      refine le_trans ?_ hi
      gcongr
      have := card_le_card (s := {u ∈ N i | v i ∈ T ∧ u ∈ T}) (t := T)
        fun u hu => (mem_filter.1 hu).2.2
      rw [(hH T hT).2] at this
      rw [hW]
      exact_mod_cast this)
    rw [← im, hwt i _ (filter_subset _ _), hwt i H subset_rfl] at this
    linarith [(abs_le.1 this).1]

/-! ## Numerics -/

lemma round_num (Δ₀ : ℝ) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ K s Δ : ℝ, K = (m : ℝ) ^ (1 / 8 : ℝ) →
    s = √K * Real.log m → Δ = K / 7 + s →
    0 < K ∧ 0 < s ∧ Δ₀ ≤ Δ ∧ 1 ≤ Δ ∧ (m : ℝ) ^ 3 ≤ Real.exp (Δ ^ ((1 / 900 : ℝ) ^ 2)) ∧
    (m : ℝ) ^ 2 * (2 * Real.exp (-s ^ 2 / (4 * (K / 7 + s)))) < 1 ∧
    2 * s / Δ ≤ 1 / 2 ∧ 2 * s / Δ + Δ ^ (-(1 / 900) : ℝ) ≤ (m : ℝ) ^ (-10 * ea) ∧
    6 * √Δ ≤ K := by
  have t : ∀ c : ℝ, 0 < c → ∀ C : ℝ, ∀ᶠ m : ℕ in Filter.atTop, C ≤ (m : ℝ) ^ c := fun c hc C =>
    ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
  have l : ∀ c : ℝ, 0 < c → ∀ᶠ m : ℕ in Filter.atTop, Real.log m ≤ (m : ℝ) ^ c := fun c hc => by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((isLittleO_log_rpow_atTop hc).bound one_pos)
    filter_upwards [this, Filter.eventually_ge_atTop 1] with m h h1
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast h1
    simp only [one_mul, Real.norm_eq_abs] at h
    rw [abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) ^ c)] at h
    exact (le_abs_self _).trans h
  have lg : ∀ᶠ m : ℕ in Filter.atTop, 4 ≤ Real.log m :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  have := (((((((t (1 / 8) (by norm_num) (7 * |Δ₀| + 1000)).and (l (1 / 100) (by norm_num))).and
    (l (1 / 12960000) (by norm_num))).and (t (1 / 12960000) (by norm_num) 21)).and lg).and
    (t (1 / 7200 - 1 / 10000) (by norm_num) 14)).and
    (t (1 / 16 - 1 / 100 - 1 / 10000) (by norm_num) 28)).and (Filter.eventually_ge_atTop 3)
  obtain ⟨m₀, h⟩ := Filter.eventually_atTop.1 this
  refine ⟨m₀, fun m hm K s Δ hK hs hΔ => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := h m hm
  have m3 : (3 : ℝ) ≤ m := by exact_mod_cast a8
  have m0 : (0 : ℝ) < m := by linarith
  have m1 : (1 : ℝ) ≤ m := by linarith
  set x : ℝ := (m : ℝ)
  set L := Real.log x
  rw [← hK] at a1
  have d1 := le_abs_self Δ₀
  have d2 := abs_nonneg Δ₀
  have K0 : 0 < K := by rw [hK]; positivity
  have sK : √K = x ^ (1 / 16 : ℝ) := by
    rw [hK, Real.sqrt_eq_rpow, ← Real.rpow_mul m0.le]; norm_num
  have sq : √K * √K = K := Real.mul_self_sqrt K0.le
  have s0 : 0 < s := by rw [hs]; positivity
  -- `s` is much smaller than `K`
  have b1 : 28 * L ≤ √K * x ^ (-(1 / 10000) : ℝ) := by
    rw [sK, ← Real.rpow_add m0]
    calc 28 * L ≤ x ^ (1 / 16 - 1 / 100 - 1 / 10000 : ℝ) * x ^ (1 / 100 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add m0]; norm_num
  have b2 : 28 * s ≤ K * x ^ (-(1 / 10000) : ℝ) := by
    calc 28 * s = √K * (28 * L) := by rw [hs]; ring
      _ ≤ √K * (√K * x ^ (-(1 / 10000) : ℝ)) := by gcongr
      _ = _ := by rw [← mul_assoc, sq]
  have b3 : x ^ (-(1 / 10000) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos m1 (by norm_num)
  have b4 : 28 * s ≤ K := b2.trans (mul_le_of_le_one_right K0.le b3)
  have D0 : 0 < Δ := by rw [hΔ]; positivity
  have DK : K / 7 ≤ Δ := by linarith
  have c1 : 2 * s / Δ ≤ x ^ (-(1 / 10000) : ℝ) / 2 := by
    rw [div_le_iff₀ D0]
    have : x ^ (-(1 / 10000) : ℝ) * (K / 7) ≤ x ^ (-(1 / 10000) : ℝ) * Δ := by gcongr
    linarith
  have c2 : Δ ^ (-(1 / 900) : ℝ) ≤ x ^ (-(1 / 10000) : ℝ) / 2 := by
    have e7 : (7 : ℝ) ^ (1 / 900 : ℝ) ≤ 7 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 7)
        (by norm_num : (1 / 900 : ℝ) ≤ 1)
    calc Δ ^ (-(1 / 900) : ℝ) ≤ (K / 7) ^ (-(1 / 900) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) DK (by norm_num)
      _ = x ^ (-(1 / 7200) : ℝ) * 7 ^ (1 / 900 : ℝ) := by
          rw [Real.div_rpow K0.le (by norm_num), hK, ← Real.rpow_mul m0.le,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 7), div_inv_eq_mul]; norm_num
      _ ≤ x ^ (-(1 / 7200) : ℝ) * (x ^ (1 / 7200 - 1 / 10000 : ℝ) / 2) := by gcongr; linarith
      _ = _ := by rw [mul_div_assoc', ← Real.rpow_add m0]; norm_num
  refine ⟨K0, s0, by linarith, by linarith, ?_, ?_, by linarith, ?_, ?_⟩
  · have : x ^ 3 = Real.exp (3 * L) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log m0]; norm_cast
    rw [this]
    refine Real.exp_le_exp.2 ?_
    calc 3 * L ≤ 3 * x ^ (1 / 12960000 : ℝ) := by gcongr
      _ ≤ (x ^ (1 / 12960000 : ℝ) * x ^ (1 / 12960000 : ℝ)) / 7 := by nlinarith
      _ = x ^ (1 / 8 * (1 / 900) ^ 2 : ℝ) / 7 := by
          rw [← Real.rpow_add m0]; norm_num
      _ ≤ (K / 7) ^ ((1 / 900 : ℝ) ^ 2) := by
          rw [Real.div_rpow K0.le (by norm_num), hK, ← Real.rpow_mul m0.le]
          gcongr
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 7)
            (by norm_num : ((1 / 900 : ℝ) ^ 2) ≤ 1)
      _ ≤ _ := by gcongr
  · have e : 3 * L ≤ s ^ 2 / (4 * (K / 7 + s)) := by
      rw [le_div_iff₀ (by positivity)]
      have : s ^ 2 = K * L ^ 2 := by rw [hs, mul_pow, pow_two √K, sq]
      rw [this]
      have : 3 * L * (4 * (K / 7 + s)) ≤ 3 * L * (4 * (K / 3)) := by gcongr; linarith
      nlinarith [mul_pos K0 (by linarith : 0 < L)]
    have : Real.exp (-s ^ 2 / (4 * (K / 7 + s))) ≤ (x ^ 3)⁻¹ := by
      have : x ^ 3 = Real.exp (3 * L) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log m0]; norm_cast
      rw [this, ← Real.exp_neg, neg_div]
      exact Real.exp_le_exp.2 (neg_le_neg e)
    calc _ ≤ x ^ 2 * (2 * (x ^ 3)⁻¹) := by gcongr
      _ = 2 / x := by field_simp
      _ < 1 := by rw [div_lt_one m0]; linarith
  · have : -10 * ea = -(1 / 10000) := by norm_num [ea]
    rw [this]; linarith
  · have : √Δ ≤ √K := Real.sqrt_le_sqrt (by linarith)
    have : 6 ≤ √K := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith

/-- The two cases of step 4. -/
lemma round_ana {K s Δ q t σ w c d e : ℝ} (hK : 0 < K) (hs : 0 < s) (hΔ : Δ = K / 7 + s)
    (q0 : 0 ≤ q) (σ0 : 0 ≤ σ) (σt : σ ≤ t) (td : t ≤ d)
    (hw : K / 7 * (t - σ) - s * t ≤ w) (h1 : 2 * s / Δ ≤ 1 / 2) (h2 : 2 * s / Δ + q ≤ e)
    (h3 : 6 * √Δ ≤ K) (q1 : q ≤ 1) (c0 : 0 ≤ c)
    (hc : 3 * Δ ^ (3 / 2 : ℝ) ≤ w → (1 - q) * (w / Δ) ≤ c) :
    t - c ≤ 2 * σ + K + e * d := by
  have D0 : 0 < Δ := by rw [hΔ]; positivity
  have t0 : 0 ≤ t := σ0.trans σt
  have r0 : 0 ≤ 2 * s / Δ := by positivity
  have hB : t - σ - 2 * s / Δ * t ≤ w / Δ := by
    rw [le_div_iff₀ D0]
    have : (t - σ - 2 * s / Δ * t) * Δ = (t - σ) * Δ - 2 * s * t := by field_simp
    rw [this, hΔ]; nlinarith
  have hed : (2 * s / Δ + q) * t ≤ e * d := by gcongr; linarith
  generalize 2 * s / Δ = r at *
  by_cases h : 3 * Δ ^ (3 / 2 : ℝ) ≤ w
  · have h4 := hc h
    have h5 := mul_le_mul_of_nonneg_left hB (sub_nonneg.2 q1)
    have : 0 ≤ q * (σ + r * t) := by positivity
    nlinarith
  · have e1 : Δ ^ (3 / 2 : ℝ) = √Δ * Δ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one D0.ne']; norm_num
    have h4 : w / Δ ≤ 3 * √Δ := by
      rw [div_le_iff₀ D0]; rw [e1] at h; linarith
    have : r * t ≤ 1 / 2 * t := by gcongr
    have : 0 ≤ e * d := le_trans (by positivity) hed
    linarith

/-- Step 4. -/
theorem round (hC : ChernoffStmt) : RoundStmt := by
  obtain ⟨Δ₀, hE⟩ := round_egj
  obtain ⟨m₀, hN⟩ := round_num Δ₀
  refine ⟨m₀, fun V U J y 𝓓 hm h𝓓 hD Js Jd hy hsup hld => ?_⟩
  obtain ⟨K0, s0, n1, n2, n3, n4, n5, n6, n7⟩ := hN #U hm _ _ _ rfl rfl rfl
  set K : ℝ := (#U : ℝ) ^ (1 / 8 : ℝ)
  set s : ℝ := √K * Real.log #U
  set Δ : ℝ := K / 7 + s with hΔ
  have D0 : 0 < Δ := by linarith
  let S : Finset (Finset V) := {T ∈ U.powerset | y T ≠ 0}
  let P : Finset (V × V) := {q ∈ U ×ˢ U | J q.1 q.2}
  let A : V × V → Finset (Finset V) := fun q => {T ∈ S | q.1 ∈ T ∧ q.2 ∈ T}
  have pA : ∀ q, ∑ T ∈ A q, K / 7 * y T = K / 7 * ldU U y q.1 q.2 := by
    intro q
    rw [ldU, ← mul_sum]
    congr 1
    refine sum_subset (fun T hT => ?_) fun T hT hn => ?_
    · simp only [A, S, mem_filter] at hT ⊢; exact ⟨hT.1.1, hT.2⟩
    · by_contra h
      simp only [A, S, mem_filter] at hT hn
      exact hn ⟨⟨hT.1, h⟩, hT.2⟩
  have cP : (#P : ℝ) ≤ (#U : ℝ) ^ 2 := by
    have := card_filter_le (U ×ˢ U) fun q => J q.1 q.2
    rw [card_product, ← sq] at this
    exact_mod_cast this
  obtain ⟨R, hR, hdeg⟩ := round_good hC (fun T => K / 7 * y T) (fun T => by
      obtain ⟨a, b⟩ := hy T
      refine ⟨by positivity, ?_⟩
      calc K / 7 * y T ≤ K / 7 * (7 / K) := by gcongr
        _ = 1 := by field_simp) S P A (fun _ _ => filter_subset _ _) (μ := K / 7) s0
      (fun q hq => by
        rw [pA]; exact mul_le_of_le_one_right (by positivity) (hld _ _ (mem_filter.1 hq).2))
      (lt_of_le_of_lt (by gcongr) n4)
  have hR' : ∀ T ∈ R, y T ≠ 0 := fun T hT => (mem_filter.1 (hR hT)).2
  have deg : ∀ u v, J u v →
      |(#{T ∈ R | u ∈ T ∧ v ∈ T} : ℝ) - K / 7 * ldU U y u v| < s := by
    intro u v h
    have := hdeg (u, v) (mem_filter.2 ⟨mem_product.2 ⟨(Jd u v h).1, (Jd u v h).2.1⟩, h⟩)
    rw [pA] at this
    convert this using 5
    ext T
    simp only [A, mem_filter]
    exact ⟨fun a => ⟨⟨hR a.1, a.2⟩, a.1⟩, fun a => ⟨a.2, a.1.2⟩⟩
  have cR : (#R : ℝ) ≤ (#U : ℝ) ^ 3 := by
    have : R ⊆ U.powersetCard 3 := fun T hT =>
      mem_powersetCard.2 ⟨(hsup T (hR' T hT)).2.1, (hsup T (hR' T hT)).1⟩
    have := card_le_card this
    rw [card_powersetCard] at this
    have := this.trans (Nat.choose_le_pow #U 3)
    exact_mod_cast this
  obtain ⟨M, hM, hpk, hcov⟩ := hE Δ n1 n2 V U R
    (fun T hT => ⟨(hsup T (hR' T hT)).2.1, (hsup T (hR' T hT)).1⟩) (by
      intro u v n
      by_cases h : J u v
      · have a := (abs_lt.1 (deg u v h)).2
        have b := mul_le_of_le_one_right (by positivity : 0 ≤ K / 7) (hld u v h)
        linarith
      · rw [filter_false_of_mem, card_empty]
        · simpa using D0.le
        · intro T hT a
          exact h ((hsup T (hR' T hT)).2.2 u a.1 v a.2 n)) (cR.trans n3)
    {q // q ∈ U ×ˢ 𝓓} (fun q => {u ∈ q.1.2 | J q.1.1 u}) (fun q => q.1.1) (by
      rintro ⟨⟨v, D⟩, hq⟩
      obtain ⟨a, b⟩ := mem_product.1 hq
      exact ⟨(filter_subset _ _).trans (hD D b), a,
        fun h => (Jd _ _ (mem_filter.1 h).2).2.2 rfl⟩) (by
      refine le_trans ?_ n3
      rw [Fintype.card_coe, card_product]
      have := Nat.mul_le_mul_left #U h𝓓
      rw [← pow_succ'] at this
      exact_mod_cast this)
  refine ⟨M, fun T hT => hR' T (hM hT), hpk, fun v hv D hDD => ?_⟩
  have hc := hcov ⟨(v, D), mem_product.2 ⟨hv, hDD⟩⟩
  dsimp only at hc
  set N : Finset V := {u ∈ D | J v u}
  have hJ : ∀ u ∈ N, J v u := fun u hu => (mem_filter.1 hu).2
  have swap : ∀ X, rwt N v X = ∑ u ∈ N, (#{T ∈ X | v ∈ T ∧ u ∈ T} : ℝ) := by
    intro X
    rw [rwt]
    exact_mod_cast sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := X) (t := N) fun T u => v ∈ T ∧ u ∈ T
  have e1 : (#{u ∈ D | J v u ∧ ¬ Cov M v u} : ℝ) = #N - #{u ∈ N | Cov M v u} := by
    rw [← filter_filter, eq_sub_iff_add_eq, add_comm]
    exact_mod_cast card_filter_add_card_filter_not (s := N) fun u => Cov M v u
  have e2 : rwt N v M ≤ #{u ∈ N | Cov M v u} := by
    rw [swap, ← sum_boole]
    refine sum_le_sum fun u hu => ?_
    have n := (Jd _ _ (hJ u hu)).2.2
    split_ifs with h
    · refine Nat.cast_le_one.2 (card_le_one.2 fun T hT T' hT' => ?_)
      rw [mem_filter] at hT hT'
      by_contra ne
      exact absurd (hpk T hT.1 T' hT'.1 ne) (not_le.2 (one_lt_card.2
        ⟨v, mem_inter.2 ⟨hT.2.1, hT'.2.1⟩, u, mem_inter.2 ⟨hT.2.2, hT'.2.2⟩, n⟩))
    · rw [filter_false_of_mem fun T hT a => h ⟨n, T, hT, a⟩]; simp
  have e3 : ∑ u ∈ N, (1 - ldU U y v u) = #N - ∑ u ∈ N, ldU U y v u := by
    rw [sum_sub_distrib]; simp
  have l0 : 0 ≤ ∑ u ∈ N, ldU U y v u := sum_nonneg fun u _ => sum_nonneg fun T _ => (hy T).1
  rw [e1]
  refine (sub_le_sub_left e2 _).trans (round_ana K0 s0 hΔ (q := Δ ^ (-(1 / 900) : ℝ))
    (by positivity) (sum_nonneg fun u hu => sub_nonneg.2 (hld _ _ (hJ u hu))) (by linarith)
    (Nat.cast_le.2 (card_filter_le _ _)) ?_ n5 n6 n7
    (Real.rpow_le_one_of_one_le_of_nonpos n2 (by norm_num))
    (sum_nonneg fun _ _ => Nat.cast_nonneg _) hc)
  rw [swap, e3]
  calc _ = ∑ u ∈ N, (K / 7 * ldU U y v u - s) := by
        rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := sum_le_sum fun u hu => by linarith [(abs_lt.1 (deg v u (hJ u hu))).1]

end LargeN
