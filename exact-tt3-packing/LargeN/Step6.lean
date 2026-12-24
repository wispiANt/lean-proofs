module

public import LargeN.CoverDefs

@[expose] public section

/-!
# Step 6: the remaining stars, and the count of cross triples
-/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type}

/-- All inequalities between powers of `m`, with `t = m^{-a}`. -/
structure S6Num (C ε : ℝ) (m : ℕ) (t : ℝ) : Prop where
  pos : 0 < t
  le : t ≤ 1 / 100
  rho : rho m = t
  rr : rr m = t ^ 2
  nine : (m : ℝ) ^ (-9 * ea) = t ^ 9
  k : C * (m : ℝ) ^ (1 / 8 : ℝ) ≤ t ^ 9 * (m : ℝ) ^ (0.48 : ℝ)
  two : (m : ℝ) ^ (2 / 5 : ℝ) ≤ t ^ 4 * (m : ℝ) ^ (0.48 : ℝ) / 2
  tau : (m : ℝ) ^ (0.985 : ℝ) ≤ ε * m
  cr : 2.42 * t ^ 2 ≤ (ε ^ 2 / 16) ^ 2 / 200
  log : ((Nat.log 2 m + 1 : ℕ) : ℝ) * (150 * t) ≤ (m : ℝ) ^ (-ea / 2)

lemma s6_pow {x : ℝ} (hx : 0 < x) (k : ℕ) : (x ^ (-ea)) ^ k = x ^ (-(k : ℝ) * ea) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; ring

/-- A smaller power times a constant is eventually below a larger power. -/
lemma s6_ev {p q : ℝ} (h : p < q) (C : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, C * x ^ p ≤ x ^ q := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 h)).eventually_ge_atTop C,
    Filter.eventually_gt_atTop 0] with x hx h0
  have : x ^ q = x ^ (q - p) * x ^ p := by rw [← Real.rpow_add h0]; congr 1; ring
  rw [this]; exact mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg h0.le _)

lemma s6_num (C ε : ℝ) (hε : 0 < ε) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∃ t, S6Num C ε m t := by
  have ha : (0 : ℝ) < ea := by unfold ea; norm_num
  have e0 := tendsto_rpow_neg_atTop ha
  have hc : 0 < min (1 / 100 : ℝ) ((ε ^ 2 / 16) ^ 2 / 200) := by positivity
  have e1 := e0.eventually_le_const hc
  have e2 := s6_ev (p := 1 / 8) (q := 0.48 - 9 * ea) (by unfold ea; norm_num) C
  have e3 := s6_ev (p := 2 / 5) (q := 0.48 - 4 * ea) (by unfold ea; norm_num) 2
  have e4 := s6_ev (p := 0.985) (q := 1) (by norm_num) ε⁻¹
  have e5 := (isLittleO_log_rpow_atTop (half_pos ha)).bound (c := 1 / 600) (by norm_num)
  have e6 := (tendsto_rpow_atTop (half_pos ha)).eventually_ge_atTop 300
  have E := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually
    (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (Filter.eventually_ge_atTop 1)))))))
  obtain ⟨m₀, h⟩ := Filter.eventually_atTop.1 E
  refine ⟨m₀, fun m hm => ⟨(m : ℝ) ^ (-ea), ?_⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h m hm
  have h0 : (0 : ℝ) < m := by linarith
  have tp : 0 < (m : ℝ) ^ (-ea) := Real.rpow_pos_of_pos h0 _
  have t1 := h1.trans (min_le_left _ _)
  have t2 := h1.trans (min_le_right _ _)
  refine ⟨tp, t1, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s6_pow h0]; norm_num [LargeN.rr]
  · rw [s6_pow h0]; norm_num
  · rw [s6_pow h0, ← Real.rpow_add h0]
    convert h2 using 2; push_cast; ring
  · rw [s6_pow h0, ← Real.rpow_add h0]
    have : (m : ℝ) ^ (-((4 : ℕ) : ℝ) * ea + 0.48) = (m : ℝ) ^ (0.48 - 4 * ea) := by
      congr 1; push_cast; ring
    rw [this]; linarith
  · rw [Real.rpow_one, inv_mul_le_iff₀ hε] at h4; exact h4
  · nlinarith
  · have hl : (Nat.log 2 m : ℝ) ≤ 2 * Real.log m := by
      have a := Real.natLog_le_logb m 2
      have b := Real.log_two_gt_d9
      have c := Real.log_nonneg h7
      refine a.trans ?_
      rw [Real.logb, div_le_iff₀ (by push_cast; linarith)]
      push_cast; nlinarith
    rw [Real.norm_of_nonneg (Real.log_nonneg h7),
      Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)] at h5
    have e : (m : ℝ) ^ (-ea / 2) = (m : ℝ) ^ (ea / 2) * (m : ℝ) ^ (-ea) := by
      rw [← Real.rpow_add h0]; congr 1; ring
    rw [e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ tp.le
    push_cast; linarith

/-- The common context. -/
structure S6Ctx (adj H G R : V → V → Prop) (U W : Finset V) (x : Finset V → ℝ)
    (τ z ε δ' C t : ℝ) (k₀ : ℕ) (M M₁ : Finset (Finset V)) : Prop where
  tour : IsTour adj
  tau : TauOK #U τ
  g : GOK U H G k₀
  w : WROK adj U H G x τ z ε δ' W R
  m : MOK adj U W G R C M
  m1 : M1OK adj U W G R τ M M₁
  n : S6Num C ε #U t

namespace S6Ctx

variable {adj H G R : V → V → Prop} {U W : Finset V} {x : Finset V → ℝ}
  {τ z ε δ' C t : ℝ} {k₀ : ℕ} {M M₁ : Finset (Finset V)}

lemma s6_nb_sub (s : Bool) (v : V) : nb adj U s v ⊆ U := by
  cases s <;> exact filter_subset _ _

lemma nb_mono (h : W ⊆ U) (s : Bool) (v : V) : nb adj W s v ⊆ nb adj U s v := by
  cases s <;> exact filter_subset_filter _ h

variable (c : S6Ctx adj H G R U W x τ z ε δ' C t k₀ M M₁)
include c

lemma k_le : C * (#U : ℝ) ^ (1 / 8 : ℝ) ≤ t ^ 9 * τ :=
  c.n.k.trans (mul_le_mul_of_nonneg_left c.tau.1 (by have := c.n.pos; positivity))

/-- An arc of `G` from `U \ W` to `W` outside `R` belongs to step 4. -/
lemma jj {v w : V} (hv : v ∈ U \ W) (hw : w ∈ W) (g : G v w) (r : ¬ R v w) : JJ G R W v w :=
  ⟨g, fun h => (mem_sdiff.1 hv).2 h.1, r,
    fun h => (mem_sdiff.1 (c.w.rsub _ _ h).1).2 hw⟩

lemma jj' {v w : V} (hv : v ∈ U \ W) (hw : w ∈ W) (g : G v w) (r : ¬ R v w) : JJ G R W w v :=
  let h := c.jj hv hw g r
  ⟨c.g.symm _ _ g, fun h' => h.2.1 ⟨h'.2, h'.1⟩, h.2.2.2, h.2.2.1⟩

/-- The elements of a star outside `R`. -/
lemma extra {v : V} (hv : v ∈ U \ W) (s : Bool) (hd : τ ≤ #(nb adj U s v)) :
    (#{u ∈ nb adj W s v | JJ G R W v u ∧ ¬ Cov M v u} : ℝ) ≤ 2 * t ^ 9 * #(nb adj U s v) := by
  have h := c.m.dag2 v hv s
  rw [c.n.nine] at h
  have h1 : (#(nb adj W s v) : ℝ) ≤ #(nb adj U s v) := by
    exact_mod_cast card_le_card (nb_mono c.w.sub s v)
  have h2 : 0 < t ^ 9 := pow_pos c.n.pos 9
  have h3 := c.k_le
  nlinarith

lemma mem_SS {v w : V} {s : Bool} (h : w ∈ SS adj U W G τ M M₁ v s) :
    τ ≤ #(nb adj U s v) ∧ w ∈ nb adj W s v ∧ G v w ∧ ¬ Cov M v w ∧ ¬ Cov M₁ v w := by
  unfold SS at h
  split_ifs at h with h'
  · exact ⟨h', mem_filter.1 h⟩
  · simp at h

lemma mem_SS_of {v w : V} {s : Bool} (hd : τ ≤ #(nb adj U s v)) (hw : w ∈ nb adj W s v)
    (r : R v w) (h1 : ¬ Cov M₁ v w) : w ∈ SS adj U W G τ M M₁ v s := by
  unfold SS
  rw [if_pos hd]
  exact mem_filter.2 ⟨hw, (c.w.rsub _ _ r).2.2, fun h => (c.m.cov _ _ h).2.2.1 r, h1⟩

lemma few {v : V} (hv : v ∈ U \ W) (s : Bool) (hd : τ ≤ #(nb adj U s v)) :
    (#{w ∈ nb adj W s v | R v w ∧ Cov M₁ v w} : ℝ) ≤ t ^ 2 * #{w ∈ nb adj W s v | R v w} := by
  have h := c.m1.few v hv s hd
  have e : (#U : ℝ) ^ (-2 * ea) = t ^ 2 := c.n.rr
  rwa [e] at h

lemma rdeg {v : V} (hv : v ∈ U \ W) (s : Bool) (hd : τ ≤ #(nb adj U s v)) :
    0.9 * t ^ 3 * #(nb adj U s v) ≤ #{w ∈ nb adj W s v | R v w} ∧
    (#{w ∈ nb adj W s v | R v w} : ℝ) ≤ 1.1 * t ^ 3 * #(nb adj U s v) := by
  have h := c.w.rdeg v hv s hd
  rw [c.n.rr, c.n.rho] at h
  constructor <;> [refine le_trans (le_of_eq ?_) h.1; refine h.2.trans (le_of_eq ?_)] <;> ring

/-- (4.6) with better constants. -/
lemma size {v : V} (hv : v ∈ U \ W) (s : Bool) (hd : τ ≤ #(nb adj U s v)) :
    0.8 * t ^ 3 * #(nb adj U s v) ≤ #(SS adj U W G τ M M₁ v s) ∧
    (#(SS adj U W G τ M M₁ v s) : ℝ) ≤ 3 * t ^ 3 * #(nb adj U s v) := by
  obtain ⟨r1, r2⟩ := c.rdeg hv s hd
  have f := c.few hv s hd
  have e := c.extra hv s hd
  have tp := c.n.pos
  have tl := c.n.le
  have t2 : t ^ 2 ≤ 1 / 10000 := by nlinarith
  have d0 : (0 : ℝ) ≤ #(nb adj U s v) := by positivity
  constructor
  · have h : #{w ∈ nb adj W s v | R v w} ≤
        #(SS adj U W G τ M M₁ v s) + #{w ∈ nb adj W s v | R v w ∧ Cov M₁ v w} := by
      refine (card_le_card fun w hw => ?_).trans (card_union_le _ _)
      obtain ⟨a, b⟩ := mem_filter.1 hw
      by_cases q : Cov M₁ v w
      · exact mem_union_right _ (mem_filter.2 ⟨a, b, q⟩)
      · exact mem_union_left _ (c.mem_SS_of hd a b q)
    have h : (#{w ∈ nb adj W s v | R v w} : ℝ) ≤
        #(SS adj U W G τ M M₁ v s) + #{w ∈ nb adj W s v | R v w ∧ Cov M₁ v w} := by
      exact_mod_cast h
    have a0 : (0 : ℝ) ≤ #{w ∈ nb adj W s v | R v w} := by positivity
    have := mul_le_mul_of_nonneg_right t2 a0
    linarith
  · have h : #(SS adj U W G τ M M₁ v s) ≤ #{w ∈ nb adj W s v | R v w} +
        #{u ∈ nb adj W s v | JJ G R W v u ∧ ¬ Cov M v u} := by
      refine (card_le_card fun w hw => ?_).trans (card_union_le _ _)
      obtain ⟨-, a, g, b, -⟩ := c.mem_SS hw
      by_cases q : R v w
      · exact mem_union_left _ (mem_filter.2 ⟨a, q⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨a, c.jj hv (s6_nb_sub s v a) g q, b⟩)
    have h : (#(SS adj U W G τ M M₁ v s) : ℝ) ≤ #{w ∈ nb adj W s v | R v w} +
        #{u ∈ nb adj W s v | JJ G R W v u ∧ ¬ Cov M v u} := by exact_mod_cast h
    have k : t ^ 9 ≤ t ^ 3 / 2 := by
      have k1 : t ^ 9 ≤ t ^ 4 := pow_le_pow_of_le_one tp.le (by linarith) (by norm_num)
      have k2 := mul_le_mul_of_nonneg_right tl (pow_pos tp 3).le
      have k3 := pow_pos tp 3
      have e4 : t ^ 4 = t * t ^ 3 := by ring
      linarith
    have := mul_le_mul_of_nonneg_right k d0
    have : 0 ≤ t ^ 3 * (#(nb adj U s v) : ℝ) := by positivity
    linarith

lemma hdeg (hz : z ≤ 1 / 1000) {v : V} (hv : v ∈ U \ W) (s : Bool) {w : V} (hw : w ∈ W) :
    (#{w' ∈ SS adj U W G τ M M₁ v s | H w w'} : ℝ) ≤ 0.01 * #(SS adj U W G τ M M₁ v s) := by
  by_cases hd : τ ≤ #(nb adj U s v)
  swap
  · simp [SS, hd]
  have h1 := c.w.rh v hv s w hw hd
  rw [c.n.rr, c.n.rho] at h1
  have h2 := c.extra hv s hd
  have h3 := (c.size hv s hd).1
  have tp := c.n.pos
  have tl := c.n.le
  have h : #{w' ∈ SS adj U W G τ M M₁ v s | H w w'} ≤ #{w' ∈ nb adj W s v | R v w' ∧ H w w'} +
      #{u ∈ nb adj W s v | JJ G R W v u ∧ ¬ Cov M v u} := by
    refine (card_le_card fun w' hw' => ?_).trans (card_union_le _ _)
    obtain ⟨hw', hh⟩ := mem_filter.1 hw'
    obtain ⟨-, a, g, b, -⟩ := c.mem_SS hw'
    by_cases q : R v w'
    · exact mem_union_left _ (mem_filter.2 ⟨a, q, hh⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨a, c.jj hv (s6_nb_sub s v a) g q, b⟩)
  have h : (#{w' ∈ SS adj U W G τ M M₁ v s | H w w'} : ℝ) ≤
      #{w' ∈ nb adj W s v | R v w' ∧ H w w'} +
      #{u ∈ nb adj W s v | JJ G R W v u ∧ ¬ Cov M v u} := by exact_mod_cast h
  have d0 : 0 ≤ t ^ 3 * (#(nb adj U s v) : ℝ) := by positivity
  have k : t ^ 6 ≤ 1 / 1000 := by
    calc t ^ 6 ≤ (1 / 100) ^ 6 := pow_le_pow_left₀ tp.le tl 6
      _ ≤ _ := by norm_num
  have k1 := mul_le_mul_of_nonneg_right k d0
  have k2 := mul_le_mul_of_nonneg_right hz d0
  have e1 : 2 * t ^ 2 * t * z * (#(nb adj U s v) : ℝ) = 2 * (z * (t ^ 3 * #(nb adj U s v))) := by
    ring
  have e2 : 2 * t ^ 9 * (#(nb adj U s v) : ℝ) = 2 * (t ^ 6 * (t ^ 3 * #(nb adj U s v))) := by ring
  rw [e1] at h1
  rw [e2] at h2
  linarith

/-- The number of `v` of one dyadic class whose star contains `w` and `w'`. -/
lemma count {w w' : V} (hw : w ∈ W) (hw' : w' ∈ W) (n : w ≠ w') (s : Bool) (j : ℕ) :
    (#{v ∈ U \ W | (2 ^ j ≤ #(nb adj U s v) ∧ #(nb adj U s v) < 2 ^ (j + 1)) ∧
      w ∈ SS adj U W G τ M M₁ v s ∧ w' ∈ SS adj U W G τ M M₁ v s} : ℝ) ≤ 25 * t ^ 4 * 2 ^ j := by
  have tp := c.n.pos
  have tl := c.n.le
  set A := {v ∈ U \ W | (2 ^ j ≤ #(nb adj U s v) ∧ #(nb adj U s v) < 2 ^ (j + 1)) ∧
      w ∈ SS adj U W G τ M M₁ v s ∧ w' ∈ SS adj U W G τ M M₁ v s} with hA
  rcases A.eq_empty_or_nonempty with h0 | ⟨v₀, h0⟩
  · rw [h0]; simp; positivity
  have hτ : τ ≤ 2 * 2 ^ j := by
    obtain ⟨-, ⟨-, a⟩, b, -⟩ := mem_filter.1 h0
    have a : (#(nb adj U s v₀) : ℝ) < 2 ^ (j + 1) := by exact_mod_cast a
    rw [pow_succ] at a
    linarith [(c.mem_SS b).1]
  set D := {u ∈ U \ W | 2 ^ j ≤ #(nb adj U s u) ∧ #(nb adj U s u) < 2 ^ (j + 1)} with hD
  have hDc : (#D : ℝ) ≤ 5 * 2 ^ j := by
    have a : #D ≤ 2 * 2 ^ (j + 1) + 1 := by
      cases s
      · refine (card_le_card fun u hu => ?_).trans (small_in c.tour U (2 ^ (j + 1)))
        obtain ⟨a, -, b⟩ := mem_filter.1 hu
        exact mem_filter.2 ⟨(mem_sdiff.1 a).1, b.le⟩
      · refine (card_le_card fun u hu => ?_).trans (small_out c.tour U (2 ^ (j + 1)))
        obtain ⟨a, -, b⟩ := mem_filter.1 hu
        exact mem_filter.2 ⟨(mem_sdiff.1 a).1, b.le⟩
    have b : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have : #D ≤ 5 * 2 ^ j := by rw [pow_succ] at a; omega
    exact_mod_cast this
  have h1 := c.w.rco w hw w' hw' n s j
  rw [c.n.rr] at h1
  have dg : ∀ y ∈ W, (#{u ∈ U \ W | (2 ^ j ≤ #(nb adj U s u) ∧ #(nb adj U s u) < 2 ^ (j + 1)) ∧
        JJ G R W y u ∧ ¬ Cov M y u} : ℝ) ≤ 7 * t ^ 9 * 2 ^ j := by
    intro y hy
    have h := c.m.dag3 y (c.w.sub hy) s j
    rw [c.n.nine] at h
    have p : 0 < t ^ 9 := by positivity
    have h3 := c.k_le
    have h4 := mul_le_mul_of_nonneg_left hτ p.le
    have h5 := mul_le_mul_of_nonneg_left hDc p.le
    linarith
  have h2 := dg w hw
  have h3 := dg w' hw'
  have hc : #A ≤ #{v ∈ U \ W | 2 ^ j ≤ #(nb adj U s v) ∧ #(nb adj U s v) < 2 ^ (j + 1) ∧
        R v w ∧ R v w'} +
      #{u ∈ U \ W | (2 ^ j ≤ #(nb adj U s u) ∧ #(nb adj U s u) < 2 ^ (j + 1)) ∧
        JJ G R W w u ∧ ¬ Cov M w u} +
      #{u ∈ U \ W | (2 ^ j ≤ #(nb adj U s u) ∧ #(nb adj U s u) < 2 ^ (j + 1)) ∧
        JJ G R W w' u ∧ ¬ Cov M w' u} := by
    refine (card_le_card fun v hv => ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    obtain ⟨a, d, b, b'⟩ := mem_filter.1 hv
    obtain ⟨-, -, g, k, -⟩ := c.mem_SS b
    obtain ⟨-, -, g', k', -⟩ := c.mem_SS b'
    by_cases q : R v w
    · by_cases q' : R v w'
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨a, d.1, d.2, q, q'⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨a, d, c.jj' a hw' g' q', fun h => k' h.symm⟩)
    · exact mem_union_left _ (mem_union_right _
        (mem_filter.2 ⟨a, d, c.jj' a hw g q, fun h => k h.symm⟩))
  have hc : (#A : ℝ) ≤ _ := Nat.cast_le.2 hc
  push_cast at hc
  have p4 : 0 < t ^ 4 := by positivity
  have h6 := c.n.two
  have h7 := mul_le_mul_of_nonneg_left (c.tau.1.trans hτ) p4.le
  have h8 : t ^ 9 * 2 ^ j ≤ t ^ 4 * 2 ^ j :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one tp.le (by linarith) (by norm_num))
      (by positivity)
  have e : 10 * (t ^ 2) ^ 2 * (2 : ℝ) ^ j = 10 * (t ^ 4 * 2 ^ j) := by ring
  rw [e] at h1
  linarith

/-- One sign in the overlap sum. -/
lemma ovl1 {w w' : V} (hw : w ∈ W) (hw' : w' ∈ W) (n : w ≠ w') (s : Bool) :
    ∑ v ∈ U \ W, (if w ∈ SS adj U W G τ M M₁ v s ∧ w' ∈ SS adj U W G τ M M₁ v s then
      1 / (#(SS adj U W G τ M M₁ v s) : ℝ) else 0) ≤
      ((Nat.log 2 #U + 1 : ℕ) : ℝ) * (75 * t) := by
  have tp := c.n.pos
  set P : ℕ → V → Prop := fun j v =>
    (2 ^ j ≤ #(nb adj U s v) ∧ #(nb adj U s v) < 2 ^ (j + 1)) ∧
      w ∈ SS adj U W G τ M M₁ v s ∧ w' ∈ SS adj U W G τ M M₁ v s with hP
  have f0 : ∀ j v, (0 : ℝ) ≤ if P j v then 3 / (t ^ 3 * 2 ^ j) else 0 := by
    intro j v; split_ifs <;> positivity
  calc _ ≤ ∑ v ∈ U \ W, ∑ j ∈ range (Nat.log 2 #U + 1),
        (if P j v then 3 / (t ^ 3 * 2 ^ j) else 0) := by
        refine sum_le_sum fun v hv => ?_
        split_ifs with h
        swap
        · exact sum_nonneg fun j _ => f0 j v
        obtain ⟨hd, a, -⟩ := c.mem_SS h.1
        have d0 : #(nb adj U s v) ≠ 0 :=
          (card_pos.2 ⟨w, nb_mono c.w.sub s v a⟩).ne'
        have p1 := Nat.pow_log_le_self 2 d0
        have p2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) #(nb adj U s v)
        have hj : Nat.log 2 #(nb adj U s v) ∈ range (Nat.log 2 #U + 1) :=
          mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right (card_le_card (s6_nb_sub s v))))
        refine le_trans ?_ (single_le_sum (fun j _ => f0 j v) hj)
        rw [if_pos ⟨⟨p1, p2⟩, h⟩]
        have p1 : (2 : ℝ) ^ Nat.log 2 #(nb adj U s v) ≤ #(nb adj U s v) := by exact_mod_cast p1
        have h1 := (c.size hv s hd).1
        have p3 : 0 < t ^ 3 := by positivity
        have h2 := mul_le_mul_of_nonneg_left p1 p3.le
        have h3 : 0 < t ^ 3 * (2 : ℝ) ^ Nat.log 2 #(nb adj U s v) := by positivity
        rw [div_le_div_iff₀ (by linarith) h3]
        linarith
    _ = ∑ j ∈ range (Nat.log 2 #U + 1), (#{v ∈ U \ W | P j v} : ℝ) * (3 / (t ^ 3 * 2 ^ j)) := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ _j ∈ range (Nat.log 2 #U + 1), 75 * t := by
        refine sum_le_sum fun j _ => ?_
        refine (mul_le_mul_of_nonneg_right (c.count hw hw' n s j) (by positivity)).trans
          (le_of_eq ?_)
        field_simp; norm_num
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

lemma cross {v : V} (hv : v ∈ U \ W) (hc : CrossV adj U ε v) :
    (ε ^ 2 / 16) ^ 2 / 200 * (rho #U * rr #U * #U) ^ 2 ≤
      #{p ∈ SS adj U W G τ M M₁ v false ×ˢ SS adj U W G τ M M₁ v true |
        adj p.1 p.2 ∧ ¬ H p.1 p.2} := by
  obtain ⟨c1, c2, c3⟩ := hc
  have h := c.w.cr v hv c1 c2 c3
  have hτ := c.tau.2.trans c.n.tau
  have key : ∀ s, τ ≤ #(nb adj U s v) := by
    intro s; cases s
    · exact hτ.trans c2
    · exact hτ.trans c1
  have tp := c.n.pos
  have up : ∀ s, (#{w ∈ nb adj W s v | R v w} : ℝ) ≤ 1.1 * t ^ 3 * #U := fun s =>
    (c.rdeg hv s (key s)).2.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast card_le_card (s6_nb_sub s v)) (by positivity))
  have fw : ∀ s, (#{w ∈ nb adj W s v | R v w ∧ Cov M₁ v w} : ℝ) ≤ t ^ 2 * (1.1 * t ^ 3 * #U) :=
    fun s => (c.few hv s (key s)).trans (mul_le_mul_of_nonneg_left (up s) (by positivity))
  have hs : #{p ∈ nb adj W false v ×ˢ nb adj W true v |
        adj p.1 p.2 ∧ R v p.1 ∧ R v p.2 ∧ ¬ H p.1 p.2} ≤
      #{p ∈ SS adj U W G τ M M₁ v false ×ˢ SS adj U W G τ M M₁ v true |
        adj p.1 p.2 ∧ ¬ H p.1 p.2} +
      #({w ∈ nb adj W false v | R v w ∧ Cov M₁ v w} ×ˢ {w ∈ nb adj W true v | R v w}) +
      #({w ∈ nb adj W false v | R v w} ×ˢ {w ∈ nb adj W true v | R v w ∧ Cov M₁ v w}) := by
    refine (card_le_card fun p hp => ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    obtain ⟨a, b, r1, r2, b'⟩ := mem_filter.1 hp
    obtain ⟨a1, a2⟩ := mem_product.1 a
    by_cases q : Cov M₁ v p.1
    · exact mem_union_left _ (mem_union_right _
        (mem_product.2 ⟨mem_filter.2 ⟨a1, r1, q⟩, mem_filter.2 ⟨a2, r2⟩⟩))
    by_cases q' : Cov M₁ v p.2
    · exact mem_union_right _
        (mem_product.2 ⟨mem_filter.2 ⟨a1, r1⟩, mem_filter.2 ⟨a2, r2, q'⟩⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_product.2
        ⟨c.mem_SS_of (key _) a1 r1 q, c.mem_SS_of (key _) a2 r2 q'⟩, b, b'⟩))
  have hs := (Nat.cast_le (α := ℝ)).2 hs
  rw [Nat.cast_add, Nat.cast_add, card_product, card_product, Nat.cast_mul, Nat.cast_mul] at hs
  have m1 := mul_le_mul (fw false) (up true) (by positivity) (by positivity)
  have m2 := mul_le_mul (up false) (fw true) (by positivity) (by positivity)
  rw [c.n.rr, c.n.rho] at h ⊢
  have q := mul_le_mul_of_nonneg_right c.n.cr (sq_nonneg (t * t ^ 2 * (#U : ℝ)))
  have e : t ^ 2 * (1.1 * t ^ 3 * #U) * (1.1 * t ^ 3 * #U) +
      1.1 * t ^ 3 * #U * (t ^ 2 * (1.1 * t ^ 3 * #U)) =
      2.42 * t ^ 2 * (t * t ^ 2 * (#U : ℝ)) ^ 2 := by ring
  have h9 := h.trans hs
  linarith

end S6Ctx

/-- Step 6. -/
theorem step6 : Step6Stmt := by
  intro C ε z _ hε _ _ hz
  obtain ⟨m₀, hm⟩ := s6_num C ε hε
  refine ⟨m₀, fun V adj H G R U W x τ δ' k₀ M M₁ hT hU hτ hG hW hM hM₁ => ?_⟩
  obtain ⟨t, ht⟩ := hm _ hU
  have c : S6Ctx adj H G R U W x τ z ε δ' C t k₀ M M₁ := ⟨hT, hτ, hG, hW, hM, hM₁, ht⟩
  refine ⟨fun v hv s hd => ?_, fun w hw w' hw' n => ?_, fun v hv s w hw => c.hdeg hz hv s hw,
    fun v hv h => c.cross hv h⟩
  · obtain ⟨a, b⟩ := c.size hv s hd
    have p : 0 ≤ t ^ 3 * (#(nb adj U s v) : ℝ) := by have := ht.pos; positivity
    rw [ht.rr, ht.rho]
    constructor <;> nlinarith
  · rw [sum_comm, Fintype.sum_bool]
    have h1 := c.ovl1 hw hw' n true
    have h2 := c.ovl1 hw hw' n false
    have h3 := ht.log
    linarith

end LargeN
