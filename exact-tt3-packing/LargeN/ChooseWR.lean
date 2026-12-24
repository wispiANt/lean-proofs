module

public import LargeN.ChooseR

@[expose] public section

/-! # Step 3, all properties of `W` and `R` -/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type} {adj H G : V → V → Prop} {U W : Finset V} {x : Finset V → ℝ}
  {τ z e : ℝ} {k₀ : ℕ}

/-- The out-neighbours `w'` of `v` that can close a cross triple with `w`. -/
def wrT (adj H G : V → V → Prop) (U : Finset V) (v w : V) : Finset V :=
  {y ∈ nb adj U true v | G v y ∧ adj w y ∧ ¬ H w y}

/-- The in-neighbours of `v` with many partners. -/
def wrGood (adj H G : V → V → Prop) (U : Finset V) (e : ℝ) (v : V) : Finset V :=
  {w ∈ nb adj U false v | G v w ∧ e * #U / 4 ≤ #(wrT adj H G U v w)}

lemma mem_wrT {v w y : V} : y ∈ wrT adj H G U v w ↔
    y ∈ nb adj U true v ∧ G v y ∧ adj w y ∧ ¬ H w y := mem_filter

lemma mem_wrGood {v w : V} : w ∈ wrGood adj H G U e v ↔
    w ∈ nb adj U false v ∧ G v w ∧ e * #U / 4 ≤ #(wrT adj H G U v w) := mem_filter

/-- Few vertices of a star are not joined to `v` by `G`. -/
lemma wr_nonG (hI : Inv adj U H z τ k₀) (hG : GOK U H G k₀) {u v : V} (hu : u ∈ U) (hv : v ∈ U)
    (s : Bool) : (#{w ∈ nb adj U s u | ¬ G v w} : ℝ) ≤ z * max (#(nb adj U s u) : ℝ) τ + 2 := by
  have h1 := hI.h1 u hu v hv s
  have h2 := hG.mat v hv
  have h3 : #{w ∈ nb adj U s u | ¬ G v w} ≤ #{w ∈ nb adj U s u | H v w} +
      #{u ∈ U | u ≠ v ∧ ¬ H v u ∧ ¬ G v u} + 1 := by
    rw [← card_singleton v]
    refine (card_le_card fun w hw => ?_).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rw [mem_filter] at hw
    have := nb_sub _ _ _ _ hw.1
    simp only [mem_union, mem_filter, mem_singleton]; tauto
  have h4 : (#{w ∈ nb adj U s u | ¬ G v w} : ℝ) ≤ #{w ∈ nb adj U s u | H v w} + 1 + 1 := by
    exact_mod_cast h3.trans (by omega)
  linarith

/-- A vertex with many cross pairs has many good in-neighbours. -/
lemma wr_good (hI : Inv adj U H z τ k₀) (hG : GOK U H G k₀) (hz : 0 < z) (hze : z ≤ e / 60)
    (hτ : τ ≤ #U) (hm : 1000 ≤ e * #U) {v : V} (hv : v ∈ U)
    (hc : e * #U ^ 2 ≤ #{p ∈ nb adj U false v ×ˢ nb adj U true v | adj p.1 p.2}) :
    e * #U / 2 ≤ #(wrGood adj H G U e v) := by
  have he : 0 < e := by linarith
  have hU : (0 : ℝ) < #U := by exact_mod_cast card_pos.2 ⟨v, hv⟩
  have nbU : ∀ s u, (#(nb adj U s u) : ℝ) ≤ #U := fun s u => by
    exact_mod_cast card_le_card (nb_sub adj U s u)
  have mx : ∀ s u, z * max (#(nb adj U s u) : ℝ) τ ≤ z * #U := fun s u => by
    gcongr; exact max_le (nbU s u) hτ
  have hs : (#{p ∈ nb adj U false v ×ˢ nb adj U true v | adj p.1 p.2} : ℝ) =
      ∑ w ∈ nb adj U false v, (#{y ∈ nb adj U true v | adj w y} : ℝ) := by
    rw [card_filter, sum_product]; push_cast
    exact sum_congr rfl fun w _ => by rw [card_filter]; push_cast; rfl
  have hb : ∀ w ∈ nb adj U false v, (#{y ∈ nb adj U true v | adj w y} : ℝ) ≤
      #U * (if G v w ∧ e * #U / 4 ≤ #(wrT adj H G U v w) then 1 else 0) +
        #U * (if ¬ G v w then 1 else 0) + (e * #U / 4 + 2 * (z * #U) + 2) := by
    intro w hw
    have t0 : (#{y ∈ nb adj U true v | adj w y} : ℝ) ≤ #U :=
      le_trans (by exact_mod_cast card_filter_le _ _) (nbU true v)
    have p0 : 0 ≤ e * #U / 4 + 2 * (z * #U) + 2 := by positivity
    by_cases g : G v w
    · by_cases t : e * #U / 4 ≤ #(wrT adj H G U v w)
      · simp only [g, t, and_self, if_true, not_true_eq_false, if_false]; linarith
      · have a : #{y ∈ nb adj U true v | adj w y} ≤ #(wrT adj H G U v w) +
            #{y ∈ nb adj U true v | ¬ G v y} + #{y ∈ nb adj U true v | H w y} := by
          refine (card_le_card fun y hy => ?_).trans ((card_union_le _ _).trans
            (Nat.add_le_add_right (card_union_le _ _) _))
          simp only [wrT, mem_union, mem_filter] at hy ⊢; tauto
        have a' : (#{y ∈ nb adj U true v | adj w y} : ℝ) ≤ #(wrT adj H G U v w) +
            #{y ∈ nb adj U true v | ¬ G v y} + #{y ∈ nb adj U true v | H w y} := by
          exact_mod_cast a
        have b := wr_nonG hI hG hv hv true
        have c := hI.h1 v hv w (nb_sub _ _ _ _ hw) true
        have := mx true v
        simp only [g, t, and_false, if_false, not_true_eq_false]; linarith
    · simp only [g, false_and, if_false, not_false_eq_true, if_true]; linarith
  have h1 := sum_le_sum hb
  rw [← hs, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_boole, sum_boole, sum_const,
    nsmul_eq_mul] at h1
  have h2 := wr_nonG hI hG hv hv false
  have h3 := mx false v
  have h4 := nbU false v
  have h5 : (#(nb adj U false v) : ℝ) * (e * #U / 4 + 2 * (z * #U) + 2) ≤
      #U * (e * #U / 4 + 2 * (z * #U) + 2) := by gcongr
  have h6 : (#U : ℝ) * (e * #U) ≤ #U * (#(wrGood adj H G U e v) + (z * #U + 2) +
      (e * #U / 4 + 2 * (z * #U) + 2)) := by
    have : (#U : ℝ) * #{w ∈ nb adj U false v | ¬ G v w} ≤ #U * (z * #U + 2) := by
      gcongr; linarith
    unfold wrGood; nlinarith
  have h7 := le_of_mul_le_mul_left h6 hU
  have h8 : z * #U ≤ e / 60 * #U := by gcongr
  linarith

/-- The count of cross pairs from the two size bounds. -/
lemma wr_cross {R : V → V → Prop} {v : V} {a b : ℝ} (hb : 0 ≤ b) (hWU : W ⊆ U)
    (h1 : a ≤ #{y ∈ wrGood adj H G U e v ∩ W | R v y})
    (h2 : ∀ w ∈ wrGood adj H G U e v, b ≤ #{y ∈ wrT adj H G U v w ∩ W | R v y}) :
    a * b ≤ #{p ∈ nb adj W false v ×ˢ nb adj W true v |
      adj p.1 p.2 ∧ R v p.1 ∧ R v p.2 ∧ ¬ H p.1 p.2} := by
  have hs : #(({y ∈ wrGood adj H G U e v ∩ W | R v y}).sigma
      fun w => {y ∈ wrT adj H G U v w ∩ W | R v y}) ≤
      #{p ∈ nb adj W false v ×ˢ nb adj W true v |
        adj p.1 p.2 ∧ R v p.1 ∧ R v p.2 ∧ ¬ H p.1 p.2} := by
    refine card_le_card_of_injOn (fun p => (p.1, p.2)) ?_ ?_
    · rintro ⟨w, y⟩ h
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_inter, mem_wrT, mem_wrGood] at h
      simp only [mem_coe, mem_filter, mem_product, ← nb_inter hWU, mem_inter]
      tauto
    · rintro ⟨w, y⟩ _ ⟨w', y'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
  rw [card_sigma] at hs
  calc a * b ≤ #{y ∈ wrGood adj H G U e v ∩ W | R v y} * b := by gcongr
    _ = ∑ w ∈ {y ∈ wrGood adj H G U e v ∩ W | R v y}, b := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ {y ∈ wrGood adj H G U e v ∩ W | R v y}, (#{y ∈ wrT adj H G U v w ∩ W | R v y} : ℝ) :=
        sum_le_sum fun w hw => h2 w (mem_inter.1 (mem_filter.1 hw).1).1
    _ ≤ _ := by exact_mod_cast hs

/-- At most `4 · 2 ^ j` vertices are in the class `j`. -/
lemma wr_dyad (ht : IsTour adj) (s : Bool) (j : ℕ) (w w' : V) :
    #{v ∈ U \ W | wrD adj U s j v ∧ G v w ∧ G v w'} ≤ 4 * 2 ^ j := by
  have p : 0 < 2 ^ j := by positivity
  have e : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have a : #{v ∈ U | #(nb adj U s v) ≤ 2 ^ (j + 1) - 1} ≤ 2 * (2 ^ (j + 1) - 1) + 1 := by
    cases s
    · simpa [nb] using small_in ht U (2 ^ (j + 1) - 1)
    · simpa [nb] using small_out ht U (2 ^ (j + 1) - 1)
  refine (card_le_card fun v hv => ?_).trans (a.trans (by omega))
  rw [mem_filter, mem_sdiff] at hv
  have := hv.2.1.2
  exact mem_filter.2 ⟨hv.1.1, by omega⟩

/-- The sets used in the choice of `W`. -/
def wrFW (adj H G : V → V → Prop) (U : Finset V) (e : ℝ) (i : Fin 6) (s : Bool) (u v w : V) :
    Finset V :=
  match i with
  | 0 => nb adj U s u
  | 1 => U
  | 2 => {y ∈ nb adj U s u | H v y}
  | 3 => {y ∈ nb adj U s u | G v y ∧ G w y}
  | 4 => {y ∈ nb adj U s u | G u y ∧ H w y}
  | 5 => if s then wrT adj H G U u w else wrGood adj H G U e u

/-- The sets used in the choice of `R`. -/
def wrFR (adj H G : V → V → Prop) (U W : Finset V) (e : ℝ) (i : Fin 4) (s : Bool) (v w : V) :
    Finset V :=
  match i with
  | 0 => {y ∈ nb adj U s v | G v y ∧ G v y} ∩ W
  | 1 => {y ∈ nb adj U s v | G v y ∧ H w y} ∩ W
  | 2 => wrT adj H G U v w ∩ W
  | 3 => wrGood adj H G U e v ∩ W

lemma wrFW_sub (i : Fin 6) (s : Bool) (u v w : V) : wrFW adj H G U e i s u v w ⊆ U := by
  fin_cases i <;> simp only [wrFW, wrT, wrGood]
  · exact nb_sub _ _ _ _
  · exact subset_rfl
  · exact (filter_subset _ _).trans (nb_sub _ _ _ _)
  · exact (filter_subset _ _).trans (nb_sub _ _ _ _)
  · exact (filter_subset _ _).trans (nb_sub _ _ _ _)
  · split_ifs <;> exact (filter_subset _ _).trans (nb_sub _ _ _ _)

lemma wrFR_sub (i : Fin 4) (s : Bool) (v w : V) :
    wrFR adj H G U W e i s v w ⊆ {y ∈ W | G v y} := by
  intro y hy
  fin_cases i <;> simp only [wrFR, mem_wrT, mem_wrGood, mem_inter, mem_filter] at hy ⊢ <;> tauto

/-- Combination of two bounds on sums of weights. -/
lemma wr_two {A S L p q κ : ℝ} (h1 : |A - q * S| ≤ κ) (h2 : |S - p * L| ≤ κ) (h0 : 0 ≤ q)
    (hq : q ≤ 1) : |A - p * q * L| ≤ 2 * κ := by
  have e : A - p * q * L = (A - q * S) + q * (S - p * L) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg h0]
  nlinarith [abs_nonneg (S - p * L)]

/-- The upper bound for one dyadic class. -/
lemma wr_rco {c n q η t y : ℝ} (h : c - q * n ≤ η * q * max n t) (hn : n ≤ 4 * y) (q0 : 0 ≤ q)
    (q1 : q ≤ 1) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 100) (t0 : 0 ≤ t) (y0 : 0 ≤ y) :
    c ≤ 10 * q * y + t := by
  have a : max n t ≤ 4 * y + t := max_le (by linarith) (by linarith)
  have b : η * q * max n t ≤ 1 / 100 * q * (4 * y + t) := by gcongr
  have d : q * n ≤ q * (4 * y) := by gcongr
  have f : q * t ≤ 1 * t := by gcongr
  have g : 0 ≤ q * y := by positivity
  linarith

/-- The count of cross pairs in `R`. -/
lemma wr_cr {R : V → V → Prop} {v : V} {ρ r t : ℝ} (he : 0 ≤ e) (p0 : 0 ≤ ρ) (p1 : ρ ≤ 1)
    (r0 : 0 ≤ r) (hWU : W ⊆ U) (t0 : 0 ≤ t) (te : t ≤ ρ * (e * #U / 8))
    (g1 : e * #U / 2 ≤ #(wrGood adj H G U e v))
    (a1 : t ≤ (#(wrGood adj H G U e v) : ℝ) →
      0.99 * (ρ * (#(wrGood adj H G U e v) : ℝ)) ≤ #(wrGood adj H G U e v ∩ W))
    (a2 : t ≤ (#(wrGood adj H G U e v ∩ W) : ℝ) → 0.99 * (r * (#(wrGood adj H G U e v ∩ W) : ℝ)) ≤
      #{y ∈ wrGood adj H G U e v ∩ W | R v y})
    (a3 : ∀ w ∈ U, t ≤ (#(wrT adj H G U v w) : ℝ) →
      0.99 * (ρ * (#(wrT adj H G U v w) : ℝ)) ≤ #(wrT adj H G U v w ∩ W))
    (a4 : ∀ w ∈ U, t ≤ (#(wrT adj H G U v w ∩ W) : ℝ) →
      0.99 * (r * (#(wrT adj H G U v w ∩ W) : ℝ)) ≤ #{y ∈ wrT adj H G U v w ∩ W | R v y}) :
    e ^ 2 / 100 * (ρ * r * #U) ^ 2 ≤
      #{p ∈ nb adj W false v ×ˢ nb adj W true v |
        adj p.1 p.2 ∧ R v p.1 ∧ R v p.2 ∧ ¬ H p.1 p.2} := by
  have q0 : 0 ≤ ρ * (e * #U) := by positivity
  have q1 : 0 ≤ r * (ρ * (e * #U)) := by positivity
  have q2 : ρ * (e * #U) ≤ e * #U := mul_le_of_le_one_left (by positivity) p1
  have g2 := a1 (by linarith)
  have g3 := mul_le_mul_of_nonneg_left g1 p0
  have g4 : 0.495 * (ρ * (e * #U)) ≤ #(wrGood adj H G U e v ∩ W) := by linarith
  have g5 := a2 (by linarith)
  have g6 := mul_le_mul_of_nonneg_left g4 r0
  have k := wr_cross (a := 0.49 * (r * (ρ * (e * #U)))) (e := e)
    (b := 0.24 * (r * (ρ * (e * #U)))) (R := R) (adj := adj) (H := H) (G := G) (v := v) (by positivity) hWU (by linarith)
    (fun w hw => by
      obtain ⟨wn, -, h1⟩ := mem_wrGood.1 hw
      have wU := nb_sub _ _ _ _ wn
      have h2 := a3 w wU (by linarith)
      have h3 := mul_le_mul_of_nonneg_left h1 p0
      have h4 : 0.247 * (ρ * (e * #U)) ≤ #(wrT adj H G U v w ∩ W) := by linarith
      have h5 := a4 w wU (by linarith)
      have h6 := mul_le_mul_of_nonneg_left h4 r0
      linarith)
  refine le_trans ?_ k
  have : 0 ≤ (r * (ρ * (e * #U))) ^ 2 := sq_nonneg _
  linarith

set_option maxHeartbeats 1200000 in
theorem chooseWR (hS : SampleStmt) (hC : ConcStmt) : WRStmt := by
  intro δ hδ hδ1
  obtain ⟨δ', d0, d1, hS⟩ := hS δ hδ hδ1
  obtain ⟨M, hM⟩ := hS (1 / 4) (by norm_num)
  obtain ⟨m₁, c1, c2⟩ := wr_c1 hC
  refine ⟨δ', d0, d1, fun ε z B k₀ hε hε1 hz hzε => ?_⟩
  obtain ⟨e, he⟩ : ∃ e, e = ε ^ 2 / 16 := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have hze : z ≤ e / 60 := by rw [he]; linarith [sq_nonneg ε]
  have he1 : e ≤ 1 / 1000 := by rw [he]; nlinarith
  obtain ⟨m₂, hm₂⟩ := wr_ev (min z (e / 8)) (max 1000 M) (lt_min hz (by positivity))
  refine ⟨max m₁ (max m₂ 3), fun V adj H G U x τ ht hm hτ hI hfar hG hx => ?_⟩
  obtain ⟨hm1, hm'⟩ := max_le_iff.1 hm
  obtain ⟨hm2, hm3⟩ := max_le_iff.1 hm'
  obtain ⟨η1, t1, t2⟩ := hm₂ _ hm2
  obtain ⟨p0, p1, r0, r1, -⟩ := wr_rho (m := #U) (by omega)
  have hU1 : (1 : ℝ) ≤ #U := by exact_mod_cast (by omega : 1 ≤ #U)
  have η0 : 0 ≤ (#U : ℝ) ^ (-(1 / 10) : ℝ) := by positivity
  have t3 : (#U : ℝ) ^ (2 / 5 : ℝ) ≤ min z (e / 8) * rho #U * τ := t2.trans (by
    have := hτ.1; have : 0 < min z (e / 8) := lt_min hz (by positivity)
    gcongr)
  have τU : τ ≤ #U := hτ.2.trans (by
    calc _ ≤ (#U : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num)
      _ = _ := Real.rpow_one _)
  have τ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ.1
  obtain ⟨t, ht'⟩ : ∃ t, t = (#U : ℝ) ^ (2 / 5 : ℝ) := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = (#U : ℝ) ^ (-(1 / 10) : ℝ) := ⟨_, rfl⟩
  have tz : t ≤ rho #U * (z * τ) := by
    rw [ht']; refine t3.trans ?_
    calc _ ≤ z * rho #U * τ := by gcongr; exact min_le_left _ _
      _ = _ := by ring
  have te : t ≤ rho #U * (e * #U / 8) := by
    rw [ht']; refine t3.trans ?_
    calc _ ≤ e / 8 * rho #U * #U := by gcongr; exact min_le_right _ _
      _ = _ := by ring
  have ta : 1000 ≤ t ∧ M ≤ t := by rw [ht']; exact max_le_iff.1 t1
  have tzτ : t ≤ z * τ := tz.trans (mul_le_of_le_one_left (by positivity) p1)
  have teU : t ≤ e * #U / 8 := te.trans (mul_le_of_le_one_left (by positivity) p1)
  have hGU : ∀ x y, G x y → x ∈ U ∧ y ∈ U ∧ x ≠ y := fun x y g =>
    ⟨(hG.sub x y g).1, (hG.sub x y g).2.1, (hG.sub x y g).2.2.1⟩
  have hMU : M ≤ rho #U * #U := ta.2.trans (te.trans (by gcongr; nlinarith))
  obtain ⟨W, hWU, wfar, hW, hl⟩ := wr_stageW c1 c2 ht hx hGU hm1 hm3
    (hM V adj U (rho #U) ht p0 p1 hMU hfar) (wrFW adj H G U e) wrFW_sub
  obtain ⟨R, hR, b1, b2, b3, b4, b5⟩ := wr_stageR c1 c2 ht hWU hx hGU hm1 hm3
    (wrFR adj H G U W e) wrFR_sub
  have zτ : z * τ ≤ τ / 1000 := by nlinarith
  have hWd := fun i s u hu v hv w hw =>
    wr_dev (hW i s u hu v hv w hw) p0.le η0 η1 (Nat.cast_nonneg _)
  have hRd := fun i s v hv w hw => wr_dev (b1 i s v hv w hw) r0.le η0 η1 (Nat.cast_nonneg _)
  rw [← ht'] at hW b1 b2 b3 hWd hRd
  have nbU : ∀ s u, (#(nb adj U s u) : ℝ) ≤ #U := fun s u => by
    exact_mod_cast card_le_card (nb_sub adj U s u)
  have sU : ∀ {v}, v ∈ U \ W → v ∈ U := fun h => (mem_sdiff.1 h).1
  -- common neighbourhoods in `G`
  have hGG : ∀ s, ∀ u ∈ U, ∀ v ∈ U, ∀ v' ∈ U, τ ≤ #(nb adj U s u) →
      0.98 * (rho #U * #(nb adj U s u)) ≤
        #({y ∈ nb adj U s u | G v y ∧ G v' y} ∩ W) ∧
      t ≤ #({y ∈ nb adj U s u | G v y ∧ G v' y} ∩ W) := by
    intro s u hu v hv v' hv' hd
    have a := wr_nonG hI hG hu hv s
    have b := wr_nonG hI hG hu hv' s
    rw [max_eq_left hd] at a b
    have c : #(nb adj U s u) ≤ #{y ∈ nb adj U s u | G v y ∧ G v' y} +
        #{y ∈ nb adj U s u | ¬ G v y} + #{y ∈ nb adj U s u | ¬ G v' y} := by
      refine (card_le_card fun y hy => ?_).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
      simp only [mem_union, mem_filter]; tauto
    have c' : (#(nb adj U s u) : ℝ) ≤ #{y ∈ nb adj U s u | G v y ∧ G v' y} +
        #{y ∈ nb adj U s u | ¬ G v y} + #{y ∈ nb adj U s u | ¬ G v' y} := by exact_mod_cast c
    have zd : z * (#(nb adj U s u) : ℝ) ≤ #(nb adj U s u) / 1000 := by
      have := Nat.cast_nonneg (α := ℝ) #(nb adj U s u); nlinarith
    have n1 : 0.99 * (#(nb adj U s u) : ℝ) ≤ #{y ∈ nb adj U s u | G v y ∧ G v' y} := by
      linarith [ta.1]
    have k := (hWd 3 s u hu v hv v' hv').2 (by
      change t ≤ (#{y ∈ nb adj U s u | G v y ∧ G v' y} : ℝ); linarith)
    change 0.99 * (rho #U * (#{y ∈ nb adj U s u | G v y ∧ G v' y} : ℝ)) ≤ _ at k
    have m1 := mul_le_mul_of_nonneg_left n1 p0.le
    have k' : 0.98 * (rho #U * #(nb adj U s u)) ≤
        #({y ∈ nb adj U s u | G v y ∧ G v' y} ∩ W) := by
      refine le_trans ?_ k
      have : 0 ≤ rho #U * #(nb adj U s u) := by positivity
      linarith
    refine ⟨k', le_trans ?_ k'⟩
    have m2 : rho #U * (z * τ) ≤ rho #U * (τ / 1000) := by gcongr
    have m3 : rho #U * τ ≤ rho #U * #(nb adj U s u) := by gcongr
    linarith
  have hsz : rho #U * #U / 2 ≤ #W ∧ (#W : ℝ) ≤ 2 * rho #U * #U := by
    obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < #U)
    have h := hWd 1 true u hu u hu u hu
    have e1 : wrFW adj H G U e 1 true u u u = U := rfl
    rw [e1, inter_eq_right.2 hWU] at h
    have ht : t ≤ #U := by linarith
    have a := h.1 _ le_rfl ht
    have b := h.2 ht
    have : 0 ≤ rho #U * #U := by positivity
    constructor <;> linarith
  have hab : ∀ v ∈ U \ W, ∀ v' ∈ U \ W, v ≠ v' → ∀ u ∈ U, ∀ s, τ ≤ #(nb adj U s u) →
      rho #U * rr #U ^ 2 * #(nb adj U s u) / 3 ≤ #{w ∈ nb adj W s u | R v w ∧ R v' w} := by
    intro v hv v' hv' n u hu s hd
    obtain ⟨h1, h2⟩ := hGG s u hu v (sU hv) v' (sU hv') hd
    rw [filter_inter, nb_inter hWU] at h1 h2
    have k := (wr_dev (b2 s v hv v' hv' n u hu) (by positivity) η0 η1 (Nat.cast_nonneg _)).2 h2
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (rr #U))
    have : 0 ≤ rr #U ^ 2 * (rho #U * #(nb adj U s u)) := by positivity
    linarith
  have hrd : ∀ v ∈ U \ W, ∀ s, τ ≤ #(nb adj U s v) →
      0.9 * rr #U * rho #U * #(nb adj U s v) ≤ #{w ∈ nb adj W s v | R v w} ∧
      (#{w ∈ nb adj W s v | R v w} : ℝ) ≤ 1.1 * rr #U * rho #U * #(nb adj U s v) := by
    intro v hv s hd
    obtain ⟨h1, h2⟩ := hGG s v (sU hv) v (sU hv) v (sU hv) hd
    have k := hRd 0 s v hv v (sU hv)
    change (∀ y, (#({y ∈ nb adj U s v | G v y ∧ G v y} ∩ W) : ℝ) ≤ y → t ≤ y →
      (#{y ∈ {y ∈ nb adj U s v | G v y ∧ G v y} ∩ W | R v y} : ℝ) ≤ 1.01 * (rr #U * y)) ∧
      (t ≤ (#({y ∈ nb adj U s v | G v y ∧ G v y} ∩ W) : ℝ) →
        0.99 * (rr #U * (#({y ∈ nb adj U s v | G v y ∧ G v y} ∩ W) : ℝ)) ≤
          #{y ∈ {y ∈ nb adj U s v | G v y ∧ G v y} ∩ W | R v y}) at k
    have E : {y ∈ {y ∈ nb adj U s v | G v y ∧ G v y} ∩ W | R v y} =
        {w ∈ nb adj W s v | R v w} := by
      ext y; rw [← nb_inter hWU]; simp only [mem_filter, mem_inter]
      have := hR v y; tauto
    rw [E] at k
    have u1 : (#({y ∈ nb adj U s v | G v y ∧ G v y} ∩ W) : ℝ) ≤ 1.01 * (rho #U * #(nb adj U s v)) :=
      (hWd 3 s v (sU hv) v (sU hv) v (sU hv)).1 _
        (by exact_mod_cast card_le_card (filter_subset _ _)) (by linarith)
    have a := k.1 _ u1 (h2.trans u1)
    have b := k.2 h2
    have := mul_le_mul_of_nonneg_left h1 r0.le
    have : 0 ≤ rr #U * (rho #U * #(nb adj U s v)) := by positivity
    constructor <;> linarith
  have hrh : ∀ v ∈ U \ W, ∀ s, ∀ w ∈ W, τ ≤ #(nb adj U s v) →
      (#{w' ∈ nb adj W s v | R v w' ∧ H w w'} : ℝ) ≤
        2 * rr #U * rho #U * z * #(nb adj U s v) := by
    intro v hv s w hw hd
    have h1 : (#{y ∈ nb adj U s v | G v y ∧ H w y} : ℝ) ≤ z * #(nb adj U s v) := by
      have := hI.h1 v (sU hv) w (hWU hw) s
      rw [max_eq_left hd] at this
      refine le_trans ?_ this
      exact_mod_cast card_le_card fun y hy => by
        simp only [mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.2⟩
    have zd : z * τ ≤ z * #(nb adj U s v) := by gcongr
    have u1 := (hWd 4 s v (sU hv) v (sU hv) w (hWU hw)).1 _ h1 (tzτ.trans zd)
    have pz : rho #U * (z * τ) ≤ rho #U * (z * #(nb adj U s v)) := by gcongr
    have p' : 0 ≤ rho #U * (z * #(nb adj U s v)) := by positivity
    have a := (hRd 1 s v hv w (hWU hw)).1 _ u1 (by linarith)
    have E : {y ∈ wrFR adj H G U W e 1 s v w | R v y} =
        {w' ∈ nb adj W s v | R v w' ∧ H w w'} := by
      ext y; rw [← nb_inter hWU]; simp only [wrFR, mem_filter, mem_inter]
      have := hR v y; tauto
    rw [E] at a
    have : 0 ≤ rr #U * (rho #U * (z * #(nb adj U s v))) := by positivity
    linarith
  have hrco : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ∀ (s : Bool) (j : ℕ),
      (#{v ∈ U \ W | 2 ^ j ≤ #(nb adj U s v) ∧ #(nb adj U s v) < 2 ^ (j + 1) ∧ R v w ∧ R v w'} :
        ℝ) ≤ 10 * rr #U ^ 2 * 2 ^ j + (#U : ℝ) ^ (2 / 5 : ℝ) := by
    intro w hw w' hw' n s j
    have E : {v ∈ U \ W | 2 ^ j ≤ #(nb adj U s v) ∧ #(nb adj U s v) < 2 ^ (j + 1) ∧ R v w ∧
        R v w'} = {v ∈ U \ W | wrD adj U s j v ∧ R v w ∧ R v w'} := by
      ext v; rw [mem_filter, mem_filter, wrD]; tauto
    rw [E, ← ht']
    by_cases hj : j < #U
    · have a := (abs_le.1 (b3 s j hj w hw w' hw' n)).2
      have b : (#{v ∈ U \ W | wrD adj U s j v ∧ G v w ∧ G v w'} : ℝ) ≤ 4 * 2 ^ j := by
        exact_mod_cast wr_dyad (U := U) (W := W) (G := G) ht s j w w'
      have t0 : 0 ≤ t := by linarith [ta.1]
      exact wr_rco a b (sq_nonneg _) (pow_le_one₀ r0.le r1) η0 η1 t0 (by positivity)
    · have : {v ∈ U \ W | wrD adj U s j v ∧ R v w ∧ R v w'} = ∅ := by
        refine filter_eq_empty_iff.2 fun v _ h => ?_
        have h1 := h.1.1
        have h2 := card_le_card (nb_sub adj U s v)
        have h3 := Nat.lt_two_pow_self (n := j)
        omega
      rw [this, card_empty]; push_cast
      have : 0 ≤ t := by linarith [ta.1]
      positivity
  have hcr : ∀ v ∈ U \ W, e * #U ^ 2 ≤
      #{p ∈ nb adj U false v ×ˢ nb adj U true v | adj p.1 p.2} →
      e ^ 2 / 100 * (rho #U * rr #U * #U) ^ 2 ≤
      #{p ∈ nb adj W false v ×ˢ nb adj W true v | adj p.1 p.2 ∧ R v p.1 ∧ R v p.2 ∧
        ¬ H p.1 p.2} := fun v hv hc =>
    wr_cr he0.le p0.le p1 r0.le hWU (by linarith [ta.1]) te
      (wr_good hI hG hz hze τU (by linarith [ta.1]) (sU hv) hc)
      (hWd 5 false v (sU hv) v (sU hv) v (sU hv)).2 (hRd 3 false v hv v (sU hv)).2
      (fun w hw => (hWd 5 true v (sU hv) v (sU hv) w hw).2) (fun w hw => (hRd 2 false v hv w hw).2)
  have hWs : ∀ u ∈ U, ∀ v ∈ U, G u v →
      |∑ w ∈ W, x {u, v, w} - rho #U * ldU U x u v| ≤ (#U : ℝ) ^ (-(1 / 20) : ℝ) := by
    intro u hu v hv g
    have a := hl u hu v hv g
    have b := sum_sdiff (f := fun w => x {u, v, w}) hWU
    rw [wr_ld ht hx hu hv (hGU _ _ g).2.2] at b
    rw [← abs_neg] at a
    convert a using 2
    linarith
  refine ⟨W, R, hWU, hsz, wfar, hR, ?_, ?_, hab, hrd, hrco, hrh, ?_, hl, ?_, ?_⟩
  · intro u hu s hd
    have := hW 0 s u hu u hu u hu
    change |(#(nb adj U s u ∩ W) : ℝ) - rho #U * #(nb adj U s u)| ≤
      _ * _ * max (#(nb adj U s u) : ℝ) t at this
    rwa [nb_inter hWU, max_eq_left (by linarith)] at this
  · intro u hu v hv s
    have h1 := hW 2 s u hu v hv v hv
    change |(#({y ∈ nb adj U s u | H v y} ∩ W) : ℝ) - rho #U * #{y ∈ nb adj U s u | H v y}| ≤
      _ * _ * max (#{y ∈ nb adj U s u | H v y} : ℝ) t at h1
    rw [filter_inter, nb_inter hWU] at h1
    have h2 := mul_le_mul_of_nonneg_left (hI.h1 u hu v hv s) p0.le
    have h3 : max (#{y ∈ nb adj U s u | H v y} : ℝ) t ≤ max (#(nb adj U s u) : ℝ) τ :=
      max_le_max (by exact_mod_cast card_filter_le _ _) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg η0 p0.le)
    have h5 := (abs_le.1 h1).2
    linarith
  · intro v hv _ _ hc
    rw [← he] at hc ⊢; exact hcr v hv hc
  · intro u hu v hv g
    exact wr_two (b4 u hu v hv g) (hWs u (sU hu) v (sU hv) g) (sq_nonneg _)
      (pow_le_one₀ (by linarith) (by linarith))
  · intro u hu v hv g
    exact wr_two (b5 u hu v hv g) (hl u (sU hu) v (hWU hv) g) (by linarith) (by linarith)

end LargeN
