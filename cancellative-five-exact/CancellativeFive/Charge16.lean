module

public import CancellativeFive.Light16
public import CancellativeFive.Near
public import CancellativeFive.CostTree

@[expose] public section

/-! Light-vertex charging at 16 points: `lightTriple` summed against `δ_T = 6 − D(T)`, the vertex
expansion, the remainder bounds and `lightCost` exclude `t = 16`. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Incidence

open Finset CancellativeFive.Weighted CancellativeFive.Light

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Finset (Finset V)} {S : Finset V}

/-- The charged triple expression. -/
noncomputable def qT (u : V → ℝ) (T : Finset V) : ℝ :=
  fT u T + ∑ i ∈ T, (bR (1 + u i) * gB u (T.erase i)
    + cR (1 + u i) * ∑ j ∈ T.erase i, u j ^ 2)

theorem esym_pair {b c : V} (hbc : b ≠ c) (u : V → ℝ) :
    esym {b, c} 1 u = u b + u c ∧ esym {b, c} 2 u = u b * u c := by
  have n := newton ({b, c} : Finset V) u
  have hb : b ∉ ({c} : Finset V) := by simpa using hbc
  simp only [sum_insert hb, sum_singleton] at n
  exact ⟨n.1, by linarith [n.2.1]⟩

theorem esym_three {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (u : V → ℝ) :
    esym {a, b, c} 1 u = u a + u b + u c ∧
    esym {a, b, c} 2 u = u a * u b + u a * u c + u b * u c ∧
    esym {a, b, c} 3 u = u a * u b * u c := by
  have n := newton ({a, b, c} : Finset V) u
  have ha : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
  have hb : b ∉ ({c} : Finset V) := by simpa using hbc
  simp only [sum_insert ha, sum_insert hb, sum_singleton] at n
  obtain ⟨n1, n2, n3⟩ := n
  refine ⟨by linarith, by linarith, ?_⟩
  linear_combination n3 / 6

theorem qT_eq {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (u : V → ℝ) :
    qT u {a, b, c} = Light.V (1 + u a) (1 + u b) (1 + u c) := by
  have ha : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
  have hb : b ∉ ({c} : Finset V) := by simpa using hbc
  have ea : ({a, b, c} : Finset V).erase a = {b, c} := erase_insert ha
  have eb : ({a, b, c} : Finset V).erase b = {a, c} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; constructor
    · rintro ⟨h1, h2 | h2 | h2⟩ <;> [exact Or.inl h2; exact absurd h2 h1; exact Or.inr h2]
    · rintro (h | h) <;> subst h <;> [exact ⟨hab, Or.inl rfl⟩; exact ⟨Ne.symm hbc, Or.inr (Or.inr rfl)⟩]
  have ec : ({a, b, c} : Finset V).erase c = {a, b} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]; constructor
    · rintro ⟨h1, h2 | h2 | h2⟩ <;> [exact Or.inl h2; exact Or.inr h2; exact absurd h2 h1]
    · rintro (h | h) <;> subst h <;> [exact ⟨hac, Or.inl rfl⟩; exact ⟨hbc, Or.inr (Or.inl rfl)⟩]
  have hc' : a ∉ ({c} : Finset V) := by simpa using hac
  have hb' : a ∉ ({b} : Finset V) := by simpa using hab
  obtain ⟨t1, t2, t3⟩ := esym_three hab hac hbc u
  obtain ⟨p1, p2⟩ := esym_pair hbc u
  obtain ⟨q1, q2⟩ := esym_pair hac u
  obtain ⟨r1, r2⟩ := esym_pair hab u
  unfold qT fT gB
  rw [sum_insert ha, sum_insert hb, sum_singleton, ea, eb, ec, t1, t2, t3, p1, p2, q1, q2, r1, r2]
  simp only [sum_insert hc', sum_insert hb', sum_insert hb, sum_singleton]
  unfold Light.V Wf
  ring

theorem g_nonneg {y : ℝ} (hy : y ≤ 8) : 0 ≤ g y := by
  unfold g; nlinarith [sq_nonneg (y - 1)]

/-- Each triple carries a nonnegative charged expression (`lightTriple`). -/
theorem qT_nonneg {u : V → ℝ} (hy : ∀ i ∈ S, 1 + u i ∈ Set.Icc (0 : ℝ) (13 / 5))
    (hg : ∑ i ∈ S, g (1 + u i) ≤ 27 / 2) {T : Finset V} (hT : T ∈ S.powersetCard 3) :
    0 ≤ qT u T := by
  obtain ⟨hTS, hc⟩ := mem_powersetCard.mp hT
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hc
  rw [qT_eq hab hac hbc]
  have ha : a ∈ S := hTS (by simp)
  have hb : b ∈ S := hTS (by simp)
  have hc' : c ∈ S := hTS (by simp)
  apply lightTriple (hy a ha) (hy b hb) (hy c hc')
  have sub : ∑ i ∈ ({a, b, c} : Finset V), g (1 + u i) ≤ ∑ i ∈ S, g (1 + u i) :=
    sum_le_sum_of_subset_of_nonneg hTS fun i hi _ => g_nonneg (by linarith [(hy i hi).2])
  have ha' : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
  have hb' : b ∉ ({c} : Finset V) := by simpa using hbc
  rw [sum_insert ha', sum_insert hb', sum_singleton] at sub
  linarith

/-- Exchange of a triple-vertex double sum. -/
theorem triple_vertex (S : Finset V) (F : V → Finset V → ℝ) :
    ∑ T ∈ S.powersetCard 3, ∑ i ∈ T, F i T
      = ∑ i ∈ S, ∑ B ∈ (S.erase i).powersetCard 2, F i (insert i B) := by
  have e : ∀ T ∈ S.powersetCard 3, ∑ i ∈ T, F i T = ∑ i ∈ S, if {i} ⊆ T then F i T else 0 := by
    intro T hT
    rw [← sum_filter]
    congr 1
    ext i
    simp only [mem_filter, singleton_subset_iff]
    exact ⟨fun h => ⟨(mem_powersetCard.mp hT).1 h, h⟩, fun h => h.2⟩
  rw [sum_congr rfl e, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter, reindex hi]

theorem erase_insert_pair {i : V} {B : Finset V} (hB : B ∈ (S.erase i).powersetCard 2) :
    (insert i B).erase i = B :=
  erase_insert fun h => by simpa using (mem_powersetCard.mp hB).1 h

/-- **Charging at 16 points.** Abstract form: the link sums all equal `Λ`. -/
theorem charge (hs : Sys G S) (hS : S.card = 16) (u : V → ℝ) (hu : ∑ i ∈ S, u i = 0)
    (hst : ∑ E ∈ G, ∑ i ∈ E, u i * ∏ k ∈ E.erase i, (1 + u k) = 0) {Λ : ℝ}
    (hlink : ∀ i ∈ S, ∑ E ∈ star G {i}, ∏ k ∈ E.erase i, (1 + u k) = Λ)
    (hy : ∀ i ∈ S, 1 + u i ∈ Set.Icc (0 : ℝ) (13 / 5))
    (hg : ∑ i ∈ S, g (1 + u i) ≤ 27 / 2) :
    ∑ E ∈ G, ∏ i ∈ E, (1 + u i)
      ≤ 336 - 7 * ∑ i ∈ S, u i ^ 2 + (∑ i ∈ S, u i ^ 3) / 2
        + 3 / 10 * φ₅ (∑ i ∈ S, u i ^ 2)
        + ∑ i ∈ S, (84 * cR (1 + u i) * ∑ k ∈ S.erase i, u k ^ 2
          + bR (1 + u i) * ((105 - Λ) - 28 * u i + 6 * u i ^ 2 - 3 * ∑ k ∈ S, u k ^ 2
            + 784 / 100 * φ₃ (∑ k ∈ S.erase i, u k ^ 2)
            + 17 / 10 * (∑ k ∈ S.erase i, u k ^ 2) ^ 2)) := by
  set w := ∑ k ∈ S, u k ^ 2
  have tot : 0 ≤ ∑ T ∈ S.powersetCard 3, (6 - (D G T : ℝ)) * qT u T :=
    sum_nonneg fun T hT => mul_nonneg (by linarith [triple_le_six hs hS hT]) (qT_nonneg hy hg hT)
  have split : ∑ T ∈ S.powersetCard 3, (6 - (D G T : ℝ)) * qT u T
      = ∑ T ∈ S.powersetCard 3, (6 - (D G T : ℝ)) * fT u T
        + ∑ i ∈ S, (bR (1 + u i) * ∑ B ∈ (S.erase i).powersetCard 2,
              (6 - (D G (insert i B) : ℝ)) * gB u B
          + cR (1 + u i) * ∑ B ∈ (S.erase i).powersetCard 2,
              (6 - (D G (insert i B) : ℝ)) * ∑ j ∈ B, u j ^ 2) := by
    have e : ∀ T ∈ S.powersetCard 3, (6 - (D G T : ℝ)) * qT u T
        = (6 - (D G T : ℝ)) * fT u T + ∑ i ∈ T, (6 - (D G T : ℝ)) * (bR (1 + u i) * gB u (T.erase i)
          + cR (1 + u i) * ∑ j ∈ T.erase i, u j ^ 2) := by
      intro T _; rw [qT, mul_add, mul_sum]
    rw [sum_congr rfl e, sum_add_distrib, triple_vertex S (fun i T => (6 - (D G T : ℝ))
      * (bR (1 + u i) * gB u (T.erase i) + cR (1 + u i) * ∑ j ∈ T.erase i, u j ^ 2))]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun B hB => ?_
    rw [erase_insert_pair hB]; ring
  have per : ∀ i ∈ S,
      bR (1 + u i) * ∑ B ∈ (S.erase i).powersetCard 2, (6 - (D G (insert i B) : ℝ)) * gB u B
        + cR (1 + u i) * ∑ B ∈ (S.erase i).powersetCard 2,
            (6 - (D G (insert i B) : ℝ)) * ∑ j ∈ B, u j ^ 2
      ≤ 84 * cR (1 + u i) * ∑ k ∈ S.erase i, u k ^ 2
          + bR (1 + u i) * ((105 - Λ) - 28 * u i + 6 * u i ^ 2 - 3 * w
            + 784 / 100 * φ₃ (∑ k ∈ S.erase i, u k ^ 2)
            + 17 / 10 * (∑ k ∈ S.erase i, u k ^ 2) ^ 2) := by
    intro i hi
    have b0 := bR_nonneg (hy i hi).1
    have c0 := cR_nonneg (hy i hi).1
    have vi := vertex_identity hs hS hi u hu
    rw [hlink i hi] at vi
    have r3 := (le_abs_self _).trans (R3_bound hs hS hi u)
    have r4 := (le_abs_self _).trans (R4_bound hs hS hi u)
    have hX : ∑ B ∈ (S.erase i).powersetCard 2, (6 - (D G (insert i B) : ℝ)) * gB u B
        ≤ (105 - Λ) - 28 * u i + 6 * u i ^ 2 - 3 * w
          + 784 / 100 * φ₃ (∑ k ∈ S.erase i, u k ^ 2)
          + 17 / 10 * (∑ k ∈ S.erase i, u k ^ 2) ^ 2 := by
      unfold φ₃; linarith
    have hY : ∑ B ∈ (S.erase i).powersetCard 2, (6 - (D G (insert i B) : ℝ)) * ∑ j ∈ B, u j ^ 2
        ≤ 84 * ∑ k ∈ S.erase i, u k ^ 2 := by
      have l1 := layer_one (S.erase i) (k := 2) (by norm_num) (fun j => u j ^ 2)
      rw [card_erase_of_mem hi, hS] at l1
      norm_num [Nat.choose] at l1
      calc _ ≤ ∑ B ∈ (S.erase i).powersetCard 2, 6 * ∑ j ∈ B, u j ^ 2 :=
            sum_le_sum fun B _ => mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg (D G (insert i B)) : (0 : ℝ) ≤ _)])
              (sum_nonneg fun _ _ => sq_nonneg _)
        _ = 84 * ∑ k ∈ S.erase i, u k ^ 2 := by rw [← mul_sum, l1]; ring
    nlinarith [mul_le_mul_of_nonneg_left hX b0, mul_le_mul_of_nonneg_left hY c0]
  have li := light_identity hs hS u hu hst
  have h5' := neg_le_of_abs_le (H5_bound hs hS u)
  have sper := sum_le_sum per
  unfold φ₅
  linarith

end CancellativeFive.Incidence

namespace CancellativeFive.Bounds

open Finset CancellativeFive.Weighted CancellativeFive.Incidence CancellativeFive.Light

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Stationarity in the shifted variables `u = t x − 1`. -/
theorem hst_max {H : Finset (Finset W)} (hc : Canc H) {x : W → ℝ} (hx : IsCovMax H x) :
    ∑ E ∈ inSupp H x, ∑ i ∈ E, ((supp x).card * x i - 1)
      * ∏ k ∈ E.erase i, (1 + ((supp x).card * x k - 1)) = 0 := by
  set t : ℝ := ((supp x).card : ℝ) with ht
  set G := inSupp H x with hG
  set u : W → ℝ := fun i => t * x i - 1 with hu
  have h5 : ∀ E ∈ G, E.card = 5 := fun E hE => hc.1 E (mem_filter.mp hE).1
  have one : ∀ i, 1 + u i = t * x i := fun i => by simp only [hu]; ring
  show ∑ E ∈ G, ∑ i ∈ E, u i * ∏ k ∈ E.erase i, (1 + u k) = 0
  simp only [one]
  have e : ∀ E ∈ G, ∑ i ∈ E, u i * ∏ k ∈ E.erase i, (t * x k)
      = t ^ 4 * ∑ i ∈ E, u i * ∏ k ∈ E.erase i, x k := by
    intro E hE
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [prod_mul_distrib, prod_const, card_erase_of_mem hi, h5 E hE]
    ring
  rw [sum_congr rfl e, ← mul_sum]
  have swap : ∑ E ∈ G, ∑ i ∈ E, u i * ∏ k ∈ E.erase i, x k = ∑ i, u i * dpoly G x i := by
    unfold dpoly
    simp_rw [mul_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun E _ => ?_
    rw [← sum_filter]
    congr 1
    ext i; simp
  rw [swap]
  have st := (stationary hc.1 hx.1).1
  have e2 : ∀ i, u i * dpoly G x i = if i ∈ supp x then u i * (5 * poly H x) else 0 := by
    intro i
    split_ifs with h
    · rw [hG, dpoly_inSupp h, st i h]
    · rw [hG, dpoly_inSupp_out h, mul_zero]
  rw [sum_congr rfl fun i _ => e2 i, ← sum_filter, ← sum_mul]
  have : ∑ i ∈ univ.filter (· ∈ supp x), u i = 0 := by
    have f : univ.filter (· ∈ supp x) = supp x := by ext; simp
    rw [f, hu]
    simp only
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    have := sum_supp x id rfl
    simp only [id] at this
    rw [this, hx.1.1.2, mul_one]
    ring
  rw [this]; ring

/-- Every link sum equals `t⁴ · 5λ`. -/
theorem link_max {H : Finset (Finset W)} (hc : Canc H) {x : W → ℝ} (hx : IsCovMax H x)
    {i : W} (hi : i ∈ supp x) :
    ∑ E ∈ Incidence.star (inSupp H x) {i}, ∏ k ∈ E.erase i, (1 + ((supp x).card * x k - 1))
      = ((supp x).card : ℝ) ^ 4 * (5 * poly H x) := by
  have st := (stationary hc.1 hx.1).1 i hi
  rw [← st, ← dpoly_inSupp hi]
  unfold dpoly Incidence.star
  rw [mul_sum]
  have f : (inSupp H x).filter ({i} ⊆ ·) = (inSupp H x).filter (i ∈ ·) := by
    ext E; simp
  rw [f]
  refine sum_congr rfl fun E hE => ?_
  have h5 : E.card = 5 := hc.1 E (mem_filter.mp (mem_filter.mp hE).1).1
  simp only [add_sub_cancel]
  rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_filter.mp hE).2, h5]

/-- The full sum: `∑_E ∏(1+u) = t⁵ λ`. -/
theorem total_max {H : Finset (Finset W)} (hc : Canc H) (x : W → ℝ) :
    ∑ E ∈ inSupp H x, ∏ k ∈ E, (1 + ((supp x).card * x k - 1))
      = ((supp x).card : ℝ) ^ 5 * poly H x := by
  rw [← poly_inSupp_eq H x]
  unfold poly
  rw [mul_sum]
  refine sum_congr rfl fun E hE => ?_
  have h5 : E.card = 5 := hc.1 E (mem_filter.mp hE).1
  simp only [add_sub_cancel]
  rw [prod_mul_distrib, prod_const, h5]

theorem bR_zero {y : ℝ} (h : 1 / 4 < y) : bR y = 0 := by
  unfold bR; split_ifs <;> first | rfl | (exfalso; linarith)

theorem cR_zero {y : ℝ} (h : 2 / 5 ≤ y) : cR y = 0 := by
  unfold cR; split_ifs <;> first | rfl | (exfalso; linarith) | (have : y = 2 / 5 := by linarith
                                                                subst this; norm_num)

theorem lightTerm_zero (w : ℝ) {y : ℝ} (h : 2 / 5 ≤ y) : lightTerm w y = 0 := by
  unfold lightTerm; rw [bR_zero (by linarith), cR_zero h]; ring

theorem g_light {y : ℝ} (_h0 : 0 ≤ y) (h : y < 2 / 5) : 2736 / 1000 ≤ g y := by
  unfold g; nlinarith [sq_nonneg (y - 1), mul_nonneg _h0 (sq_nonneg (y - 1))]

/-- `∑ u³ ≤ (∑ u²)^{3/2}`. -/
theorem cube_le (A : Finset W) (u : W → ℝ) :
    ∑ k ∈ A, u k ^ 3 ≤ φ₃ (∑ k ∈ A, u k ^ 2) := by
  unfold φ₃
  set s := ∑ k ∈ A, u k ^ 2
  rw [sum_mul]
  refine sum_le_sum fun k hk => ?_
  have h1 : u k ^ 2 ≤ s := single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) hk
  have h2 : |u k| ≤ Real.sqrt s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
  have h3 : u k ≤ |u k| := le_abs_self _
  calc u k ^ 3 = u k ^ 2 * u k := by ring
    _ ≤ u k ^ 2 * Real.sqrt s := mul_le_mul_of_nonneg_left (h3.trans h2) (sq_nonneg _)

/-- **No minimal-support maximiser with `3125 λ ≥ 1` has 16 points.** -/
theorem not16 {H : Finset (Finset W)} (hc : Canc H) {x : W → ℝ} (hx : IsCovMax H x)
    (hl : 1 ≤ 3125 * poly H x) (ht : (supp x).card = 16) : False := by
  have hs := sys_of_max hc hx
  have hcast : (((supp x).card : ℕ) : ℝ) = 16 := by rw [ht]; norm_num
  set S := supp x with hSdef
  set G := inSupp H x with hG
  set u : W → ℝ := fun i => 16 * x i - 1 with hu
  set w := ∑ k ∈ S, u k ^ 2 with hw
  set p := ∑ k ∈ S, u k ^ 3 with hp
  have hst : ∑ E ∈ G, ∑ i ∈ E, u i * ∏ k ∈ E.erase i, (1 + u k) = 0 := by
    have := hst_max hc hx; rw [hcast] at this; exact this
  have hlink : ∀ i ∈ S, ∑ E ∈ star G {i}, ∏ k ∈ E.erase i, (1 + u k)
      = (16 : ℝ) ^ 4 * (5 * poly H x) := by
    intro i hi; have := link_max hc hx hi; rw [hcast] at this; exact this
  have htot : ∑ E ∈ G, ∏ k ∈ E, (1 + u k) = (16 : ℝ) ^ 5 * poly H x := by
    have := total_max hc x; rw [hcast] at this; exact this
  have hu0 : ∑ i ∈ S, u i = 0 := by
    simp only [hu]
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    have := sum_supp x id rfl
    simp only [id] at this
    rw [this, hx.1.1.2, hcast]; ring
  have tab := table_16 hc hx hl ht
  simp only at tab
  obtain ⟨wlt, -, pb⟩ := tab
  have lw := low16 hc hx hl ht
  change w < 5 / 2 at wlt
  change 78 / 100 < w at lw
  change 78 / 100 ≤ w → 7 * w - 27 / 2 ≤ p at pb
  have pb' := pb lw.le
  have hy : ∀ i ∈ S, 1 + u i ∈ Set.Icc (0 : ℝ) (13 / 5) := by
    intro i hi
    have x0 := hx.1.1.1 i
    have h1 : u i ^ 2 ≤ w := single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) hi
    simp only [hu] at h1 ⊢
    constructor <;> nlinarith
  have gS : ∑ i ∈ S, g (1 + u i) = 7 * w - p := by
    rw [hw, hp, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold g; ring
  have hg : ∑ i ∈ S, g (1 + u i) ≤ 27 / 2 := by rw [gS]; linarith
  have ch := charge hs ht u hu0 hst hlink hy hg
  rw [htot] at ch
  have lam : (16 : ℝ) ^ 5 / 3125 ≤ (16 : ℝ) ^ 5 * poly H x := by linarith
  have term : ∀ i ∈ S,
      84 * cR (1 + u i) * ∑ k ∈ S.erase i, u k ^ 2
        + bR (1 + u i) * ((105 - (16 : ℝ) ^ 4 * (5 * poly H x)) - 28 * u i + 6 * u i ^ 2
          - 3 * ∑ k ∈ S, u k ^ 2 + 784 / 100 * φ₃ (∑ k ∈ S.erase i, u k ^ 2)
          + 17 / 10 * (∑ k ∈ S.erase i, u k ^ 2) ^ 2)
      ≤ lightTerm w (1 + u i) := by
    intro i hi
    have b0 := bR_nonneg (hy i hi).1
    rw [sum_erase_eq_sub hi]
    have e1 : (1 : ℝ) - (1 + u i) = -u i := by ring
    unfold lightTerm
    rw [e1, neg_sq]
    have : (105 - (16 : ℝ) ^ 4 * (5 * poly H x)) ≤ 15 / 100 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this b0]
  have sterm := sum_le_sum term
  set L := S.filter (fun i => 1 + u i < 2 / 5) with hL
  have lsum : ∑ i ∈ L, lightTerm w (1 + u i) = ∑ i ∈ S, lightTerm w (1 + u i) := by
    apply sum_filter_of_ne
    intro i _ h
    by_contra h'
    exact h (lightTerm_zero w (not_lt.mp h'))
  set ys := L.toList.map (fun i => 1 + u i) with hys
  have ysum : (ys.map (lightTerm w)).sum = ∑ i ∈ L, lightTerm w (1 + u i) := by
    rw [hys, List.map_map]; exact sum_map_toList L _
  have yse : SE ys = ∑ i ∈ L, u i ^ 2 := by
    unfold SE; rw [hys, List.map_map, sum_map_toList]
    refine sum_congr rfl fun i _ => ?_
    simp only [Function.comp]; ring
  have ype : PE ys = -∑ i ∈ L, u i ^ 3 := by
    unfold PE; rw [hys, List.map_map, sum_map_toList, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Function.comp]; ring
  have hcard : L.card ≤ 5 := by
    by_contra h6
    push Not at h6
    have gL : ∑ i ∈ L, g (1 + u i) ≤ ∑ i ∈ S, g (1 + u i) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ =>
        g_nonneg (by linarith [(hy i hi).2])
    have gL' : (L.card : ℝ) * (2736 / 1000) ≤ ∑ i ∈ L, g (1 + u i) := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun i hi =>
        g_light (hy i (mem_filter.mp hi).1).1 (mem_filter.mp hi).2
    have : (6 : ℝ) ≤ L.card := by exact_mod_cast h6
    linarith
  have hlen : ys.length ≤ 5 := by rw [hys, List.length_map, length_toList]; exact hcard
  have hyy : ∀ y ∈ ys, y ∈ Set.Icc (0 : ℝ) (2 / 5) := by
    intro y hy'
    rw [hys, List.mem_map] at hy'
    obtain ⟨i, hi, rfl⟩ := hy'
    have hi' := mem_filter.mp (mem_toList.mp hi)
    exact ⟨(hy i hi'.1).1, hi'.2.le⟩
  have split2 := sum_filter_add_sum_filter_not S (fun i => 1 + u i < 2 / 5) (fun i => u i ^ 2)
  have split3 := sum_filter_add_sum_filter_not S (fun i => 1 + u i < 2 / 5) (fun i => u i ^ 3)
  have heavy := cube_le (S.filter (fun i => ¬ (1 + u i < 2 / 5))) u
  have sp2 : ∑ i ∈ L, u i ^ 2 + ∑ i ∈ S.filter (fun i => ¬ (1 + u i < 2 / 5)), u i ^ 2 = w :=
    split2
  have sp3 : ∑ i ∈ L, u i ^ 3 + ∑ i ∈ S.filter (fun i => ¬ (1 + u i < 2 / 5)), u i ^ 3 = p :=
    split3
  have hSE : SE ys ≤ w := by
    rw [yse]
    have : 0 ≤ ∑ i ∈ S.filter (fun i => ¬ (1 + u i < 2 / 5)), u i ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hq : p ≤ φ₃ (w - SE ys) - PE ys := by
    rw [yse, ype]
    have e : w - ∑ i ∈ L, u i ^ 2 = ∑ i ∈ S.filter (fun i => ¬ (1 + u i < 2 / 5)), u i ^ 2 := by
      linarith
    rw [e]; linarith
  have cl := lightCost ys hlen hyy w p lw.le wlt.le hSE hq (by linarith)
  rw [ysum, lsum] at cl
  have f5 : φ₅ (∑ i ∈ S, u i ^ 2) = φ₅ w := rfl
  rw [f5] at ch
  norm_num at lam ch
  linarith

end CancellativeFive.Bounds
