module

public import FixedProof.LargeR.Unique
public import FixedProof.Last.Prefix
public import Joined.Last.Defs
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open Finset Filter Topology

namespace Last

/-- **Lemma 0 (slow choice).** -/
theorem slow_choice {ι : Type*} {l : Filter ι} {t : ι → ℕ} (ht : Tendsto t l atTop) (a : ℕ → ι → ℝ)
    (h0 : ∀ D x, 0 ≤ a D x) (h : ∀ D, Tendsto (a D) l (𝓝 0)) :
    ∃ D : ι → ℕ, Tendsto D l atTop ∧ Tendsto (fun x => a (D x) x) l (𝓝 0) := by
  classical
  let G : ι → ℕ → Prop := fun x D => ∀ D' ≤ D, a D' x ≤ 1 / (D : ℝ)
  let D : ι → ℕ := fun x => Nat.findGreatest (G x) (t x)
  have hD : ∀ D₀ : ℕ, ∀ᶠ x in l, D₀ ≤ D x := fun D₀ => by
    rcases Nat.eq_zero_or_pos D₀ with rfl | hp
    · exact .of_forall fun _ => Nat.zero_le _
    have h1 : ∀ᶠ x in l, ∀ D' ∈ range (D₀ + 1), a D' x ≤ 1 / (D₀ : ℝ) :=
      (eventually_all_finset _).mpr fun D' _ => (h D').eventually (eventually_le_nhds (by positivity))
    filter_upwards [h1, ht.eventually_ge_atTop D₀] with x h2 h3
    exact Nat.le_findGreatest h3 fun D' hD' => h2 D' (mem_range.mpr (by omega))
  refine ⟨D, tendsto_atTop.mpr hD, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨D₀, h1⟩ := exists_nat_one_div_lt hε
  filter_upwards [hD (D₀ + 1)] with x hx
  have h2 : G x (D x) := Nat.findGreatest_of_ne_zero rfl (by omega : D x ≠ 0)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 _ _)]
  refine (h2 _ le_rfl).trans_lt (lt_of_le_of_lt ?_ h1)
  have : ((D₀ + 1 : ℕ) : ℝ) ≤ D x := by exact_mod_cast hx
  push_cast at this
  gcongr

/-! ## Numbers -/
namespace Data
variable {r : ℕ} (x : Data r)

theorem n_pos : 0 < x.n := by have := x.ht; have := x.htd; omega
include x in
theorem r_pos : 0 < r := by
  rcases Nat.eq_zero_or_pos r with rfl | h
  · have := x.hd; have := x.n_pos; omega
  · exact h
theorem u_add : x.u + x.n = r * x.d := by have := x.hd; unfold u; omega
theorem u_real : (x.u : ℝ) + x.n = r * x.d := by exact_mod_cast x.u_add
theorem h_mul : (r : ℝ) * x.n * x.h = 2 * x.t + x.u := by
  have h1 : (0 : ℝ) < x.n := by exact_mod_cast x.n_pos
  have h2 : (0 : ℝ) < r := by exact_mod_cast x.r_pos
  unfold h; field_simp
theorem h_pos : 0 < x.h := by
  have h1 : (0 : ℝ) < x.n := by exact_mod_cast x.n_pos
  have h2 : (0 : ℝ) < r := by exact_mod_cast x.r_pos
  have h3 : (0 : ℝ) < x.t := by exact_mod_cast x.ht
  unfold h; positivity
theorem t_real : (1 : ℝ) ≤ x.t := by exact_mod_cast x.ht
/-- `t = r h w` -/
theorem t_eq : (x.t : ℝ) = r * x.h * x.w := by
  have h1 : (0 : ℝ) < x.n := by exact_mod_cast x.n_pos
  have h2 : (0 : ℝ) < r := by exact_mod_cast x.r_pos
  have h3 := x.t_real
  have h4 : (0 : ℝ) < 2 * x.t + x.u := by positivity
  unfold h w; field_simp
/-- `t + u = r h (n - w)` -/
theorem tu_eq : (x.t : ℝ) + x.u = r * x.h * (x.n - x.w) := by
  have := x.t_eq; have := x.h_mul; linarith
theorem w_pos : 0 < x.w := by
  have h1 : (0 : ℝ) < x.n := by exact_mod_cast x.n_pos
  have h3 := x.t_real
  unfold w; positivity
theorem w_le : x.w ≤ x.n / 2 := by
  have h1 : (0 : ℝ) < x.n := by exact_mod_cast x.n_pos
  have h3 := x.t_real
  have h4 : (0 : ℝ) < 2 * x.t + x.u := by positivity
  have h5 : (0 : ℝ) ≤ x.n * x.u := by positivity
  unfold w; rw [div_le_div_iff₀ h4 (by norm_num)]; nlinarith
/-- `p = 1/r + u/(r n)` -/
theorem p_eq : x.p = 1 / r + x.u / (r * x.n) := by
  have h1 : (0 : ℝ) < x.n := by exact_mod_cast x.n_pos
  have h2 : (0 : ℝ) < r := by exact_mod_cast x.r_pos
  have := x.u_real
  unfold p; field_simp; linarith
theorem p_ge : 1 / (r : ℝ) ≤ x.p := by rw [p_eq]; linarith [show (0 : ℝ) ≤ x.u / (r * x.n) by positivity]
theorem p_le : x.p ≤ 1 / r + x.h := by
  rw [p_eq]; unfold h; gcongr; have := x.t_real; linarith

/-- (0.1) in terms of `h` -/
theorem th_lt {C₁ : ℝ} (hx : x.Range C₁) : x.t * x.h < C₁ / r * Real.log x.t := by
  have h1 : (0 : ℝ) < x.n := by exact_mod_cast x.n_pos
  have h2 : (0 : ℝ) < r := by exact_mod_cast x.r_pos
  unfold Range at hx
  unfold h
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  calc _ = (x.t : ℝ) * (x.u + 2 * x.t) := by ring
    _ < _ := hx
    _ = _ := by field_simp

/-- `z² ≤ C log t`, §0.2 -/
theorem z_sq_le {C₁ : ℝ} (hx : x.Range C₁) (hp : x.p ≤ 1 / 2) : x.z ^ 2 ≤ 8 * C₁ / r * Real.log x.t := by
  have h1 : (0 : ℝ) < x.n := by exact_mod_cast x.n_pos
  have h2 : (0 : ℝ) < r := by exact_mod_cast x.r_pos
  have h3 := x.p_ge
  have h4 : 0 < x.p := lt_of_lt_of_le (by positivity) h3
  have h5 : 0 < x.p * (1 - x.p) * x.n := by have : 0 < 1 - x.p := by linarith
                                            positivity
  have h6 := x.t_real
  unfold Range at hx
  unfold z
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h5.le, div_le_iff₀ (by positivity)]
  have h7 : 1 / (2 * r) ≤ x.p * (1 - x.p) := by
    calc 1 / (2 * (r : ℝ)) = 1 / r * (1 / 2) := by field_simp
      _ ≤ _ := by gcongr; linarith
  have h8 : 0 ≤ C₁ * x.n * Real.log x.t := le_trans (by positivity) hx.le
  have h9 : 0 ≤ C₁ * Real.log x.t := by
    by_contra h; push Not at h; nlinarith
  calc _ ≤ 4 * ((x.t : ℝ) * (x.u + 2 * x.t)) := by nlinarith
    _ ≤ 4 * (C₁ * x.n * Real.log x.t) := by linarith
    _ = 8 * C₁ / r * Real.log x.t * (r ^ 2 * (1 / (2 * r) * x.n)) := by field_simp; ring
    _ ≤ _ := by
      have : 0 ≤ 8 * C₁ / r * Real.log x.t := by
        rw [show 8 * C₁ / r * Real.log x.t = 8 / r * (C₁ * Real.log x.t) by ring]; positivity
      gcongr

end Data

/-- `h → 0` in the range (0.1), §0.2 -/
theorem tendsto_h {r : ℕ} {C₁ : ℝ} {ι : Type*} {l : Filter ι} (x : ι → Data r) (hR : ∀ i, (x i).Range C₁)
    (ht : Tendsto (fun i => (x i).t) l atTop) : Tendsto (fun i => (x i).h) l (𝓝 0) := by
  have h1 : Tendsto (fun i => ((x i).t : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp ht
  have h2 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h3 : Tendsto (fun i => C₁ / r * (Real.log (x i).t / (x i).t)) l (𝓝 0) := by
    simpa using (h2.comp h1).const_mul (C₁ / r)
  refine squeeze_zero (fun i => (x i).h_pos.le) (fun i => ?_) h3
  have h4 : (0 : ℝ) < (x i).t := lt_of_lt_of_le one_pos (x i).t_real
  rw [← mul_div_assoc, le_div_iff₀ h4, mul_comm]
  exact ((x i).th_lt (hR i)).le

/-! ## Common cuts -/

/-- **Lemma 1 (c).** Any `r` members of a shifted feasible family have a cut `j ≥ t` with at most `j - t` labels
before it, counted with multiplicity. -/
theorem common_cut {r t n : ℕ} {F : Finset (Finset (Fin n))} (hs : Shifted F) (hf : Feasible r t F) (htn : t ≤ n)
    (X : Fin r → Finset (Fin n)) (hX : ∀ i, X i ∈ F) :
    ∃ j ≤ n, ∑ i, (X i ∩ inside n j).card + t ≤ j := by
  obtain ⟨h, h1, h2⟩ := Pre.prefix_of_right (u := n - t) (G := fun _ : Fin r => F)
    (fun _ A hA i hi j hij hj => hs A hA i j hij hi hj) (fun Y hY => by have := hf Y hY; omega) X hX
  refine ⟨n - h, by omega, ?_⟩
  have : ∀ i, X i ∩ inside n (n - h) = X i \ Pre.suffix n h := fun i => by
    ext y; simp only [inside, mem_inter, mem_filter, mem_univ, true_and, Finset.mem_sdiff, Pre.mem_suffix]
    have := y.2; constructor <;> rintro ⟨h3, h4⟩ <;> exact ⟨h3, by omega⟩
  simp only [this]; omega

/-- the cut is not at `n` if the sets have more than `n - t` labels in total -/
theorem common_cut' {r t n d : ℕ} {F : Finset (Finset (Fin n))} (hc : Sized d F) (hs : Shifted F) (hf : Feasible r t F)
    (ht : 1 ≤ t) (htn : t ≤ n) (hd : n ≤ r * d) (X : Fin r → Finset (Fin n)) (hX : ∀ i, X i ∈ F) :
    ∃ j < n, ∑ i, (X i ∩ inside n j).card + t ≤ j := by
  obtain ⟨j, h1, h2⟩ := common_cut hs hf htn X hX
  refine ⟨j, lt_of_le_of_ne h1 ?_, h2⟩
  rintro rfl
  have : ∀ i, X i ∩ inside j j = X i := fun i => by ext y; simp [inside]
  simp only [this, hc _ (hX _), sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

/-! ## Reduction -/
open FranklLarge (Admissible IsFrankl IsLargest best IsBestFrankl frankl)

/-- a shifted largest feasible family in the range (0.1) that is not a Frankl family -/
def Counter (r : ℕ) (C₁ : ℝ) : Type := {x : Situation r // x.Range C₁ ∧ ¬ IsBall r x.t x.d x.F}


def MainTheorem (r : ℕ) (C₁ : ℝ) : Prop :=
  ∃ T : ℕ, ∀ n k t : ℕ, T ≤ t → 1 ≤ t → t ≤ k → r * k ≤ (r - 1) * n →
    (t : ℝ) * (((r - 1) * n - r * k) + t + t) < C₁ * n * Real.log t →
    (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
    ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
      F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F)

open LargeR Ma in
/-- a shifted largest family of `k`-sets that is not a Frankl family gives a counterexample -/
theorem counter_of {r n k t : ℕ} {C₁ : ℝ} (hr : 3 ≤ r) (ht : 1 ≤ t) (htk : t ≤ k) (hk : r * k ≤ (r - 1) * n)
    (hR : (t : ℝ) * (((r - 1) * n - r * k) + 2 * t) < C₁ * n * Real.log t)
    {G : Finset (Finset (Fin n))} (h1 : IsLargest r t k G) (h2 : FranklLarge.Shifted G) (h3 : ¬ IsFrankl r t k G) :
    ∃ x : Counter r C₁, x.1.t = t := by
  obtain ⟨hkn, hd⟩ := hyp hr hk
  have hs : Sized (n - k) (G.image compl) := fun X hX => by
    have := h1.1.1 _ (mem_co.mp hX)
    rw [card_compl, Fintype.card_fin] at this
    have h5 := card_le_univ X; rw [Fintype.card_fin] at h5; omega
  have hf : Feasible r t (G.image compl) := fun X hX => by have := adm_union h1.1 X hX; omega
  have hl : ∀ E : Finset (Finset (Fin n)), Sized (n - k) E → Feasible r t E → E.card ≤ (G.image compl).card := fun E hE hE' => by
    have h6 : Admissible r t k (E.image compl) := by
      refine union_adm (by omega) (fun X hX => ?_) fun X hX => ?_
      · have := hE _ (mem_co.mp hX)
        rw [card_compl, Fintype.card_fin] at this
        have h5 := card_le_univ X; rw [Fintype.card_fin] at h5; omega
      · have := hE' X fun i => by have := hX i; rwa [co_co] at this
        omega
    have := h1.2 _ h6
    rwa [card_image_of_injective _ compl_injective] at this ⊢
  have hsh : Last.Shifted (G.image compl) := by
    intro X hX y z hyz hy hz
    rw [mem_co] at hX ⊢
    have := h2 _ hX y z hyz (mem_compl.mpr hz) (by simpa using hy)
    have h8 := move_co (X := Xᶜ) (x := y) (y := z) hyz.ne
    rw [compl_compl] at h8
    rw [show insert z (X.erase y) = move y z X from rfl, h8, compl_compl]; exact this
  refine ⟨⟨⟨⟨n, t, n - k, ht, by omega, hd⟩, G.image compl, ⟨hs, hf, hl⟩, hsh⟩, ?_, ?_⟩, rfl⟩
  · have hc : ((r * (n - k) - n : ℕ) : ℝ) = (r - 1) * n - r * k := by
      rw [Nat.cast_sub hd, Nat.cast_mul, Nat.cast_sub hkn]; ring
    simpa [Data.Range, Data.u, hc] using hR
  · rintro ⟨K, V, hV, h⟩
    refine h3 ⟨K, V, hV, ?_⟩
    have h7 : G.image compl = (frankl k K V).image compl := by rw [co_frankl hkn]; exact h
    rw [← co_co (F := G), h7, co_co]

/-- **Reduction** (§0.3 with Lemma 1): it is enough to refute a net of counterexamples with `t → ∞`. -/
theorem reduction {r : ℕ} {C₁ : ℝ} (hr : 3 ≤ r)
    (H : ∀ U : Ultrafilter (Counter r C₁), Tendsto (fun x : Counter r C₁ => x.1.t) U atTop → False) : MainTheorem r C₁ := by
  by_contra hm
  unfold MainTheorem at hm; push Not at hm
  have h1 : ∀ T : ℕ, ∃ x : Counter r C₁, T ≤ x.1.t := fun T => by
    by_contra hT; push Not at hT
    obtain ⟨n, k, t, a, b, c, e, f, g⟩ := hm T
    obtain ⟨g1, g2⟩ := LargeR.unique hr b c e fun G hG hs => by
      by_contra hG'
      obtain ⟨x, hx⟩ := counter_of hr b c e (by rwa [two_mul, ← add_assoc]) hG hs hG'
      have := hT x; omega
    obtain ⟨F, hF, hF'⟩ := g g1
    have := g2 F hF
    rcases hF' this.1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact h4 (this.2.mp h3)
    · exact h3 (this.2.mpr h4)
  have : (comap (fun x : Counter r C₁ => x.1.t) atTop).NeBot := by
    rw [comap_neBot_iff_frequently, frequently_atTop]
    exact fun T => (h1 T).elim fun x hx => ⟨_, hx, x, rfl⟩
  exact H (Ultrafilter.of _) (tendsto_comap.mono_left (Ultrafilter.of_le _))

/-- It is enough that along every ultrafilter with `t → ∞` the family is eventually a block. -/
theorem reduction_block {r : ℕ} {C₁ : ℝ} (hr : 3 ≤ r)
    (H : ∀ U : Ultrafilter (Counter r C₁), Tendsto (fun x : Counter r C₁ => x.1.t) U atTop →
      ∀ᶠ x : Counter r C₁ in (U : Filter (Counter r C₁)), ∃ K, x.1.m K ≤ x.1.n ∧ x.1.F = block x.1.n x.1.d (x.1.m K) K) : MainTheorem r C₁ := by
  refine reduction hr fun U hU => ?_
  obtain ⟨x, K, h1, h2⟩ := (H U hU).exists
  exact x.2.2 ⟨K, inside x.1.n (x.1.m K), Ma.card_seg h1, h2⟩

end Last
