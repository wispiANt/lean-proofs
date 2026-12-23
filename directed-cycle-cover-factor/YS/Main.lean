module

public import YS.Sharp
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-! # Assembly -/

namespace YusterSharp

open Finset
open scoped Classical

/-! ## Covers of hosts -/

/-- For small enough error, every cover of the digraph of a host is large. -/
theorem host_cover {n m K : ℕ} (hm : 1 ≤ m) {w : Fin (n + 1) → ℕ} {A B g : ℝ} (hA : 0 ≤ A)
    (hg : 0 < g) (hAB : A + g ≤ (∑ t, (w t : ℝ)) - B)
    (hB : ∀ p : Host.St n m → ℝ, (∀ s, 0 ≤ p s) → ∑ s, p s = 1 →
      ∑ t, (w t : ℝ) * dens (Host.Rel m K t) p ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (H : Host m w ε) (U : Finset (H.X × H.X)),
      VCover (m + 1) (H.digraph K) U → A * (Fintype.card H.X * H.d) < #U := by
  obtain ⟨W, hW⟩ : ∃ z : ℝ, z = ∑ t, (w t : ℝ) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := hW ▸ sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hΩ : (1 : ℝ) ≤ #(Host.words n m) := by
    exact_mod_cast card_pos.2 ⟨[], Host.mem_words.2 (by simp)⟩
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : ℝ, Ω = #(Host.words n m) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = Fintype.card (Host.St n m) := ⟨_, rfl⟩
  rw [← hΩdef] at hΩ
  obtain ⟨η, hη⟩ : ∃ z : ℝ, z = g / (4 * ((n + 1) * Ω)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨J, hJ⟩ : ∃ z : ℝ, z = Ω * A * W / η ^ m := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := by rw [hJ]; positivity
  obtain ⟨ε, hε⟩ : ∃ z : ℝ, z = g / (4 * (J + (n + 1) * σ ^ 2 + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  refine ⟨ε, hε0, fun H U hU => ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  have hd : (0 : ℝ) < H.d := by exact_mod_cast H.d_pos
  obtain ⟨x, hx⟩ : ∃ z : ℝ, z = (Fintype.card H.X : ℝ) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact_mod_cast Fintype.card_pos
  rw [← hx] at hcon
  -- few bad vertices
  have hbad := Host.card_bad (H := H) hU (θ := η * H.d) (by positivity) hε0.le
  rw [← hΩdef] at hbad
  have h6 : (#(Host.bad K H U (η * H.d)) : ℝ) * (W * H.d) ≤ J * ε * (x * H.d) := by
    have hdm : (H.d : ℝ) ^ m = H.d * (H.d : ℝ) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hpos : 0 < η ^ m * (H.d : ℝ) ^ m := by positivity
    have h7 : (#(Host.bad K H U (η * H.d)) : ℝ) * (η ^ m * (H.d : ℝ) ^ m) ≤
        Ω * A * ε / η ^ m * x * (η ^ m * (H.d : ℝ) ^ m) := by
      rw [mul_pow] at hbad
      refine hbad.trans ?_
      calc _ ≤ Ω * (A * (x * H.d) * (ε * (H.d : ℝ) ^ (m - 1))) := by gcongr
        _ = Ω * A * ε / η ^ m * x * (η ^ m * (H.d : ℝ) ^ m) := by
            rw [hdm]; field_simp
    have h8 := le_of_mul_le_mul_right h7 hpos
    calc _ ≤ Ω * A * ε / η ^ m * x * (W * H.d) := by gcongr
      _ = _ := by rw [hJ]; ring
  have hcov := Host.cover_bound (H := H) hm hB U (θ := η * H.d) (by positivity) hε0.le
  rw [← hW] at hcov hAB
  rw [← hx, ← hσ, ← hΩdef] at hcov
  -- the errors
  have hxd : 0 < x * H.d := mul_pos hx0 hd
  have e1 : (n + 1) * (Ω * η) = g / 4 := by rw [hη]; field_simp
  have e2 : (J + (n + 1) * σ ^ 2) * ε ≤ g / 4 := by
    have : (J + (n + 1) * σ ^ 2 + 1) * ε = g / 4 := by rw [hε]; field_simp
    nlinarith
  have e3 := mul_le_mul_of_nonneg_left hAB hxd.le
  have e4 := mul_le_mul_of_nonneg_right e2 hxd.le
  have e5 : (n + 1) * (Ω * (x * (η * H.d))) = g / 4 * (x * H.d) := by rw [← e1]; ring
  rw [e5] at hcov
  nlinarith [mul_pos hg hxd]

/-! ## The digraph as a multigraph -/

namespace Host

variable {n m K : ℕ} {w : Fin (n + 1) → ℕ} {ε : ℝ} (H : Host m w ε)

/-- The digraph of a host, with its arcs as arc set. -/
def graph (K : ℕ) : MultiDigraph H.X {e : H.X × H.X // (H.digraph K).Adj e.1 e.2} where
  src e := e.1.1
  tgt e := e.1.2

lemma graph_noTwoCycle (hm : 2 ≤ m) (a b : {e : H.X × H.X // (H.digraph K).Adj e.1 e.2}) :
    ¬ ((H.graph K).src a = (H.graph K).tgt b ∧ (H.graph K).tgt a = (H.graph K).src b) := by
  rintro ⟨h1, h2⟩
  have h3 := a.2
  have h4 := b.2
  simp only [graph] at h1 h2
  rw [h1, h2] at h3
  exact asymm hm h3 h4

lemma graph_simple (hm : 2 ≤ m) : (H.graph K).IsSimple :=
  ⟨fun a h => H.graph_noTwoCycle hm a a ⟨h, h.symm⟩, fun _ _ h => Subtype.ext h⟩

lemma nuStar_graph_le (hm : 1 ≤ m) (hK : 0 < K) : (H.graph K).nuStar (m + 1) (fun _ => 1) ≤
    Fintype.card H.X * H.d * (∑ t, (w t : ℝ) * t.val) / K := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hx : (H.graph K).IsFracCover (m + 1) fun e => (H.arcWt e.1 : ℝ) / K := by
    refine ⟨fun e => by positivity, fun e he => ?_⟩
    have h1 : ∀ i, (e i).1 = ((e i).1.1, (e (finRotate (m + 1) i)).1.1) := fun i =>
      Prod.ext rfl (he.2 i)
    have hc : VCycle (H.digraph K) fun i => (e i).1.1 := ⟨he.1, fun i => by
      have := (e i).2
      rw [h1 i] at this
      exact this⟩
    have h2 := cycle_weight hm _ hc
    rw [← sum_div, le_div_iff₀ hK0, one_mul]
    calc (K : ℝ) ≤ (∑ i, H.arcWt ((e i).1.1, (e (finRotate (m + 1) i)).1.1) : ℕ) := by
          exact_mod_cast h2
      _ = _ := by push_cast; exact sum_congr rfl fun i _ => by rw [← h1 i]
  refine ((H.graph K).nuStar_le (fun _ => zero_le_one) hx).trans ?_
  simp only [one_mul]
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ hK0.le
  have h3 : ∑ e : {e : H.X × H.X // (H.digraph K).Adj e.1 e.2}, (H.arcWt e.1 : ℝ) ≤
      ∑ e, (H.arcWt e : ℝ) := by
    refine le_of_eq_of_le (sum_map univ (Function.Embedding.subtype _)
      fun e : H.X × H.X => (H.arcWt e : ℝ)).symm ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
  refine h3.trans_eq ?_
  rw [← Nat.cast_sum, sum_arcWt]
  push_cast
  rfl

lemma exists_vcover : ∃ U : Finset (H.X × H.X), VCover (m + 1) (H.digraph K) U ∧
    (#U : ℝ) ≤ (H.graph K).tau (m + 1) fun _ => 1 := by
  obtain ⟨U, hU, h⟩ := (H.graph K).exists_cover (k := m + 1) (w := fun _ => 1) (Nat.succ_pos m)
  refine ⟨U.image Subtype.val, fun x hx => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hU (fun i => ⟨(x i, x (finRotate (m + 1) i)), hx.2 i⟩) ⟨hx.1, fun i => rfl⟩
    exact ⟨i, mem_image.2 ⟨_, hi, rfl⟩⟩
  · rw [h, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_image_le

end Host

/-- **Sharpness.** -/
theorem sharp {c : ℝ} (hc : c < cStar) : ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∃ (V A : Type) (_ : Fintype V) (_ : Fintype A) (_ : DecidableEq A) (G : MultiDigraph V A),
      G.IsSimple ∧ (∀ a b, ¬ (G.src a = G.tgt b ∧ G.tgt a = G.src b)) ∧
        c * k * G.nuStar k (fun _ => 1) < G.tau k fun _ => 1 := by
  -- constants between `max c (1/2)` and `c*`
  have hhalf : 1 / 2 < cStar := lt_trans (by norm_num) lt_cStar
  obtain ⟨a, ha⟩ : ∃ a, a = max c (1 / 2) := ⟨_, rfl⟩
  have hac : a < cStar := by rw [ha]; exact max_lt hc hhalf
  have hca : c ≤ a := ha ▸ le_max_left _ _
  have ha2 : 1 / 2 ≤ a := ha ▸ le_max_right _ _
  have ha0 : 0 ≤ a := by linarith
  obtain ⟨r, hr, hgrid⟩ := exists_not_admGrid (c := (a + cStar) / 2) (by linarith) (by linarith)
  obtain ⟨w, γ, hγ, hsep⟩ := separation_nat hr ha0 (by linarith : a < (a + cStar) / 2) hgrid
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨M, hM⟩ := exists_nat_ge (r * ∑ t, (w t : ℝ) / (γ / 4))
  refine ⟨r * (M + 2) ^ 2 + 4, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : r * (M + 1 + 1) ^ 2 ≤ m := by
    have : M + 1 + 1 = M + 2 := rfl
    rw [this]; omega
  have hm3 : 3 ≤ m := by omega
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ t, (w t : ℝ) * (1 - a * ((t.1 + 1 : ℕ) / r)) := ⟨_, rfl⟩
  obtain ⟨W, hW, hfill⟩ := exists_filler (S := Host.St (2 * r) m) (R := Host.Rel m (r * (m + 1)))
    hm (Host.rel_noClosed (by omega)) (w := w) (γ := γ / 4) (B := B - γ) (by linarith)
    (Nat.succ_pos M) (by
      have h1 : r * ∑ t, (w t : ℝ) ≤ M * (γ / 4) := by
        rw [← sum_div, mul_div_assoc', div_le_iff₀ (by linarith)] at hM
        exact hM
      push_cast
      nlinarith) fun q h0 h1 => by linarith [hsep q h0 h1]
  let wt : Fin (2 * r + 1) → ℕ := Fin.cons W w
  obtain ⟨A, hA⟩ : ∃ A, A = a * (∑ t, (w t : ℝ) * ((t.1 + 1 : ℕ) / r)) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]; exact mul_nonneg ha0 (sum_nonneg fun t _ => by positivity)
  have hwt : ∑ t, (wt t : ℝ) = W + ∑ t, (w t : ℝ) := by
    rw [Fin.sum_univ_succ]; simp only [wt, Fin.cons_zero, Fin.cons_succ]
  have hBA : B = ∑ t, (w t : ℝ) - A := by
    rw [hB, hA, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by ring
  obtain ⟨ε, hε, hH⟩ := host_cover (n := 2 * r) (m := m) (K := r * (m + 1)) (w := wt) (by omega)
    hA0 (g := γ / 2) (B := W + (B - γ + 2 * (γ / 4))) (by linarith)
    (by rw [hwt, hBA]; linarith) hfill
  obtain ⟨H⟩ := host_exists hm3 wt hW hε
  obtain ⟨U, hU, hUc⟩ := H.exists_vcover (K := r * (m + 1))
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, H.graph (r * (m + 1)),
    H.graph_simple (by omega), H.graph_noTwoCycle (by omega), ?_⟩
  refine lt_of_le_of_lt ?_ ((hH H U hU).trans_le hUc)
  have h1 := H.nuStar_graph_le (K := r * (m + 1)) (by omega) (Nat.mul_pos hr (Nat.succ_pos m))
  have h2 := (H.graph (r * (m + 1))).nuStar_nonneg (k := m + 1) (w := fun _ => 1) (Nat.succ_pos m)
    fun _ => zero_le_one
  have h3 : ∑ t, (wt t : ℝ) * t.val = r * ∑ t, (w t : ℝ) * ((t.1 + 1 : ℕ) / r) := by
    rw [Fin.sum_univ_succ, mul_sum]
    simp only [wt, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Nat.cast_zero, mul_zero, zero_add,
      Fin.val_succ]
    exact sum_congr rfl fun t _ => by field_simp
  have hk0 : (0 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
  calc c * (m + 1 : ℕ) * (H.graph (r * (m + 1))).nuStar (m + 1) (fun _ => 1)
      ≤ a * (m + 1 : ℕ) * (H.graph (r * (m + 1))).nuStar (m + 1) (fun _ => 1) := by gcongr
    _ ≤ a * (m + 1 : ℕ) * (Fintype.card H.X * H.d * (∑ t, (wt t : ℝ) * t.val) /
          (r * (m + 1) : ℕ)) := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha0 hk0.le)
    _ = A * (Fintype.card H.X * H.d) := by
        rw [h3, hA, Nat.cast_mul]
        field_simp

/-- `C_k / k → c*`. -/
theorem tendsto_bestFactor :
    Filter.Tendsto (fun k : ℕ => bestFactor k / k) Filter.atTop (nhds cStar) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨b, hcb, hb⟩ := exists_between hc
    obtain ⟨k₀, h⟩ := sharp hb
    filter_upwards [Filter.eventually_ge_atTop (max k₀ 2)] with k hk
    have hk2 : 2 ≤ k := (le_max_right _ _).trans hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    refine hcb.trans_le ?_
    rw [le_div_iff₀ hk0]
    refine le_csInf ⟨_, isFactor_cStar hk2⟩ fun C hC => ?_
    obtain ⟨V, A, _, _, _, G, h1, -, h2⟩ := h k ((le_max_left _ _).trans hk)
    have h3 := h2.trans_le (hC.2 V A G h1)
    have h4 := G.nuStar_nonneg (k := k) (w := fun _ => 1) (by omega) fun _ => zero_le_one
    by_contra hcon
    push Not at hcon
    exact absurd (mul_le_mul_of_nonneg_right hcon.le h4) (not_le.2 h3)
  · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    refine lt_of_le_of_lt ?_ hc
    rw [div_le_iff₀ hk0]
    exact bestFactor_le hk

end YusterSharp
