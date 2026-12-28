module

public import FixedProof.Corner.MainNice
public import FixedProof.Corner.DescBFacts
public import FixedProof.Corner.CalcJb

@[expose] public section

/-! The facts of the local calculus with one constant `C` for all, and first consequences. -/
open Finset
namespace Corner
open LargeT
variable {r : ℕ}

structure Cal (C : ℝ) (P : Dat r) : Prop where
  C1 : 1 ≤ C
  Wpos : ∀ {m D}, P.Win m D → ∀ {z}, P.Rk m z → 0 < P.W m D z
  Fstep : ∀ {m D}, P.Win m D → ∀ {z}, P.Rk m z → |P.F m D z - P.F m D (z - 1) - P.W m D z| ≤ P.chi * P.W m D z
  low : ∀ {m D}, P.Win m D → ∀ {z}, P.Rk m z →
    ∑ j ∈ (range (m + 1)).filter (fun j : ℕ => (j : ℝ) < z - P.et * P.t), P.W m D j ≤ P.chi * P.W m D z
  Fd : ∀ {m D}, P.Win m D → ∀ {z}, P.Rk m z → DifferentiableAt ℝ (P.F m D) z ∧
    |deriv (P.F m D) z / P.W m D z - 1| ≤ C * P.et
  LF : ∀ {m D}, P.Win m D → ∀ {z}, P.Rk m z → |P.L * P.F m D z / P.W m D z - 1| ≤ C * P.et
  conc : ∀ {m D}, P.Win m D → ∀ {z}, P.Rk m z → DifferentiableAt ℝ (deriv fun y => Real.log (P.F m D y)) z ∧
    1 / (C * P.w) ≤ -deriv (deriv fun y => Real.log (P.F m D y)) z
  mono : ∀ {m D}, P.Win m D → StrictMonoOn (P.F m D) (Set.Icc (P.x m - 3 * P.et * P.t) (P.x m + 3 * P.et * P.t))
  near : ∀ {m m' D D'}, P.Win m D → P.Win m' D' → (m' = m ∨ m' = m + 1 ∨ m = m' + 1) → D ≤ D' → D' ≤ D + P.h →
    ∀ {z z'}, P.Rk m z → |z' - z| ≤ 3 → |P.W m' D' z' / P.W m D z - 1| ≤ C * P.et
  Hs : ∀ {s D}, P.Win s D → ∀ {z}, P.Rk s z → P.F (s + 1) D (z + P.H s D z) = P.F s D z
  H1 : ∀ {s D}, P.Win s D → ∀ {z}, P.Rk s z → |P.H s D z - 1 / r| ≤ C * P.et * P.h
  H2 : ∀ {s D}, P.Win s D → ∀ {z}, P.Rk s z → ∀ {z'}, P.Rk s z' → |P.H s D z - P.H s D z'| ≤ C * |z - z'| / P.w
  g1 : ∀ {s D}, P.Win s D → P.Win (s + 1) D → P.h / (C * P.w) ≤ P.g s D - P.g (s + 1) D ∧
    P.g s D - P.g (s + 1) D ≤ C * P.h / P.w
  g2 : ∀ {s D D'}, P.Win s D → P.Win s D' → D ≤ D' → 0 ≤ P.g s D - P.g s D' ∧ P.g s D - P.g s D' ≤ C * (D' - D) / P.w
  J0 : |(P.J P.d : ℝ) - P.w| ≤ C * (P.w * P.h + 1 / P.h)
  J1 : ∀ {D : ℝ}, P.d ≤ D → D ≤ P.d + P.ep * P.t → 1 ≤ P.J D ∧ P.J D ≤ P.J P.d ∧ ∀ {s}, P.Win s D →
      (0 ≤ P.g s D ↔ s + 1 ≤ P.J D) ∧
      (P.J D + 2 ≤ s + 1 → P.h * ((s : ℝ) + 1 - P.J D) / (C * P.w) ≤ P.G s D) ∧
      (P.J D < s + 1 → 0 ≤ P.G s D ∧ P.G s D ≤ C * P.h * ((s : ℝ) + 1 - P.J D) / P.w ∧
        0 ≤ P.B (s + 1) D - P.x (s + 1) ∧ P.B (s + 1) D - P.x (s + 1) ≤ C * P.h * ((s : ℝ) + 1 - P.J D) ^ 2 / P.w)
  row : ∀ {s D u v z l}, P.Row s D u v z l → 0 ≤ l ∧ l ≤ 1 + C * P.chi ∧
    (∃ k : ℤ, |z - k| ≤ C * (P.w * |1 - l| + P.chi)) ∧
    (∀ X, P.RowX s D u v X → |X - z - (1 - l) * P.H s D z| ≤ C * P.h * min l |1 - l| + C * P.chi) ∧
    (∀ D', D ≤ D' → D' ≤ D + P.h →
      (∃ z', |z' - z| ≤ C * (D' - D) * |1 - l| + C * P.chi ∧ P.F s D' z' = ∑ j ∈ range (s + 1), P.W s D' j * u j) ∧
      (∃ y', |y' - (z - l)| ≤ C * (D' - D) * |1 - l| + C * P.chi ∧
        P.F s D' y' = ∑ j ∈ range (s + 1), P.W s D' j * v j)) ∧
    (∀ (K : ℕ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 / 4 → |z - K| ≤ δ →
      1 - u K ≤ C * (P.w * |1 - l| + δ + P.chi) ∧ (1 ≤ K → 1 - v (K - 1) ≤ C * (P.w * |1 - l| + δ + P.chi)))

/-- raising `D` moves the envelope little -/
def BR (κ C : ℝ) (P : Dat r) : Prop := ∀ p D : ℝ, 0 ≤ p → p ≤ 2 → P.d ≤ D → D ≤ P.d + P.ep * P.t → ∀ s, P.Win s D →
    |P.B s (D + κ * P.h * p) - P.B s D| ≤ C * p * P.G s D

set_option maxRecDepth 4000 in
theorem cal (r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ Ev r (Cal C) := by
  obtain ⟨C₁, h1, e1⟩ := W_facts r
  obtain ⟨C₂, h2, e2⟩ := W_near r
  obtain ⟨C₃, h3, e3⟩ := H_facts r
  obtain ⟨c₄, C₄, k4, h4, e4⟩ := g_facts r
  obtain ⟨c₅, C₅, k5, h5, e5⟩ := J_facts r
  obtain ⟨C₆, h6, e6⟩ := row_facts r
  have k4' : 0 < 1 / c₄ := by positivity
  have k5' : 0 < 1 / c₅ := by positivity
  obtain ⟨C, hC⟩ : ∃ C, C = C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + 1 / c₄ + 1 / c₅ := ⟨_, rfl⟩
  have m1 : C₁ ≤ C := by linarith
  have m2 : C₂ ≤ C := by linarith
  have m3 : C₃ ≤ C := by linarith
  have m4 : C₄ ≤ C := by linarith
  have m5 : C₅ ≤ C := by linarith
  have m6 : C₆ ≤ C := by linarith
  have m7 : 1 / C ≤ c₄ := by rw [one_div_le (by linarith) k4]; linarith
  have m8 : 1 / C ≤ c₅ := by rw [one_div_le (by linarith) k5]; linarith
  have C0 : 0 < C := by linarith
  clear hC
  refine ⟨C, by linarith, ((((((e1.and e2).and e3).and e4).and e5).and e6).and ((F_mono r).and
    (nice r (δ := 1 / 100) (by norm_num) le_rfl))).imp fun P ⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7, N⟩ => ?_⟩
  have w0 := N.w0
  have h0 := N.h0
  have et0 := N.et0
  have χ0 : 0 < P.chi := N.chi_pos
  have xm : ∀ {c x : ℝ}, 1 / C ≤ c → 0 ≤ x → x / (C * P.w) ≤ c * x / P.w := fun {c x} hc hx => by
    have : x / (C * P.w) = 1 / C * x / P.w := by field_simp
    rw [this]; gcongr
  refine ⟨by linarith, fun hw _ hz => (e1 _ _ hw _ hz).1, fun hw _ hz => (e1 _ _ hw _ hz).2.1,
    fun hw _ hz => (e1 _ _ hw _ hz).2.2.1, fun hw _ hz => ⟨(e1 _ _ hw _ hz).2.2.2.1, (e1 _ _ hw _ hz).2.2.2.2.1.trans (by gcongr)⟩,
    fun hw _ hz => (e1 _ _ hw _ hz).2.2.2.2.2.1.trans (by gcongr), fun hw _ hz => ⟨(e1 _ _ hw _ hz).2.2.2.2.2.2.1, ?_⟩,
    fun hw => e7 _ _ hw, fun hw hw' hm hD hD' _ _ hz hz' => (e2 _ _ _ _ hw hw' hm hD hD' _ _ hz hz').trans (by gcongr),
    fun hw _ hz => (e3 _ _ hw _ hz).1, fun hw _ hz => (e3 _ _ hw _ hz).2.1.trans (by gcongr),
    fun hw _ hz _ hz' => ((e3 _ _ hw _ hz).2.2 _ hz').trans (by gcongr), fun hw hw' => ⟨?_, ?_⟩, fun hw hw' hD => ⟨?_, ?_⟩,
    e5.1.trans (by gcongr), ?_, ?_⟩
  · refine le_trans ?_ (e1 _ _ hw _ hz).2.2.2.2.2.2.2.1
    gcongr
  · exact (xm m7 h0.le).trans (e4.1 _ _ hw hw').1
  · exact (e4.1 _ _ hw hw').2.trans (by gcongr)
  · exact (e4.2 _ _ _ hw hw' hD).1
  · refine (e4.2 _ _ _ hw hw' hD).2.trans ?_
    have := sub_nonneg.mpr hD
    gcongr
  · intro D hD hD'
    obtain ⟨q1, q2, q3⟩ := e5.2 D hD hD'
    refine ⟨q1, q2, fun {s} hw => ⟨(q3 s hw).1, fun hs => ?_, fun hs => ?_⟩⟩
    · refine le_trans ?_ ((q3 s hw).2.1 hs).1
      rw [mul_assoc c₅]
      refine xm m8 (mul_nonneg h0.le ?_)
      have : ((P.J D : ℕ) : ℝ) + 2 ≤ s + 1 := by exact_mod_cast hs
      linarith
    · obtain ⟨a1, a2, a3, a4⟩ := (q3 s hw).2.2 hs
      have : ((P.J D : ℕ) : ℝ) < s + 1 := by exact_mod_cast hs
      have h3 : 0 ≤ (s : ℝ) + 1 - P.J D := by linarith
      exact ⟨a1, a2.trans (by gcongr), a3, a4.trans (by gcongr)⟩
  · intro s D u v z l hrow
    obtain ⟨a1, a2, ⟨k, a3⟩, a4, a5, a6⟩ := e6 _ _ _ _ _ _ hrow
    refine ⟨a1, a2.trans (by gcongr), ⟨k, a3.trans ?_⟩, fun X hX => (a4 X hX).trans ?_, fun D' h1 h2 => ?_, fun K δ h1 h2 h3 => ?_⟩
    · have : 0 ≤ P.w * |1 - l| := by positivity
      gcongr
    · have : 0 ≤ min l |1 - l| := le_min a1 (abs_nonneg _)
      gcongr
    · obtain ⟨⟨z', b1, b2⟩, ⟨y', b3, b4⟩⟩ := a5 D' h1 h2
      have := sub_nonneg.mpr h1
      have e : C₆ * (D' - D) * |1 - l| + C₆ * P.chi ≤ C * (D' - D) * |1 - l| + C * P.chi := by gcongr
      exact ⟨⟨z', b1.trans e, b2⟩, ⟨y', b3.trans e, b4⟩⟩
    · have e : C₆ * (P.w * |1 - l| + δ + P.chi) ≤ C * (P.w * |1 - l| + δ + P.chi) := by gcongr
      exact ⟨(a6 K δ h1 h2 h3).1.trans e, fun hK => ((a6 K δ h1 h2 h3).2 hK).trans e⟩

theorem br (r : ℕ) : ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 1 ≤ C ∧ ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ → κ ≤ 1 → Ev r (BR κ C) := by
  obtain ⟨κ, C, hκ, hC, h⟩ := B_raise r
  refine ⟨κ, C, hκ, hC, fun κ' h1 h2 h3 => (h.and (J_facts r).choose_spec.choose_spec.2.2).imp fun P ⟨h, hJ⟩ p D p0 p2 hD hD' s hw => ?_⟩
  have := h κ' p D h1 h2 p0 p2 hD hD' s hw
  have hr := P.r3'
  have h0 := abs_nonneg (P.B s (D + κ' * P.h * p) - P.B s D)
  have hG : 0 ≤ P.G s D := by
    unfold Dat.G
    split
    · exact le_rfl
    · rename_i hg
      have h2 := (hJ.2 D hD hD').2.2 s hw
      have h4 := (h2.2.2 (by have := mt h2.1.mpr hg; omega)).1
      unfold Dat.G at h4; rwa [ite_eq_right hg] at h4
  have h5 : C * κ' * p * P.G s D ≤ C * p * P.G s D := by
    have : κ' * (C * p * P.G s D) ≤ 1 * (C * p * P.G s D) := by gcongr
    linarith
  have h6 : 3 * |P.B s (D + κ' * P.h * p) - P.B s D| ≤ r * |P.B s (D + κ' * P.h * p) - P.B s D| := by gcongr
  linarith

end Corner
