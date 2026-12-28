module

public import FixedProof.Corner.MainDescA
public import FixedProof.Corner.CalcTan

@[expose] public section

/-! The sharp row facts of `IfRow` in one record, every constant at most `B`, and their form at a node of the tree. -/
set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ}

/-- the sharp facts, all constants at most `B` -/
structure Sh (B : ℝ) (P : Dat r) : Prop where
  chord : ∃ b, 1 ≤ b ∧ b ≤ B ∧ ∀ s D, P.Win s D → P.Win (s + 1) D → ∀ z l, P.Rk s z → P.Rk s (z - l) → 0 ≤ l → l ≤ 1 + 1 / P.w →
    |P.Hc s D l z - (1 - l) * P.H s D z + P.h * l * (1 - l)| ≤ b * P.et * P.h * l * |1 - l| + b * P.chi
  Q : ∃ b, 1 ≤ b ∧ b ≤ B ∧ ∀ s D u v z l, P.Row s D u v z l → -(P.chi * P.W s D z) ≤ P.Qrow s D u z ∧
    (1 / (s : ℝ) + 1 / ((P.n - s : ℕ) : ℝ)) / P.v * P.Qrow s D u z ≤ (1 + b * P.et) * (1 - l) * P.W s D z + b * P.chi * P.W s D z
  raise : ∃ b, 1 ≤ b ∧ b ≤ B ∧ ∀ s D u v z l, P.Row s D u v z l → ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ P.h → P.Win s (D + Δ) →
    (∀ z', P.Rk s z' → P.F s (D + Δ) z' = ∑ j ∈ range (s + 1), P.W s (D + Δ) j * u j →
      z + (1 - b * P.et) * (Δ / (P.v * ((P.n - s : ℕ) : ℝ))) * (P.Qrow s D u z / P.W s D z) - b * P.chi ≤ z') ∧
    (∀ y', P.Rk s y' → P.F s (D + Δ) y' = ∑ j ∈ range (s + 1), P.W s (D + Δ) j * v j → z - l - b * P.chi ≤ y')
  T : ∃ b, 1 ≤ b ∧ b ≤ B ∧ ∀ s D u v z l, P.Row s D u v z l → ∀ X, P.RowX s D u v X →
    |X - z - P.Hc s D l z| ≤ b * P.et * P.h * l + b * P.chi ∧ |X - z - P.Hc s D l z| ≤ b * P.h * |1 - l| + b * P.chi ∧
    X - z - P.Hc s D l z ≤ (2 + b * P.et) * (P.h / (P.v * ((P.n - s : ℕ) : ℝ))) * (P.Qrow s D u z / P.W s D z)
      + b * P.et * P.h * |1 - l| + b * P.chi
  tan : ∃ b, 1 ≤ b ∧ b ≤ B ∧ ∀ s D, P.Win s D → P.Win (s + 1) D → ∀ z₀, P.Rk s z₀ → ∃ sl : ℝ, |sl| ≤ b / P.w ∧ ∀ z, P.Rk s z →
      P.H s D z ≤ P.H s D z₀ + sl * ((z + P.H s D z) - (z₀ + P.H s D z₀)) + P.chi

theorem sh (r : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ Ev r (Sh B) := by
  obtain ⟨C₁, h1, e1⟩ := chord r
  obtain ⟨C₂, h2, e2⟩ := row_Q r
  obtain ⟨C₃, h3, e3⟩ := row_raise r
  obtain ⟨C₄, h4, e4⟩ := row_T r
  obtain ⟨C₅, h5, e5⟩ := H_tan r
  exact ⟨C₁ + C₂ + C₃ + C₄ + C₅, by linarith, ((((e1.and e2).and e3).and e4).and e5).imp fun P ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ =>
    ⟨⟨C₁, h1, by linarith, e1⟩, ⟨C₂, h2, by linarith, e2⟩, ⟨C₃, h3, by linarith, e3⟩, ⟨C₄, h4, by linarith, e4⟩,
      ⟨C₅, h5, by linarith, e5⟩⟩⟩

namespace Dat
/-- `𝒬/(v N W)` of row `i`, the normalised first moment of its section without the last label -/
noncomputable def yq (P : Dat r) (x : Nd r) (i : Fin r) : ℝ :=
  P.Qrow (x.m - 1) x.D (prop (x.m - 1) (minus (x.m - 1) (x.S i))) (P.zz x i) / P.W (x.m - 1) x.D (P.zz x i) /
    (P.v * ((P.n - (x.m - 1) : ℕ) : ℝ))
/-- the row error `T` -/
noncomputable def TT (P : Dat r) (x : Nd r) (i : Fin r) : ℝ := P.XX x i - P.zz x i - P.Hc (x.m - 1) x.D (P.ll x i) (P.zz x i)
end Dat

/-- the bound for all relative errors -/
noncomputable def era (B C δ : ℝ) : ℝ := 8 * (B + C) * δ
/-- the bound for all absolute errors -/
noncomputable def erz (B C : ℝ) (P : Dat r) : ℝ := 4 * (B + C) * P.chi

namespace Env
variable {δ C B κ : ℝ} {P : Dat r} (E : Env δ C P) (S : Sh B P)
include E

theorem chi_dh : P.chi ≤ δ * P.h := by
  have h1 := E.N.chi_le 1 (by norm_num)
  rw [pow_one, ← one_div] at h1
  exact h1.trans E.N.inv_w'

include S in
theorem B1 : 1 ≤ B := by obtain ⟨b, h1, h2, -⟩ := S.Q; linarith

include S in
theorem erz_le : 0 ≤ erz B C P ∧ erz B C P ≤ era B C δ := by
  have := E.B1 S; have := E.C0; have := E.N.chi0
  have h1 : P.chi ≤ δ := E.chi_dh.trans (mul_le_of_le_one_right E.N.d0.le (by linarith [E.N.hle, E.N.d1]))
  unfold erz era
  have : 4 * (B + C) * P.chi ≤ 4 * (B + C) * δ := by gcongr
  have : 0 ≤ 4 * (B + C) * δ := by have := E.N.d0; positivity
  exact ⟨by positivity, by linarith⟩

/-- `s/n` is at most about `1/2` -/
theorem sn {s : ℕ} {D : ℝ} (hw : P.Win s D) : (0:ℝ) < s ∧ (0:ℝ) < P.n ∧ (s:ℝ) / P.n ≤ 1 / 2 + 3 * δ ∧
    ((P.n - s : ℕ) : ℝ) = P.n - s ∧ 100 ≤ ((P.n - s : ℕ) : ℝ) * P.v ∧ (0:ℝ) < P.n - s := by
  have N := E.N
  have d0 := N.d0; have d1 := N.d1
  have w0 := N.w0; have n0 := P.n0
  obtain ⟨h1, -, h3, -⟩ := E.room hw
  have hle : s ≤ P.n := by have : (s:ℝ) ≤ P.n := by linarith
                           exact_mod_cast this
  obtain ⟨a1, a2⟩ := abs_le.mp hw.1
  have e1 : P.et * P.w ≤ δ * P.w := mul_le_mul_of_nonneg_right N.et1 w0.le
  have e2 : δ * P.w ≤ 1 / 100 * P.w := mul_le_mul_of_nonneg_right d1 w0.le
  have s0 : (0:ℝ) < s := by linarith
  refine ⟨s0, n0, ?_, Nat.cast_sub hle, ?_, h3⟩
  · rw [div_le_iff₀ n0]
    have b1 : (1 + 2 * δ) * P.w ≤ (1 + 2 * δ) * ((1 / 2 + δ) * P.n) := mul_le_mul_of_nonneg_left N.wn (by linarith)
    have b2 : (1 + 2 * δ) * ((1 / 2 + δ) * P.n) ≤ (1 / 2 + 3 * δ) * P.n := by
      rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ n0.le
      have := mul_le_mul_of_nonneg_right d1 d0.le
      linarith
    linarith
  · rw [Nat.cast_sub hle]
    have hr := P.r0
    have b1 : P.w / 2 ≤ P.n - s := by
      have := N.nw
      linarith
    have b2 := N.vr
    have b3 : 1000 * r ≤ P.w := by
      have c1 : 1000 * r * 1 * δ ≤ 1000 * r * C * δ := by have := E.K.C1; gcongr
      have c2 := E.hd
      have c3 := N.w1
      have c4 : 1000 * r * (δ * P.w) ≤ 1 * P.w := by
        have := mul_le_mul_of_nonneg_right (c1.trans c2) w0.le; linarith
      have := mul_le_mul_of_nonneg_left c3 (show (0:ℝ) ≤ 1000 * r by positivity)
      linarith
    calc (100:ℝ) ≤ P.w / 2 * (1 / (4 * r)) := by
          rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]; linarith
      _ ≤ _ := mul_le_mul b1 b2 (by positivity) h3.le

variable {x : Nd r} (hx : P.Ok x)
include hx

include S in
/-- the bounds of Lemma 10(c), 11(a), 11(e) at a node, `a = era`, `ζ = erz` -/
theorem rowA (he : era B C δ ≤ 1) (i : Fin r) : 
    P.XX x i ≤ P.zz x i + (1 - P.ll x i) * P.H (x.m - 1) x.D (P.zz x i) - P.h * (P.ll x i * (1 - P.ll x i))
      + era B C δ * P.h * (P.ll x i * |1 - P.ll x i|) + P.TT x i + erz B C P ∧
    P.TT x i ≤ era B C δ * P.h * P.ll x i + erz B C P ∧
    P.TT x i ≤ (2 + era B C δ) * (P.h * P.yq x i) + era B C δ * P.h * |1 - P.ll x i| + erz B C P ∧
    -P.chi ≤ P.yq x i ∧ P.yq x i ≤ (1 / 2 + era B C δ) * (1 - P.ll x i) + erz B C P := by
  obtain ⟨s, hs⟩ : ∃ s, x.m = s + 1 := ⟨x.m - 1, by have := hx.m1; omega⟩
  have hs1 : x.m - 1 = s := by omega
  obtain ⟨hR, hX⟩ := E.node hx hs i
  obtain ⟨hw, hw'⟩ := E.win_ok hx hs
  obtain ⟨l0, l1⟩ := E.ll_mem hx i
  have N := E.N
  have C1 := E.K.C1; have B1 := E.B1 S
  have χ0 := N.chi0; have h0 := N.h0; have et0 := N.et0; have d0 := N.d0; have w0 := N.w0
  have v0 := N.v1.1
  have hW := E.K.Wpos hw hR.rz
  obtain ⟨s0, n0, snl, hcast, Nv, ns0⟩ := E.sn hw
  have hκ : ∀ {b : ℝ}, 1 ≤ b → b ≤ B → b * P.et ≤ era B C δ := fun {b} b1 b2 => by
    unfold era
    have : b * P.et ≤ (B + C) * δ := mul_le_mul (by linarith) N.et1 et0.le (by linarith)
    have : 0 ≤ (B + C) * δ := by positivity
    linarith
  have hz : ∀ {b : ℝ}, 1 ≤ b → b ≤ B → b * P.chi ≤ erz B C P := fun {b} b1 b2 => by
    unfold erz
    have : b * P.chi ≤ (B + C) * P.chi := by gcongr; linarith
    have : 0 ≤ (B + C) * P.chi := by positivity
    linarith
  have l2 : P.ll x i ≤ 1 + 1 / P.w := by
    refine l1.trans ?_
    have a1 := N.chi_w 1 (by norm_num)
    have a2 : C ≤ P.w := by
      have : C * δ ≤ 1 := by linarith [E.Cd]
      have := mul_le_mul_of_nonneg_right this w0.le
      have := mul_le_mul_of_nonneg_left N.w1 E.C0.le
      linarith
    have : C * P.chi ≤ P.w * (1 / P.w * (P.w ^ 1)⁻¹) := mul_le_mul a2 a1 χ0.le w0.le
    have e : P.w * (1 / P.w * (P.w ^ 1)⁻¹) = 1 / P.w := by field_simp
    linarith
  obtain ⟨b₁, b1, b1', hch⟩ := S.chord
  obtain ⟨b₂, b2, b2', hQ⟩ := S.Q
  obtain ⟨b₄, b4, b4', hT⟩ := S.T
  have hch := hch s x.D hw hw' (P.zz x i) (P.ll x i) hR.rz hR.rl l0 l2
  obtain ⟨q1, q2⟩ := hQ _ _ _ _ _ _ hR
  obtain ⟨t1, -, t3⟩ := hT _ _ _ _ _ _ hR _ hX
  have hTT : P.TT x i = P.XX x i - P.zz x i - P.Hc s x.D (P.ll x i) (P.zz x i) := by unfold Dat.TT; rw [hs1]
  have hy : P.yq x i = P.Qrow s x.D (prop s (minus s (x.S i))) (P.zz x i) / P.W s x.D (P.zz x i) / (P.v * ((P.n - s : ℕ) : ℝ)) := by
    unfold Dat.yq; rw [hs1]
  rw [← hTT] at t1 t3
  rw [hs1]
  set Q := P.Qrow s x.D (prop s (minus s (x.S i))) (P.zz x i) with hQd
  set W := P.W s x.D (P.zz x i) with hWd
  set l := P.ll x i with hl
  have ab := abs_nonneg (1 - l)
  have hN : 0 < P.v * ((P.n - s : ℕ) : ℝ) := by linarith
  have y0 : -P.chi ≤ P.yq x i := by
    rw [hy, le_div_iff₀ hN, le_div_iff₀ hW]
    have : P.chi * W * 1 ≤ P.chi * W * (P.v * ((P.n - s : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  refine ⟨?_, ?_, ?_, y0, ?_⟩
  · have c1 := (abs_le.mp hch).2
    have c2 : b₁ * P.et * P.h * l * |1 - l| ≤ era B C δ * P.h * (l * |1 - l|) := by
      have := mul_le_mul_of_nonneg_right (hκ b1 b1') (show 0 ≤ P.h * (l * |1 - l|) by positivity)
      linarith
    have := hz b1 b1'
    linarith
  · have c1 := (abs_le.mp t1).2
    have := mul_le_mul_of_nonneg_right (hκ b4 b4') (show 0 ≤ P.h * l by positivity)
    have := hz b4 b4'
    linarith
  · have := mul_le_mul_of_nonneg_right (hκ b4 b4') (show 0 ≤ P.h * |1 - l| by positivity)
    have := hz b4 b4'
    have e : (2 + b₄ * P.et) * (P.h / (P.v * ((P.n - s : ℕ) : ℝ))) * (Q / W) = (2 + b₄ * P.et) * (P.h * P.yq x i) := by
      rw [hy]; ring
    rw [e] at t3
    have k0 : 0 ≤ (era B C δ - b₄ * P.et) * P.h := mul_nonneg (by linarith [hκ b4 b4']) h0.le
    have k1 : (era B C δ - b₄ * P.et) * P.h ≤ 1 * 1 :=
      mul_le_mul (by have : 0 ≤ b₄ * P.et := by positivity
                     linarith) (by linarith [N.hle, N.d1]) h0.le zero_le_one
    have k2 := mul_le_mul_of_nonneg_left y0 k0
    have k3 := mul_le_mul_of_nonneg_right k1 χ0.le
    have k4 : b₄ * P.chi + P.chi ≤ erz B C P := by
      unfold erz
      have : b₄ * P.chi ≤ B * P.chi := by gcongr
      have : 1 * P.chi ≤ C * P.chi := by gcongr
      have : 0 ≤ (B + C) * P.chi := by positivity
      linarith
    linarith
  · -- `y = (s/n) (1/s + 1/N) Q / (v W)`
    have e : P.yq x i = s / P.n * ((1 / (s : ℝ) + 1 / ((P.n - s : ℕ) : ℝ)) / P.v * Q / W) := by
      rw [hy, hcast]; field_simp; ring
    have c1 : (1 / (s : ℝ) + 1 / ((P.n - s : ℕ) : ℝ)) / P.v * Q / W ≤ (1 + b₂ * P.et) * (1 - l) + b₂ * P.chi := by
      rw [div_le_iff₀ hW]; linarith
    have sn0 : 0 ≤ (s:ℝ) / P.n := by positivity
    have c2 : (0:ℝ) ≤ 1 - l + C * P.chi := by linarith
    have c3 : (1 + b₂ * P.et) * (1 - l) ≤ (1 + b₂ * P.et) * (1 - l + C * P.chi) :=
      mul_le_mul_of_nonneg_left (by have : 0 ≤ C * P.chi := by positivity
                                    linarith) (by positivity)
    have c4 : 1 + b₂ * P.et ≤ 1 + B * δ := by have := mul_le_mul b2' N.et1 et0.le (by linarith); linarith
    have d2 : (1 / 2 + 3 * δ) * (1 + B * δ) ≤ 1 / 2 + era B C δ := by
      unfold era
      have h1 : δ * (B * δ) ≤ 1 / 100 * (B * δ) := mul_le_mul_of_nonneg_right N.d1 (by positivity)
      have h2 : 1 * δ ≤ C * δ := mul_le_mul_of_nonneg_right C1 d0.le
      have h3 : 1 * δ ≤ B * δ := mul_le_mul_of_nonneg_right B1 d0.le
      linarith
    have sn1 : (s:ℝ) / P.n ≤ 1 := by linarith [N.d1]
    have era0 : 0 ≤ era B C δ := by unfold era; positivity
    have era1 : era B C δ ≤ 8 * (B + C) * δ := le_rfl
    rw [e]
    calc _ ≤ s / P.n * ((1 + B * δ) * (1 - l + C * P.chi) + B * P.chi) := by
          refine mul_le_mul_of_nonneg_left (c1.trans (add_le_add (c3.trans ?_) ?_)) sn0
          · exact mul_le_mul_of_nonneg_right c4 c2
          · gcongr
      _ = s / P.n * (1 + B * δ) * (1 - l + C * P.chi) + s / P.n * (B * P.chi) := by ring
      _ ≤ (1 / 2 + 3 * δ) * (1 + B * δ) * (1 - l + C * P.chi) + 1 * (B * P.chi) := by gcongr
      _ ≤ (1 / 2 + era B C δ) * (1 - l + C * P.chi) + 1 * (B * P.chi) := by gcongr
      _ ≤ _ := by
          have c5 : (1 / 2 + era B C δ) * (C * P.chi) ≤ 2 * (C * P.chi) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have c6 : erz B C P = 4 * (B * P.chi) + 4 * (C * P.chi) := by unfold erz; ring
          have : 0 ≤ B * P.chi := by positivity
          have : 0 ≤ C * P.chi := by positivity
          rw [c6]; linarith

include S in
/-- the radii at the children, from below (Lemma 11(c)) -/
theorem child_low (he : era B C δ ≤ 1) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) (i l : Fin r) :
    (if l = i then P.zz x l - P.ll x l else P.zz x l + (1 - era B C δ) * (κ * P.h * P.pp x) * P.yq x l) - erz B C P ≤
      P.XX (P.child κ x i) l := by
  obtain ⟨s, hs⟩ : ∃ s, x.m = s + 1 := ⟨x.m - 1, by have := hx.m1; omega⟩
  have hs1 : x.m - 1 = s := by omega
  have hR := (E.node hx hs l).1
  obtain ⟨d1, d2, hw⟩ := E.child_D hx hκ hκ1 i
  obtain ⟨-, c2, c3⟩ := E.child_X hx hκ hκ1 i l
  have N := E.N
  have C1 := E.K.C1; have B1 := E.B1 S
  have χ0 := N.chi0; have h0 := N.h0; have et0 := N.et0; have d0 := N.d0
  obtain ⟨p0, -⟩ := E.pp_mem hx
  have p2 := E.pp2 hx
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = κ * P.h * P.pp x := ⟨_, rfl⟩
  have hD : (P.child κ x i).D = x.D + Δ := by rw [hΔ]; rfl
  have Δ0 : 0 ≤ Δ := by rw [hΔ]; positivity
  have Δh : Δ ≤ P.h := by linarith
  have Δ1 : Δ ≤ 1 := by linarith [N.hle, N.d1]
  rw [hs1, hD] at hw c3
  rw [hs1] at c2
  obtain ⟨b₃, b3, b3', hr⟩ := S.raise
  obtain ⟨r1, r2⟩ := hr _ _ _ _ _ _ hR Δ Δ0 Δh hw
  have hy : P.yq x l = P.Qrow s x.D (prop s (minus s (x.S l))) (P.zz x l) / P.W s x.D (P.zz x l) / (P.v * ((P.n - s : ℕ) : ℝ)) := by
    unfold Dat.yq; rw [hs1]
  obtain ⟨-, -, -, y0, -⟩ := E.rowA S hx he l
  have hS : (P.child κ x i).S l = if l = i then plus s (x.S l) else minus s (x.S l) := by
    change (if l = i then plus (x.m - 1) (x.S l) else minus (x.m - 1) (x.S l)) = _
    rw [hs1]
  have mz : B * P.chi + P.chi ≤ erz B C P := by
    unfold erz
    have : 1 * P.chi ≤ C * P.chi := by gcongr
    have : 0 ≤ (B + C) * P.chi := by positivity
    linarith
  have mb : b₃ * P.chi ≤ B * P.chi := by gcongr
  rw [← hΔ]
  rw [hS] at c3
  by_cases hli : l = i
  · rw [ite_eq_left hli] at c3 ⊢
    rw [mass_eq P s _ (T := plus s (x.S l)) (filter_subset _ _)] at c3
    have := r2 _ c2 c3
    linarith
  · rw [ite_eq_right hli] at c3 ⊢
    rw [mass_eq P s _ (T := minus s (x.S l)) (filter_subset _ _)] at c3
    have h1 := r1 _ c2 c3
    have e : (1 - b₃ * P.et) * (Δ / (P.v * ((P.n - s : ℕ) : ℝ))) *
        (P.Qrow s x.D (prop s (minus s (x.S l))) (P.zz x l) / P.W s x.D (P.zz x l)) = (1 - b₃ * P.et) * Δ * P.yq x l := by
      rw [hy]; ring
    rw [e] at h1
    have k1 : b₃ * P.et ≤ era B C δ := by
      unfold era
      have : b₃ * P.et ≤ (B + C) * δ := mul_le_mul (by linarith) N.et1 et0.le (by linarith)
      have : 0 ≤ (B + C) * δ := by positivity
      linarith
    have k2 : 0 ≤ b₃ * P.et := by positivity
    have k3 : (era B C δ - b₃ * P.et) * Δ ≤ 1 * 1 := mul_le_mul (by linarith) Δ1 Δ0 zero_le_one
    have k4 : 0 ≤ (era B C δ - b₃ * P.et) * Δ := mul_nonneg (by linarith) Δ0
    have k5 : -P.chi ≤ (era B C δ - b₃ * P.et) * Δ * P.yq x l := by
      have a1 := mul_le_mul_of_nonneg_left y0 k4
      have a2 := mul_le_mul_of_nonneg_right k3 χ0.le
      linarith
    linarith

include S in
/-- the mean radius of row `l` at the children, from below -/
theorem mean_low (he : era B C δ ≤ 1) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) (l : Fin r) :
    P.zz x l - P.pr x l * P.ll x l + (1 - P.pr x l) * ((1 - era B C δ) * (κ * P.h * P.pp x) * P.yq x l) - erz B C P ≤
      ∑ i, P.pr x i * P.XX (P.child κ x i) l := by
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (E.child_low S hx he hκ hκ1 i l) (E.pr_nonneg hx i))
  obtain ⟨I, hI⟩ : ∃ I, I = (1 - era B C δ) * (κ * P.h * P.pp x) * P.yq x l := ⟨_, rfl⟩
  rw [← hI]
  have e : ∀ i, P.pr x i * ((if l = i then P.zz x l - P.ll x l else P.zz x l + I) - erz B C P) =
      (P.zz x l + I - erz B C P) * P.pr x i - if l = i then P.pr x i * (P.ll x l + I) else 0 := fun i => by split_ifs <;> ring
  simp_rw [e]
  rw [sum_sub_distrib, ← mul_sum, pr_sum, Finset.sum_ite_eq, ite_eq_left (mem_univ l)]
  ring

end Env
end Corner
