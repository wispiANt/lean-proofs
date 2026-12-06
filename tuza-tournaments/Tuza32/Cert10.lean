module

public import Tuza32.MarginLink
public import Tuza32.States10
public import Tuza32.CertR10

@[expose] public section

/-!
# Tuza 32, `n ≡ 10 (mod 12)`: the weights in closed form and their certificates

Generated coefficient certificates. `n = 12t + 22`, `d = 3t + 3` dipoles, `m = 6t + 10` pairs; `k = κ`, `e` the parity
of `a = |O| = 2d + 2κ + e`. `Wst t κq e` are the weights of the stable states (`SO = {1,2,3}`, `|Z| = κq`, used with
`κq = κ - 3` for `κ ≥ 3`); `Wk2 t` those of the `κ = 2` states (four star states, `Z = ∅`). Both are
proved below: `tab_*` proves they are the regrouped state sums of `States10.total_sum`;
`link_*` proves each certificate expression equals the CertR10 ratio `num/den`; `cert_*` covers the whole domain.
-/

open Finset Tuza32.Cert Tuza32.Spec

noncomputable section

namespace Tuza32.Margin.C10

open Tuza32.Margin

theorem wdip_0_0_0 (dq κ : ℚ) : wdip 0 0 dq κ 0 = (8 * F3 dq κ 0 + 24 * F3 dq κ 1 + 24 * F3 dq κ 2 + 8 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_0_0_1 (dq κ : ℚ) : wdip 0 0 dq κ 1 = (0 * F3 dq κ 0 + 0 * F3 dq κ 1 + 0 * F3 dq κ 2 + 0 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_0_0_2 (dq κ : ℚ) : wdip 0 0 dq κ 2 = (0 * F3 dq κ 0 + 0 * F3 dq κ 1 + 0 * F3 dq κ 2 + 0 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_0_0_3 (dq κ : ℚ) : wdip 0 0 dq κ 3 = (0 * F3 dq κ 0 + 0 * F3 dq κ 1 + 0 * F3 dq κ 2 + 0 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_1_1_0 (dq κ : ℚ) : wdip 1 1 dq κ 0 = (4 * F3 dq κ 0 + 8 * F3 dq κ 1 + 4 * F3 dq κ 2 + 0 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_1_1_1 (dq κ : ℚ) : wdip 1 1 dq κ 1 = (4 * F3 dq κ 0 + 16 * F3 dq κ 1 + 20 * F3 dq κ 2 + 8 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_1_1_2 (dq κ : ℚ) : wdip 1 1 dq κ 2 = (0 * F3 dq κ 0 + 0 * F3 dq κ 1 + 0 * F3 dq κ 2 + 0 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_1_1_3 (dq κ : ℚ) : wdip 1 1 dq κ 3 = (0 * F3 dq κ 0 + 0 * F3 dq κ 1 + 0 * F3 dq κ 2 + 0 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_2_2_0 (dq κ : ℚ) : wdip 2 2 dq κ 0 = (2 * F3 dq κ 0 + 2 * F3 dq κ 1 + 0 * F3 dq κ 2 + 0 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_2_2_1 (dq κ : ℚ) : wdip 2 2 dq κ 1 = (4 * F3 dq κ 0 + 12 * F3 dq κ 1 + 8 * F3 dq κ 2 + 0 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_2_2_2 (dq κ : ℚ) : wdip 2 2 dq κ 2 = (2 * F3 dq κ 0 + 10 * F3 dq κ 1 + 16 * F3 dq κ 2 + 8 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_2_2_3 (dq κ : ℚ) : wdip 2 2 dq κ 3 = (0 * F3 dq κ 0 + 0 * F3 dq κ 1 + 0 * F3 dq κ 2 + 0 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_2_1_0 (dq κ : ℚ) : wdip 2 1 dq κ 0 = (0 * F3 dq κ 0 + 0 * F3 dq κ 1 + 0 * F3 dq κ 2 + 0 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_2_1_1 (dq κ : ℚ) : wdip 2 1 dq κ 1 = (8 * F3 dq κ 0 + 16 * F3 dq κ 1 + 8 * F3 dq κ 2 + 0 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_2_1_2 (dq κ : ℚ) : wdip 2 1 dq κ 2 = (0 * F3 dq κ 0 + 8 * F3 dq κ 1 + 16 * F3 dq κ 2 + 8 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_2_1_3 (dq κ : ℚ) : wdip 2 1 dq κ 3 = (0 * F3 dq κ 0 + 0 * F3 dq κ 1 + 0 * F3 dq κ 2 + 0 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_3_3_0 (dq κ : ℚ) : wdip 3 3 dq κ 0 = (1 * F3 dq κ 0 + 0 * F3 dq κ 1 + 0 * F3 dq κ 2 + 0 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_3_3_1 (dq κ : ℚ) : wdip 3 3 dq κ 1 = (3 * F3 dq κ 0 + 6 * F3 dq κ 1 + 0 * F3 dq κ 2 + 0 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_3_3_2 (dq κ : ℚ) : wdip 3 3 dq κ 2 = (3 * F3 dq κ 0 + 12 * F3 dq κ 1 + 12 * F3 dq κ 2 + 0 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_3_3_3 (dq κ : ℚ) : wdip 3 3 dq κ 3 = (1 * F3 dq κ 0 + 6 * F3 dq κ 1 + 12 * F3 dq κ 2 + 8 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_3_2_0 (dq κ : ℚ) : wdip 3 2 dq κ 0 = (0 * F3 dq κ 0 + 0 * F3 dq κ 1 + 0 * F3 dq κ 2 + 0 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_3_2_1 (dq κ : ℚ) : wdip 3 2 dq κ 1 = (4 * F3 dq κ 0 + 4 * F3 dq κ 1 + 0 * F3 dq κ 2 + 0 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_3_2_2 (dq κ : ℚ) : wdip 3 2 dq κ 2 = (4 * F3 dq κ 0 + 16 * F3 dq κ 1 + 12 * F3 dq κ 2 + 0 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

theorem wdip_3_2_3 (dq κ : ℚ) : wdip 3 2 dq κ 3 = (0 * F3 dq κ 0 + 4 * F3 dq κ 1 + 12 * F3 dq κ 2 + 8 * F3 dq κ 3) / (8 * D3 dq) := by
  simp only [wdip, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [cntShape, zs] <;> ring

/-- Stable weights (`SO = {1,2,3}`, `|Z| = κq`). -/
def Wst (t κq : ℚ) : Bool → ℕ → ℚ
  | false, 0 => ((31 + 54 * t + 24 * t ^ 2) * F3 (3 * t + 3) κq 0 + (36 + 36 * t + 0 * t ^ 2) * F3 (3 * t + 3) κq 1 + (8 + 0 * t + 0 * t ^ 2) * F3 (3 * t + 3) κq 2 + (0 + 0 * t + 0 * t ^ 2) * F3 (3 * t + 3) κq 3) / (8 * D3 (3 * t + 3))
  | false, 1 => ((163 + 222 * t + 72 * t ^ 2) * F3 (3 * t + 3) κq 0 + (324 + 420 * t + 144 * t ^ 2) * F3 (3 * t + 3) κq 1 + (168 + 144 * t + 0 * t ^ 2) * F3 (3 * t + 3) κq 2 + (16 + 0 * t + 0 * t ^ 2) * F3 (3 * t + 3) κq 3) / (8 * D3 (3 * t + 3))
  | false, 2 => ((229 + 258 * t + 72 * t ^ 2) * F3 (3 * t + 3) κq 0 + (756 + 924 * t + 288 * t ^ 2) * F3 (3 * t + 3) κq 1 + (720 + 864 * t + 288 * t ^ 2) * F3 (3 * t + 3) κq 2 + (184 + 144 * t + 0 * t ^ 2) * F3 (3 * t + 3) κq 3) / (8 * D3 (3 * t + 3))
  | false, 3 => ((81 + 90 * t + 24 * t ^ 2) * F3 (3 * t + 3) κq 0 + (396 + 492 * t + 144 * t ^ 2) * F3 (3 * t + 3) κq 1 + (616 + 864 * t + 288 * t ^ 2) * F3 (3 * t + 3) κq 2 + (304 + 480 * t + 192 * t ^ 2) * F3 (3 * t + 3) κq 3) / (8 * D3 (3 * t + 3))
  | true, 0 => ((19 + 42 * t + 24 * t ^ 2) * F3 (3 * t + 3) κq 0 + (16 + 24 * t + 0 * t ^ 2) * F3 (3 * t + 3) κq 1 + (0 + 0 * t + 0 * t ^ 2) * F3 (3 * t + 3) κq 2 + (0 + 0 * t + 0 * t ^ 2) * F3 (3 * t + 3) κq 3) / (8 * D3 (3 * t + 3))
  | true, 1 => ((135 + 210 * t + 72 * t ^ 2) * F3 (3 * t + 3) κq 0 + (240 + 360 * t + 144 * t ^ 2) * F3 (3 * t + 3) κq 1 + (96 + 96 * t + 0 * t ^ 2) * F3 (3 * t + 3) κq 2 + (0 + 0 * t + 0 * t ^ 2) * F3 (3 * t + 3) κq 3) / (8 * D3 (3 * t + 3))
  | true, 2 => ((241 + 270 * t + 72 * t ^ 2) * F3 (3 * t + 3) κq 0 + (744 + 936 * t + 288 * t ^ 2) * F3 (3 * t + 3) κq 1 + (648 + 816 * t + 288 * t ^ 2) * F3 (3 * t + 3) κq 2 + (136 + 96 * t + 0 * t ^ 2) * F3 (3 * t + 3) κq 3) / (8 * D3 (3 * t + 3))
  | true, 3 => ((109 + 102 * t + 24 * t ^ 2) * F3 (3 * t + 3) κq 0 + (512 + 552 * t + 144 * t ^ 2) * F3 (3 * t + 3) κq 1 + (768 + 960 * t + 288 * t ^ 2) * F3 (3 * t + 3) κq 2 + (368 + 528 * t + 192 * t ^ 2) * F3 (3 * t + 3) κq 3) / (8 * D3 (3 * t + 3))
  | _, _ => 0

/-- Weights of the `κ = 2` states (`a` odd). -/
def Wk2 (t : ℚ) : ℕ → ℚ
  | 0 => ((168 + 264 * t + 96 * t ^ 2) * F3 (3 * t + 3) 0 0 + (204 + 192 * t + 0 * t ^ 2) * F3 (3 * t + 3) 0 1 + (48 + 0 * t + 0 * t ^ 2) * F3 (3 * t + 3) 0 2 + (0 + 0 * t + 0 * t ^ 2) * F3 (3 * t + 3) 0 3) / (32 * D3 (3 * t + 3))
  | 1 => ((760 + 936 * t + 288 * t ^ 2) * F3 (3 * t + 3) 0 0 + (1644 + 1920 * t + 576 * t ^ 2) * F3 (3 * t + 3) 0 1 + (960 + 768 * t + 0 * t ^ 2) * F3 (3 * t + 3) 0 2 + (112 + 0 * t + 0 * t ^ 2) * F3 (3 * t + 3) 0 3) / (32 * D3 (3 * t + 3))
  | 2 => ((840 + 984 * t + 288 * t ^ 2) * F3 (3 * t + 3) 0 0 + (2964 + 3648 * t + 1152 * t ^ 2) * F3 (3 * t + 3) 0 1 + (3072 + 3648 * t + 1152 * t ^ 2) * F3 (3 * t + 3) 0 2 + (912 + 768 * t + 0 * t ^ 2) * F3 (3 * t + 3) 0 3) / (32 * D3 (3 * t + 3))
  | 3 => ((248 + 312 * t + 96 * t ^ 2) * F3 (3 * t + 3) 0 0 + (1236 + 1728 * t + 576 * t ^ 2) * F3 (3 * t + 3) 0 1 + (1968 + 3072 * t + 1152 * t ^ 2) * F3 (3 * t + 3) 0 2 + (992 + 1728 * t + 768 * t ^ 2) * F3 (3 * t + 3) 0 3) / (32 * D3 (3 * t + 3))
  | _ => 0

theorem sum_S4 (f : Finset ℕ → ℚ) :
    ∑ SO ∈ ({{0, 1}, {0, 2}, {1, 3}, {2, 3}} : Finset (Finset ℕ)), f SO = f {0, 1} + f {0, 2} + f {1, 3} + f {2, 3} := by
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring

theorem g_st_0_0 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} false dq κ ψ (K [] false [1, 1, 1]) =
      ∑ j ∈ range 4, wdip 3 3 dq κ j * ψ (0 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} false (K [] false [1, 1, 1]) = 0 := by decide
  have hc : (K [] false [1, 1, 1]).2.2.sum = 3 := by decide
  have hq : Multiset.card (K [] false [1, 1, 1]).2.2 = 3 := by decide
  rw [hc, hq, h0]

theorem g_st_0_1 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} false dq κ ψ (K [] false [2, 1]) =
      ∑ j ∈ range 4, wdip 3 2 dq κ j * ψ (0 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} false (K [] false [2, 1]) = 0 := by decide
  have hc : (K [] false [2, 1]).2.2.sum = 3 := by decide
  have hq : Multiset.card (K [] false [2, 1]).2.2 = 2 := by decide
  rw [hc, hq, h0]

theorem g_st_0_2 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} false dq κ ψ (K [] true [1, 1]) =
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (0 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} false (K [] true [1, 1]) = 0 := by decide
  have hc : (K [] true [1, 1]).2.2.sum = 2 := by decide
  have hq : Multiset.card (K [] true [1, 1]).2.2 = 2 := by decide
  rw [hc, hq, h0]

theorem g_st_0_3 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} false dq κ ψ (K [0] false [1, 1]) =
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (0 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} false (K [0] false [1, 1]) = 0 := by decide
  have hc : (K [0] false [1, 1]).2.2.sum = 2 := by decide
  have hq : Multiset.card (K [0] false [1, 1]).2.2 = 2 := by decide
  rw [hc, hq, h0]

theorem g_st_0_4 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} false dq κ ψ (K [0] true [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (0 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} false (K [0] true [1]) = 0 := by decide
  have hc : (K [0] true [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [0] true [1]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_0_5 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} false dq κ ψ (K [0, 1] false [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} false (K [0, 1] false [1]) = 1 := by decide
  have hc : (K [0, 1] false [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [0, 1] false [1]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_0_6 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} false dq κ ψ (K [0, 2] false [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} false (K [0, 2] false [1]) = 1 := by decide
  have hc : (K [0, 2] false [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [0, 2] false [1]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_0_7 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} false dq κ ψ (K [0, 2, 3] false []) =
      ∑ j ∈ range 4, wdip 0 0 dq κ j * ψ (2 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} false (K [0, 2, 3] false []) = 2 := by decide
  have hc : (K [0, 2, 3] false []).2.2.sum = 0 := by decide
  have hq : Multiset.card (K [0, 2, 3] false []).2.2 = 0 := by decide
  rw [hc, hq, h0]

theorem g_st_0_8 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} false dq κ ψ (K [0, 3] false [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} false (K [0, 3] false [1]) = 1 := by decide
  have hc : (K [0, 3] false [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [0, 3] false [1]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_0_9 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} false dq κ ψ (K [1] false [1, 1]) =
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (1 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} false (K [1] false [1, 1]) = 1 := by decide
  have hc : (K [1] false [1, 1]).2.2.sum = 2 := by decide
  have hq : Multiset.card (K [1] false [1, 1]).2.2 = 2 := by decide
  rw [hc, hq, h0]

theorem g_st_0_10 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} false dq κ ψ (K [1] true [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} false (K [1] true [1]) = 1 := by decide
  have hc : (K [1] true [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [1] true [1]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_0_11 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} false dq κ ψ (K [1, 2] false [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} false (K [1, 2] false [1]) = 2 := by decide
  have hc : (K [1, 2] false [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [1, 2] false [1]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_0_12 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} false dq κ ψ (K [1, 3] false [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} false (K [1, 3] false [1]) = 2 := by decide
  have hc : (K [1, 3] false [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [1, 3] false [1]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_0_13 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} false dq κ ψ (K [2] false [1, 1]) =
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (1 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} false (K [2] false [1, 1]) = 1 := by decide
  have hc : (K [2] false [1, 1]).2.2.sum = 2 := by decide
  have hq : Multiset.card (K [2] false [1, 1]).2.2 = 2 := by decide
  rw [hc, hq, h0]

theorem g_st_0_14 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} false dq κ ψ (K [2] true [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} false (K [2] true [1]) = 1 := by decide
  have hc : (K [2] true [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [2] true [1]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_0_15 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} false dq κ ψ (K [2, 3] false [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} false (K [2, 3] false [1]) = 2 := by decide
  have hc : (K [2, 3] false [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [2, 3] false [1]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_0_16 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} false dq κ ψ (K [3] false [1, 1]) =
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (1 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} false (K [3] false [1, 1]) = 1 := by decide
  have hc : (K [3] false [1, 1]).2.2.sum = 2 := by decide
  have hq : Multiset.card (K [3] false [1, 1]).2.2 = 2 := by decide
  rw [hc, hq, h0]

theorem g_st_0_17 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} false dq κ ψ (K [3] false [2]) =
      ∑ j ∈ range 4, wdip 2 1 dq κ j * ψ (1 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} false (K [3] false [2]) = 1 := by decide
  have hc : (K [3] false [2]).2.2.sum = 2 := by decide
  have hq : Multiset.card (K [3] false [2]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_0_18 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} false dq κ ψ (K [3] true [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} false (K [3] true [1]) = 1 := by decide
  have hc : (K [3] true [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [3] true [1]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_1_0 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} true dq κ ψ (K [] false [1, 1, 1]) =
      ∑ j ∈ range 4, wdip 3 3 dq κ j * ψ (0 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} true (K [] false [1, 1, 1]) = 0 := by decide
  have hc : (K [] false [1, 1, 1]).2.2.sum = 3 := by decide
  have hq : Multiset.card (K [] false [1, 1, 1]).2.2 = 3 := by decide
  rw [hc, hq, h0]

theorem g_st_1_1 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} true dq κ ψ (K [] false [2, 1]) =
      ∑ j ∈ range 4, wdip 3 2 dq κ j * ψ (0 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} true (K [] false [2, 1]) = 0 := by decide
  have hc : (K [] false [2, 1]).2.2.sum = 3 := by decide
  have hq : Multiset.card (K [] false [2, 1]).2.2 = 2 := by decide
  rw [hc, hq, h0]

theorem g_st_1_2 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} true dq κ ψ (K [] true [1, 1]) =
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (1 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} true (K [] true [1, 1]) = 1 := by decide
  have hc : (K [] true [1, 1]).2.2.sum = 2 := by decide
  have hq : Multiset.card (K [] true [1, 1]).2.2 = 2 := by decide
  rw [hc, hq, h0]

theorem g_st_1_3 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} true dq κ ψ (K [0] false [1, 1]) =
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (0 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} true (K [0] false [1, 1]) = 0 := by decide
  have hc : (K [0] false [1, 1]).2.2.sum = 2 := by decide
  have hq : Multiset.card (K [0] false [1, 1]).2.2 = 2 := by decide
  rw [hc, hq, h0]

theorem g_st_1_4 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} true dq κ ψ (K [0] true [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} true (K [0] true [1]) = 1 := by decide
  have hc : (K [0] true [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [0] true [1]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_1_5 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} true dq κ ψ (K [0, 1] false [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} true (K [0, 1] false [1]) = 1 := by decide
  have hc : (K [0, 1] false [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [0, 1] false [1]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_1_6 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} true dq κ ψ (K [0, 2] false [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} true (K [0, 2] false [1]) = 1 := by decide
  have hc : (K [0, 2] false [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [0, 2] false [1]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_1_7 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} true dq κ ψ (K [0, 2, 3] false []) =
      ∑ j ∈ range 4, wdip 0 0 dq κ j * ψ (2 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} true (K [0, 2, 3] false []) = 2 := by decide
  have hc : (K [0, 2, 3] false []).2.2.sum = 0 := by decide
  have hq : Multiset.card (K [0, 2, 3] false []).2.2 = 0 := by decide
  rw [hc, hq, h0]

theorem g_st_1_8 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} true dq κ ψ (K [0, 3] false [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} true (K [0, 3] false [1]) = 1 := by decide
  have hc : (K [0, 3] false [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [0, 3] false [1]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_1_9 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} true dq κ ψ (K [1] false [1, 1]) =
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (1 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} true (K [1] false [1, 1]) = 1 := by decide
  have hc : (K [1] false [1, 1]).2.2.sum = 2 := by decide
  have hq : Multiset.card (K [1] false [1, 1]).2.2 = 2 := by decide
  rw [hc, hq, h0]

theorem g_st_1_10 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} true dq κ ψ (K [1] true [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} true (K [1] true [1]) = 2 := by decide
  have hc : (K [1] true [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [1] true [1]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_1_11 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} true dq κ ψ (K [1, 2] false [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} true (K [1, 2] false [1]) = 2 := by decide
  have hc : (K [1, 2] false [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [1, 2] false [1]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_1_12 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} true dq κ ψ (K [1, 3] false [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} true (K [1, 3] false [1]) = 2 := by decide
  have hc : (K [1, 3] false [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [1, 3] false [1]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_1_13 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} true dq κ ψ (K [2] false [1, 1]) =
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (1 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} true (K [2] false [1, 1]) = 1 := by decide
  have hc : (K [2] false [1, 1]).2.2.sum = 2 := by decide
  have hq : Multiset.card (K [2] false [1, 1]).2.2 = 2 := by decide
  rw [hc, hq, h0]

theorem g_st_1_14 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} true dq κ ψ (K [2] true [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} true (K [2] true [1]) = 2 := by decide
  have hc : (K [2] true [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [2] true [1]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_1_15 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} true dq κ ψ (K [2, 3] false [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} true (K [2, 3] false [1]) = 2 := by decide
  have hc : (K [2, 3] false [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [2, 3] false [1]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_1_16 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} true dq κ ψ (K [3] false [1, 1]) =
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (1 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} true (K [3] false [1, 1]) = 1 := by decide
  have hc : (K [3] false [1, 1]).2.2.sum = 2 := by decide
  have hq : Multiset.card (K [3] false [1, 1]).2.2 = 2 := by decide
  rw [hc, hq, h0]

theorem g_st_1_17 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} true dq κ ψ (K [3] false [2]) =
      ∑ j ∈ range 4, wdip 2 1 dq κ j * ψ (1 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} true (K [3] false [2]) = 1 := by decide
  have hc : (K [3] false [2]).2.2.sum = 2 := by decide
  have hq : Multiset.card (K [3] false [2]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_st_1_18 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{1, 2, 3}} true dq κ ψ (K [3] true [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) := by
  rw [gK, sum_singleton]
  have h0 : Aof {1, 2, 3} true (K [3] true [1]) = 2 := by decide
  have hc : (K [3] true [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [3] true [1]).2.2 = 1 := by decide
  rw [hc, hq, h0]

theorem g_k2_1_0 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{0, 1}, {0, 2}, {1, 3}, {2, 3}} true dq κ ψ (K [] false [1, 1, 1]) =
      ∑ j ∈ range 4, wdip 3 3 dq κ j * ψ (0 + j) +
      ∑ j ∈ range 4, wdip 3 3 dq κ j * ψ (0 + j) +
      ∑ j ∈ range 4, wdip 3 3 dq κ j * ψ (0 + j) +
      ∑ j ∈ range 4, wdip 3 3 dq κ j * ψ (0 + j) := by
  rw [gK, sum_S4]
  have h0 : Aof {0, 1} true (K [] false [1, 1, 1]) = 0 := by decide
  have h1 : Aof {0, 2} true (K [] false [1, 1, 1]) = 0 := by decide
  have h2 : Aof {1, 3} true (K [] false [1, 1, 1]) = 0 := by decide
  have h3 : Aof {2, 3} true (K [] false [1, 1, 1]) = 0 := by decide
  have hc : (K [] false [1, 1, 1]).2.2.sum = 3 := by decide
  have hq : Multiset.card (K [] false [1, 1, 1]).2.2 = 3 := by decide
  rw [hc, hq, h0, h1, h2, h3]

theorem g_k2_1_1 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{0, 1}, {0, 2}, {1, 3}, {2, 3}} true dq κ ψ (K [] false [2, 1]) =
      ∑ j ∈ range 4, wdip 3 2 dq κ j * ψ (0 + j) +
      ∑ j ∈ range 4, wdip 3 2 dq κ j * ψ (0 + j) +
      ∑ j ∈ range 4, wdip 3 2 dq κ j * ψ (0 + j) +
      ∑ j ∈ range 4, wdip 3 2 dq κ j * ψ (0 + j) := by
  rw [gK, sum_S4]
  have h0 : Aof {0, 1} true (K [] false [2, 1]) = 0 := by decide
  have h1 : Aof {0, 2} true (K [] false [2, 1]) = 0 := by decide
  have h2 : Aof {1, 3} true (K [] false [2, 1]) = 0 := by decide
  have h3 : Aof {2, 3} true (K [] false [2, 1]) = 0 := by decide
  have hc : (K [] false [2, 1]).2.2.sum = 3 := by decide
  have hq : Multiset.card (K [] false [2, 1]).2.2 = 2 := by decide
  rw [hc, hq, h0, h1, h2, h3]

theorem g_k2_1_2 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{0, 1}, {0, 2}, {1, 3}, {2, 3}} true dq κ ψ (K [] true [1, 1]) =
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (1 + j) := by
  rw [gK, sum_S4]
  have h0 : Aof {0, 1} true (K [] true [1, 1]) = 1 := by decide
  have h1 : Aof {0, 2} true (K [] true [1, 1]) = 1 := by decide
  have h2 : Aof {1, 3} true (K [] true [1, 1]) = 1 := by decide
  have h3 : Aof {2, 3} true (K [] true [1, 1]) = 1 := by decide
  have hc : (K [] true [1, 1]).2.2.sum = 2 := by decide
  have hq : Multiset.card (K [] true [1, 1]).2.2 = 2 := by decide
  rw [hc, hq, h0, h1, h2, h3]

theorem g_k2_1_3 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{0, 1}, {0, 2}, {1, 3}, {2, 3}} true dq κ ψ (K [0] false [1, 1]) =
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (0 + j) +
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (0 + j) := by
  rw [gK, sum_S4]
  have h0 : Aof {0, 1} true (K [0] false [1, 1]) = 1 := by decide
  have h1 : Aof {0, 2} true (K [0] false [1, 1]) = 1 := by decide
  have h2 : Aof {1, 3} true (K [0] false [1, 1]) = 0 := by decide
  have h3 : Aof {2, 3} true (K [0] false [1, 1]) = 0 := by decide
  have hc : (K [0] false [1, 1]).2.2.sum = 2 := by decide
  have hq : Multiset.card (K [0] false [1, 1]).2.2 = 2 := by decide
  rw [hc, hq, h0, h1, h2, h3]

theorem g_k2_1_4 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{0, 1}, {0, 2}, {1, 3}, {2, 3}} true dq κ ψ (K [0] true [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) := by
  rw [gK, sum_S4]
  have h0 : Aof {0, 1} true (K [0] true [1]) = 2 := by decide
  have h1 : Aof {0, 2} true (K [0] true [1]) = 2 := by decide
  have h2 : Aof {1, 3} true (K [0] true [1]) = 1 := by decide
  have h3 : Aof {2, 3} true (K [0] true [1]) = 1 := by decide
  have hc : (K [0] true [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [0] true [1]).2.2 = 1 := by decide
  rw [hc, hq, h0, h1, h2, h3]

theorem g_k2_1_5 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{0, 1}, {0, 2}, {1, 3}, {2, 3}} true dq κ ψ (K [0, 1] false [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (0 + j) := by
  rw [gK, sum_S4]
  have h0 : Aof {0, 1} true (K [0, 1] false [1]) = 2 := by decide
  have h1 : Aof {0, 2} true (K [0, 1] false [1]) = 1 := by decide
  have h2 : Aof {1, 3} true (K [0, 1] false [1]) = 1 := by decide
  have h3 : Aof {2, 3} true (K [0, 1] false [1]) = 0 := by decide
  have hc : (K [0, 1] false [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [0, 1] false [1]).2.2 = 1 := by decide
  rw [hc, hq, h0, h1, h2, h3]

theorem g_k2_1_6 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{0, 1}, {0, 2}, {1, 3}, {2, 3}} true dq κ ψ (K [0, 2] false [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (0 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) := by
  rw [gK, sum_S4]
  have h0 : Aof {0, 1} true (K [0, 2] false [1]) = 1 := by decide
  have h1 : Aof {0, 2} true (K [0, 2] false [1]) = 2 := by decide
  have h2 : Aof {1, 3} true (K [0, 2] false [1]) = 0 := by decide
  have h3 : Aof {2, 3} true (K [0, 2] false [1]) = 1 := by decide
  have hc : (K [0, 2] false [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [0, 2] false [1]).2.2 = 1 := by decide
  rw [hc, hq, h0, h1, h2, h3]

theorem g_k2_1_7 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{0, 1}, {0, 2}, {1, 3}, {2, 3}} true dq κ ψ (K [0, 2, 3] false []) =
      ∑ j ∈ range 4, wdip 0 0 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 0 0 dq κ j * ψ (2 + j) +
      ∑ j ∈ range 4, wdip 0 0 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 0 0 dq κ j * ψ (2 + j) := by
  rw [gK, sum_S4]
  have h0 : Aof {0, 1} true (K [0, 2, 3] false []) = 1 := by decide
  have h1 : Aof {0, 2} true (K [0, 2, 3] false []) = 2 := by decide
  have h2 : Aof {1, 3} true (K [0, 2, 3] false []) = 1 := by decide
  have h3 : Aof {2, 3} true (K [0, 2, 3] false []) = 2 := by decide
  have hc : (K [0, 2, 3] false []).2.2.sum = 0 := by decide
  have hq : Multiset.card (K [0, 2, 3] false []).2.2 = 0 := by decide
  rw [hc, hq, h0, h1, h2, h3]

theorem g_k2_1_8 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{0, 1}, {0, 2}, {1, 3}, {2, 3}} true dq κ ψ (K [0, 3] false [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) := by
  rw [gK, sum_S4]
  have h0 : Aof {0, 1} true (K [0, 3] false [1]) = 1 := by decide
  have h1 : Aof {0, 2} true (K [0, 3] false [1]) = 1 := by decide
  have h2 : Aof {1, 3} true (K [0, 3] false [1]) = 1 := by decide
  have h3 : Aof {2, 3} true (K [0, 3] false [1]) = 1 := by decide
  have hc : (K [0, 3] false [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [0, 3] false [1]).2.2 = 1 := by decide
  rw [hc, hq, h0, h1, h2, h3]

theorem g_k2_1_9 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{0, 1}, {0, 2}, {1, 3}, {2, 3}} true dq κ ψ (K [1] false [1, 1]) =
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (0 + j) +
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (0 + j) := by
  rw [gK, sum_S4]
  have h0 : Aof {0, 1} true (K [1] false [1, 1]) = 1 := by decide
  have h1 : Aof {0, 2} true (K [1] false [1, 1]) = 0 := by decide
  have h2 : Aof {1, 3} true (K [1] false [1, 1]) = 1 := by decide
  have h3 : Aof {2, 3} true (K [1] false [1, 1]) = 0 := by decide
  have hc : (K [1] false [1, 1]).2.2.sum = 2 := by decide
  have hq : Multiset.card (K [1] false [1, 1]).2.2 = 2 := by decide
  rw [hc, hq, h0, h1, h2, h3]

theorem g_k2_1_10 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{0, 1}, {0, 2}, {1, 3}, {2, 3}} true dq κ ψ (K [1] true [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) := by
  rw [gK, sum_S4]
  have h0 : Aof {0, 1} true (K [1] true [1]) = 2 := by decide
  have h1 : Aof {0, 2} true (K [1] true [1]) = 1 := by decide
  have h2 : Aof {1, 3} true (K [1] true [1]) = 2 := by decide
  have h3 : Aof {2, 3} true (K [1] true [1]) = 1 := by decide
  have hc : (K [1] true [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [1] true [1]).2.2 = 1 := by decide
  rw [hc, hq, h0, h1, h2, h3]

theorem g_k2_1_11 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{0, 1}, {0, 2}, {1, 3}, {2, 3}} true dq κ ψ (K [1, 2] false [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) := by
  rw [gK, sum_S4]
  have h0 : Aof {0, 1} true (K [1, 2] false [1]) = 1 := by decide
  have h1 : Aof {0, 2} true (K [1, 2] false [1]) = 1 := by decide
  have h2 : Aof {1, 3} true (K [1, 2] false [1]) = 1 := by decide
  have h3 : Aof {2, 3} true (K [1, 2] false [1]) = 1 := by decide
  have hc : (K [1, 2] false [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [1, 2] false [1]).2.2 = 1 := by decide
  rw [hc, hq, h0, h1, h2, h3]

theorem g_k2_1_12 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{0, 1}, {0, 2}, {1, 3}, {2, 3}} true dq κ ψ (K [1, 3] false [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (0 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) := by
  rw [gK, sum_S4]
  have h0 : Aof {0, 1} true (K [1, 3] false [1]) = 1 := by decide
  have h1 : Aof {0, 2} true (K [1, 3] false [1]) = 0 := by decide
  have h2 : Aof {1, 3} true (K [1, 3] false [1]) = 2 := by decide
  have h3 : Aof {2, 3} true (K [1, 3] false [1]) = 1 := by decide
  have hc : (K [1, 3] false [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [1, 3] false [1]).2.2 = 1 := by decide
  rw [hc, hq, h0, h1, h2, h3]

theorem g_k2_1_13 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{0, 1}, {0, 2}, {1, 3}, {2, 3}} true dq κ ψ (K [2] false [1, 1]) =
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (0 + j) +
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (0 + j) +
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (1 + j) := by
  rw [gK, sum_S4]
  have h0 : Aof {0, 1} true (K [2] false [1, 1]) = 0 := by decide
  have h1 : Aof {0, 2} true (K [2] false [1, 1]) = 1 := by decide
  have h2 : Aof {1, 3} true (K [2] false [1, 1]) = 0 := by decide
  have h3 : Aof {2, 3} true (K [2] false [1, 1]) = 1 := by decide
  have hc : (K [2] false [1, 1]).2.2.sum = 2 := by decide
  have hq : Multiset.card (K [2] false [1, 1]).2.2 = 2 := by decide
  rw [hc, hq, h0, h1, h2, h3]

theorem g_k2_1_14 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{0, 1}, {0, 2}, {1, 3}, {2, 3}} true dq κ ψ (K [2] true [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) := by
  rw [gK, sum_S4]
  have h0 : Aof {0, 1} true (K [2] true [1]) = 1 := by decide
  have h1 : Aof {0, 2} true (K [2] true [1]) = 2 := by decide
  have h2 : Aof {1, 3} true (K [2] true [1]) = 1 := by decide
  have h3 : Aof {2, 3} true (K [2] true [1]) = 2 := by decide
  have hc : (K [2] true [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [2] true [1]).2.2 = 1 := by decide
  rw [hc, hq, h0, h1, h2, h3]

theorem g_k2_1_15 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{0, 1}, {0, 2}, {1, 3}, {2, 3}} true dq κ ψ (K [2, 3] false [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (0 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) := by
  rw [gK, sum_S4]
  have h0 : Aof {0, 1} true (K [2, 3] false [1]) = 0 := by decide
  have h1 : Aof {0, 2} true (K [2, 3] false [1]) = 1 := by decide
  have h2 : Aof {1, 3} true (K [2, 3] false [1]) = 1 := by decide
  have h3 : Aof {2, 3} true (K [2, 3] false [1]) = 2 := by decide
  have hc : (K [2, 3] false [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [2, 3] false [1]).2.2 = 1 := by decide
  rw [hc, hq, h0, h1, h2, h3]

theorem g_k2_1_16 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{0, 1}, {0, 2}, {1, 3}, {2, 3}} true dq κ ψ (K [3] false [1, 1]) =
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (0 + j) +
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (0 + j) +
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 2 2 dq κ j * ψ (1 + j) := by
  rw [gK, sum_S4]
  have h0 : Aof {0, 1} true (K [3] false [1, 1]) = 0 := by decide
  have h1 : Aof {0, 2} true (K [3] false [1, 1]) = 0 := by decide
  have h2 : Aof {1, 3} true (K [3] false [1, 1]) = 1 := by decide
  have h3 : Aof {2, 3} true (K [3] false [1, 1]) = 1 := by decide
  have hc : (K [3] false [1, 1]).2.2.sum = 2 := by decide
  have hq : Multiset.card (K [3] false [1, 1]).2.2 = 2 := by decide
  rw [hc, hq, h0, h1, h2, h3]

theorem g_k2_1_17 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{0, 1}, {0, 2}, {1, 3}, {2, 3}} true dq κ ψ (K [3] false [2]) =
      ∑ j ∈ range 4, wdip 2 1 dq κ j * ψ (0 + j) +
      ∑ j ∈ range 4, wdip 2 1 dq κ j * ψ (0 + j) +
      ∑ j ∈ range 4, wdip 2 1 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 2 1 dq κ j * ψ (1 + j) := by
  rw [gK, sum_S4]
  have h0 : Aof {0, 1} true (K [3] false [2]) = 0 := by decide
  have h1 : Aof {0, 2} true (K [3] false [2]) = 0 := by decide
  have h2 : Aof {1, 3} true (K [3] false [2]) = 1 := by decide
  have h3 : Aof {2, 3} true (K [3] false [2]) = 1 := by decide
  have hc : (K [3] false [2]).2.2.sum = 2 := by decide
  have hq : Multiset.card (K [3] false [2]).2.2 = 1 := by decide
  rw [hc, hq, h0, h1, h2, h3]

theorem g_k2_1_18 (dq κ : ℚ) (ψ : ℕ → ℚ) :
    gK {{0, 1}, {0, 2}, {1, 3}, {2, 3}} true dq κ ψ (K [3] true [1]) =
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (1 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) +
      ∑ j ∈ range 4, wdip 1 1 dq κ j * ψ (2 + j) := by
  rw [gK, sum_S4]
  have h0 : Aof {0, 1} true (K [3] true [1]) = 1 := by decide
  have h1 : Aof {0, 2} true (K [3] true [1]) = 1 := by decide
  have h2 : Aof {1, 3} true (K [3] true [1]) = 2 := by decide
  have h3 : Aof {2, 3} true (K [3] true [1]) = 2 := by decide
  have hc : (K [3] true [1]).2.2.sum = 1 := by decide
  have hq : Multiset.card (K [3] true [1]).2.2 = 1 := by decide
  rw [hc, hq, h0, h1, h2, h3]

set_option maxHeartbeats 4000000 in
theorem tab_st_0 (t κq : ℚ) (ψ : ℕ → ℚ) :
    ((table 10).map fun e => ((e.2.1 : ℚ) + e.2.2.1 * t + e.2.2.2 * t ^ 2) *
      gK {{1, 2, 3}} false (3 * t + 3) κq ψ e.1).sum = ∑ i ∈ range 4, Wst t κq false i * ψ i := by
  simp only [table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, g_st_0_0, g_st_0_1, g_st_0_2, g_st_0_3, g_st_0_4, g_st_0_5, g_st_0_6, g_st_0_7, g_st_0_8, g_st_0_9, g_st_0_10, g_st_0_11, g_st_0_12, g_st_0_13, g_st_0_14, g_st_0_15, g_st_0_16, g_st_0_17, g_st_0_18]
  simp only [sum_range_succ, sum_range_zero, wdip_0_0_0, wdip_0_0_1, wdip_0_0_2, wdip_0_0_3, wdip_1_1_0, wdip_1_1_1, wdip_1_1_2, wdip_1_1_3, wdip_2_2_0, wdip_2_2_1, wdip_2_2_2, wdip_2_2_3, wdip_2_1_0, wdip_2_1_1, wdip_2_1_2, wdip_2_1_3, wdip_3_3_0, wdip_3_3_1, wdip_3_3_2, wdip_3_3_3, wdip_3_2_0, wdip_3_2_1, wdip_3_2_2, wdip_3_2_3, Nat.reduceAdd, Wst]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
theorem tab_st_1 (t κq : ℚ) (ψ : ℕ → ℚ) :
    ((table 10).map fun e => ((e.2.1 : ℚ) + e.2.2.1 * t + e.2.2.2 * t ^ 2) *
      gK {{1, 2, 3}} true (3 * t + 3) κq ψ e.1).sum = ∑ i ∈ range 4, Wst t κq true i * ψ i := by
  simp only [table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, g_st_1_0, g_st_1_1, g_st_1_2, g_st_1_3, g_st_1_4, g_st_1_5, g_st_1_6, g_st_1_7, g_st_1_8, g_st_1_9, g_st_1_10, g_st_1_11, g_st_1_12, g_st_1_13, g_st_1_14, g_st_1_15, g_st_1_16, g_st_1_17, g_st_1_18]
  simp only [sum_range_succ, sum_range_zero, wdip_0_0_0, wdip_0_0_1, wdip_0_0_2, wdip_0_0_3, wdip_1_1_0, wdip_1_1_1, wdip_1_1_2, wdip_1_1_3, wdip_2_2_0, wdip_2_2_1, wdip_2_2_2, wdip_2_2_3, wdip_2_1_0, wdip_2_1_1, wdip_2_1_2, wdip_2_1_3, wdip_3_3_0, wdip_3_3_1, wdip_3_3_2, wdip_3_3_3, wdip_3_2_0, wdip_3_2_1, wdip_3_2_2, wdip_3_2_3, Nat.reduceAdd, Wst]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
theorem tab_k2_1 (t : ℚ) (ψ : ℕ → ℚ) :
    ((table 10).map fun e => ((e.2.1 : ℚ) + e.2.2.1 * t + e.2.2.2 * t ^ 2) *
      gK {{0, 1}, {0, 2}, {1, 3}, {2, 3}} true (3 * t + 3) 0 ψ e.1).sum = 4 * ∑ i ∈ range 4, Wk2 t i * ψ i := by
  simp only [table, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, g_k2_1_0, g_k2_1_1, g_k2_1_2, g_k2_1_3, g_k2_1_4, g_k2_1_5, g_k2_1_6, g_k2_1_7, g_k2_1_8, g_k2_1_9, g_k2_1_10, g_k2_1_11, g_k2_1_12, g_k2_1_13, g_k2_1_14, g_k2_1_15, g_k2_1_16, g_k2_1_17, g_k2_1_18]
  simp only [sum_range_succ, sum_range_zero, wdip_0_0_0, wdip_0_0_1, wdip_0_0_2, wdip_0_0_3, wdip_1_1_0, wdip_1_1_1, wdip_1_1_2, wdip_1_1_3, wdip_2_2_0, wdip_2_2_1, wdip_2_2_2, wdip_2_2_3, wdip_2_1_0, wdip_2_1_1, wdip_2_1_2, wdip_2_1_3, wdip_3_3_0, wdip_3_3_1, wdip_3_3_2, wdip_3_3_3, wdip_3_2_0, wdip_3_2_1, wdip_3_2_2, wdip_3_2_3, Nat.reduceAdd, Wk2]
  push_cast
  ring

/-! ## The certificate (residue 10) -/

def mm (t : ℚ) : ℚ := 6 * t + 10
/-- `a = 2d + 2κ + e` with `d = 3t + 3`. -/
def aa (t k : ℚ) : Bool → ℚ
  | false => 6 * t + 6 + 2 * k
  | true => 6 * t + 7 + 2 * k
/-- `b = 2m + 1 - a`. -/
def bb (t k : ℚ) : Bool → ℚ
  | false => 6 * t + 15 - 2 * k
  | true => 6 * t + 14 - 2 * k
/-- `C(2m+1, 3)`. -/
def Ntot (t : ℚ) : ℚ := (12 * t + 21) * (12 * t + 20) * (12 * t + 19) / 6
/-- `ρ = |B| / C(2m+1, 3)` with `|B| = 24t² + 78t + 63`. -/
def rho (t : ℚ) : ℚ := (24 * t ^ 2 + 78 * t + 63) / Ntot t
def LL (t k : ℚ) (e : Bool) : ℚ :=
  (2 * mm t + 1) * mm t * (mm t - 1) / 2 + (2 * mm t + 1) * (aa t k e - mm t - 1) ^ 2 / 2
def gg (t : ℚ) : ℚ := mm t * (mm t + 1) / 2
def base (t k : ℚ) (e : Bool) : ℚ := mm t + rho t * LL t k e - (gg t - 1)
def NN (t k : ℚ) (e : Bool) : ℕ → ℚ
  | 0 => bb t k e * (bb t k e - 1) * (bb t k e - 2) / 6
  | 1 => aa t k e * bb t k e * (bb t k e - 1) / 2
  | 2 => aa t k e * (aa t k e - 1) * bb t k e / 2
  | _ => aa t k e * (aa t k e - 1) * (aa t k e - 2) / 6
def UU (t k : ℚ) (e : Bool) : ℕ → ℚ
  | 0 => (bb t k e + 1) / (4 * (bb t k e - 2))
  | 1 => bb t k e / (2 * (bb t k e - 1))
  | 2 => aa t k e / (2 * (aa t k e - 1))
  | _ => (aa t k e + 1) / (4 * (aa t k e - 2))
def term (W : ℕ → ℚ) (t k : ℚ) (e : Bool) (i : ℕ) : ℚ := (W i - rho t * NN t k e i) * UU t k e i
def exprB (W : ℕ → ℚ) (t k : ℚ) (e b₀ b₁ b₂ b₃ : Bool) : ℚ :=
  base t k e - ((if b₀ then term W t k e 0 else 0) + (if b₁ then term W t k e 1 else 0) +
    (if b₂ then term W t k e 2 else 0) + (if b₃ then term W t k e 3 else 0))

theorem exprB_eq (W : ℕ → ℚ) (t k : ℚ) (e : Bool) :
    base t k e - ∑ i ∈ range 4, (if 0 < W i - rho t * NN t k e i then (W i - rho t * NN t k e i) * UU t k e i
      else 0) = exprB W t k e (decide (0 < W 0 - rho t * NN t k e 0)) (decide (0 < W 1 - rho t * NN t k e 1))
        (decide (0 < W 2 - rho t * NN t k e 2)) (decide (0 < W 3 - rho t * NN t k e 3)) := by
  simp only [exprB, term, sum_range_succ, sum_range_zero, zero_add, decide_eq_true_eq]

lemma D3_pos (t : ℚ) (ht : 0 ≤ t) : 0 < D3 (3 * t + 3) := by
  unfold D3
  have h1 : (0 : ℚ) < 3 * t + 3 := by linarith
  have h2 : (0 : ℚ) < 3 * t + 3 - 1 := by linarith
  have h3 : (0 : ℚ) < 3 * t + 3 - 2 := by linarith
  positivity

lemma Ntot_pos (t : ℚ) (ht : 0 ≤ t) : 0 < Ntot t := by
  unfold Ntot
  have h1 : (0 : ℚ) < 12 * t + 21 := by linarith
  have h2 : (0 : ℚ) < 12 * t + 20 := by linarith
  have h3 : (0 : ℚ) < 12 * t + 19 := by linarith
  positivity

lemma rho_nonneg (t : ℚ) (ht : 0 ≤ t) : 0 ≤ rho t := by
  unfold rho
  have := Ntot_pos t ht
  have : (0 : ℚ) ≤ 24 * t ^ 2 + 78 * t + 63 := by nlinarith
  positivity

theorem sumW_st (t κq : ℚ) (e : Bool) (ht : 0 ≤ t) :
    ∑ i ∈ range 4, Wst t κq e i = 24 * t ^ 2 + 78 * t + 63 := by
  have hD := (D3_pos t ht).ne'
  cases e <;>
  · simp only [sum_range_succ, sum_range_zero, zero_add, Wst]
    generalize hY : D3 (3 * t + 3) = Y at hD ⊢
    field_simp
    subst hY
    simp only [F3, D3]
    ring

theorem sumW_k2 (t : ℚ) (ht : 0 ≤ t) : ∑ i ∈ range 4, Wk2 t i = 24 * t ^ 2 + 78 * t + 63 := by
  have hD := (D3_pos t ht).ne'
  simp only [sum_range_succ, sum_range_zero, zero_add, Wk2]
  generalize hY : D3 (3 * t + 3) = Y at hD ⊢
  field_simp
  subst hY
  simp only [F3, D3]
  ring

/-! ### Links by coefficient arithmetic (`margin_link`, MarginLink.lean) -/

def lA : Bool → BP
  | false => [[6, 6], [2]]
  | true => [[7, 6], [2]]
def lB : Bool → BP
  | false => [[15, 6], [-2]]
  | true => [[14, 6], [-2]]
def lM : BP := [[10, 6]]
def lRN : BP := [[378, 468, 144]]
def lRD : BP := [[7980, 14388, 8640, 1728]]
theorem aa_poly (t k : ℚ) (e : Bool) : aa t k e = poly (lA e) t k := by
  cases e <;> (simp only [aa, bb, mm, lA, lB, lM, poly, uni, ev]; push_cast; ring)
theorem bb_poly (t k : ℚ) (e : Bool) : bb t k e = poly (lB e) t k := by
  cases e <;> (simp only [aa, bb, mm, lA, lB, lM, poly, uni, ev]; push_cast; ring)
theorem mm_poly (t k : ℚ) : mm t = poly lM t k := by
  simp only [aa, bb, mm, lA, lB, lM, poly, uni, ev]; push_cast; ring
theorem RD_poly (t k : ℚ) : poly lRD t k = 6 * Ntot t := by
  simp only [lRD, Ntot, poly, uni, ev]; push_cast; ring
theorem rho_poly (t k : ℚ) : rho t = poly lRN t k / poly lRD t k := by
  rw [rho, Ntot, div_div_eq_mul_div]
  congr 1 <;> (simp only [lRN, lRD, poly, uni, ev]; push_cast; ring)
def lWD : BP := [[48, 264, 432, 216]]
def lW : Bool → ℕ → BP
  | false, 0 => [[1056, 6846, 14517, 12483, 4698, 648], [-458, -2850, -5313, -3294, -648], [65, 393, 630, 216], [-3, -18, -24]]
  | false, 1 => [[1536, 9366, 21825, 24759, 11826, 1944], [30, 582, 675, -1350, -648], [-99, -651, -1026, -216], [9, 54, 72]]
  | false, 2 => [[240, 3282, 10863, 13905, 8910, 1944], [450, 2058, 3645, 3510, 648], [3, 123, 162, -216], [-9, -54, -72]]
  | false, 3 => [[192, 882, 1755, 2493, 1782, 648], [-22, 210, 993, 1134, 648], [31, 135, 234, 216], [3, 18, 24]]
  | true, 0 => [[840, 5514, 11961, 10863, 4374, 648], [-398, -2490, -4701, -3078, -648], [61, 369, 594, 216], [-3, -18, -24]]
  | true, 1 => [[1512, 9378, 21861, 24003, 11502, 1944], [-54, 30, -297, -1566, -648], [-87, -579, -918, -216], [9, 54, 72]]
  | true, 2 => [[456, 4326, 12555, 15525, 9234, 1944], [438, 2082, 3753, 3294, 648], [-9, 51, 54, -216], [-9, -54, -72]]
  | true, 3 => [[216, 1158, 2583, 3249, 2106, 648], [14, 378, 1245, 1350, 648], [35, 159, 270, 216], [3, 18, 24]]
  | _, _ => []
theorem WD_poly (t k : ℚ) : poly lWD t k = 8 * D3 (3 * t + 3) := by
  simp only [lWD, D3, poly, uni, ev]; push_cast; ring
theorem W_poly_0_0 (t k : ℚ) :
    Wst t (k - 3) false 0 = poly (lW false 0) t k / poly lWD t k := by
  simp only [Wst]
  congr 1 <;> (simp only [F3, D3, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_0_1 (t k : ℚ) :
    Wst t (k - 3) false 1 = poly (lW false 1) t k / poly lWD t k := by
  simp only [Wst]
  congr 1 <;> (simp only [F3, D3, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_0_2 (t k : ℚ) :
    Wst t (k - 3) false 2 = poly (lW false 2) t k / poly lWD t k := by
  simp only [Wst]
  congr 1 <;> (simp only [F3, D3, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_0_3 (t k : ℚ) :
    Wst t (k - 3) false 3 = poly (lW false 3) t k / poly lWD t k := by
  simp only [Wst]
  congr 1 <;> (simp only [F3, D3, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_1_0 (t k : ℚ) :
    Wst t (k - 3) true 0 = poly (lW true 0) t k / poly lWD t k := by
  simp only [Wst]
  congr 1 <;> (simp only [F3, D3, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_1_1 (t k : ℚ) :
    Wst t (k - 3) true 1 = poly (lW true 1) t k / poly lWD t k := by
  simp only [Wst]
  congr 1 <;> (simp only [F3, D3, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_1_2 (t k : ℚ) :
    Wst t (k - 3) true 2 = poly (lW true 2) t k / poly lWD t k := by
  simp only [Wst]
  congr 1 <;> (simp only [F3, D3, lW, lWD, poly, uni, ev]; push_cast; ring)
theorem W_poly_1_3 (t k : ℚ) :
    Wst t (k - 3) true 3 = poly (lW true 3) t k / poly lWD t k := by
  simp only [Wst]
  congr 1 <;> (simp only [F3, D3, lW, lWD, poly, uni, ev]; push_cast; ring)
def dat (e : Bool) : MData := ⟨lA e, lB e, lM, lRN, lRD, lWD, lW e 0, lW e 1, lW e 2, lW e 3⟩
theorem W0_poly_0_0 (t : ℚ) : Wst t 0 false 0 = poly (lW false 0) t 3 / poly lWD t 3 := by
  have h := W_poly_0_0 t 3
  rwa [show (3 : ℚ) - 3 = 0 by norm_num] at h
theorem W0_poly_0_1 (t : ℚ) : Wst t 0 false 1 = poly (lW false 1) t 3 / poly lWD t 3 := by
  have h := W_poly_0_1 t 3
  rwa [show (3 : ℚ) - 3 = 0 by norm_num] at h
theorem W0_poly_0_2 (t : ℚ) : Wst t 0 false 2 = poly (lW false 2) t 3 / poly lWD t 3 := by
  have h := W_poly_0_2 t 3
  rwa [show (3 : ℚ) - 3 = 0 by norm_num] at h
theorem W0_poly_0_3 (t : ℚ) : Wst t 0 false 3 = poly (lW false 3) t 3 / poly lWD t 3 := by
  have h := W_poly_0_3 t 3
  rwa [show (3 : ℚ) - 3 = 0 by norm_num] at h
theorem W0_poly_1_0 (t : ℚ) : Wst t 0 true 0 = poly (lW true 0) t 3 / poly lWD t 3 := by
  have h := W_poly_1_0 t 3
  rwa [show (3 : ℚ) - 3 = 0 by norm_num] at h
theorem W0_poly_1_1 (t : ℚ) : Wst t 0 true 1 = poly (lW true 1) t 3 / poly lWD t 3 := by
  have h := W_poly_1_1 t 3
  rwa [show (3 : ℚ) - 3 = 0 by norm_num] at h
theorem W0_poly_1_2 (t : ℚ) : Wst t 0 true 2 = poly (lW true 2) t 3 / poly lWD t 3 := by
  have h := W_poly_1_2 t 3
  rwa [show (3 : ℚ) - 3 = 0 by norm_num] at h
theorem W0_poly_1_3 (t : ℚ) : Wst t 0 true 3 = poly (lW true 3) t 3 / poly lWD t 3 := by
  have h := W_poly_1_3 t 3
  rwa [show (3 : ℚ) - 3 = 0 by norm_num] at h
def lWD2 : BP := [[192, 1056, 1728, 864]]
def lW2 : Bool → ℕ → BP
  | true, 0 => [[1008, 7128, 18360, 21960, 12312, 2592]]
  | true, 1 => [[4560, 30696, 73656, 80568, 40824, 7776]]
  | true, 2 => [[5040, 33624, 79560, 85320, 42120, 7776]]
  | true, 3 => [[1488, 10056, 24264, 26712, 13608, 2592]]
  | _, _ => []
theorem WD2_poly (t k : ℚ) : poly lWD2 t k = 32 * D3 (3 * t + 3) := by
  simp only [lWD2, D3, poly, uni, ev]; push_cast; ring
theorem W2_poly_1_0 (t k : ℚ) :
    Wk2 t 0 = poly (lW2 true 0) t k / poly lWD2 t k := by
  simp only [Wk2]
  congr 1 <;> (simp only [F3, D3, lW2, lWD2, poly, uni, ev]; push_cast; ring)
theorem W2_poly_1_1 (t k : ℚ) :
    Wk2 t 1 = poly (lW2 true 1) t k / poly lWD2 t k := by
  simp only [Wk2]
  congr 1 <;> (simp only [F3, D3, lW2, lWD2, poly, uni, ev]; push_cast; ring)
theorem W2_poly_1_2 (t k : ℚ) :
    Wk2 t 2 = poly (lW2 true 2) t k / poly lWD2 t k := by
  simp only [Wk2]
  congr 1 <;> (simp only [F3, D3, lW2, lWD2, poly, uni, ev]; push_cast; ring)
theorem W2_poly_1_3 (t k : ℚ) :
    Wk2 t 3 = poly (lW2 true 3) t k / poly lWD2 t k := by
  simp only [Wk2]
  congr 1 <;> (simp only [F3, D3, lW2, lWD2, poly, uni, ev]; push_cast; ring)
def dat2 (e : Bool) : MData := ⟨lA e, lB e, lM, lRN, lRD, lWD2, lW2 e 0, lW2 e 1, lW2 e 2, lW2 e 3⟩

theorem link0 (t k : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : BP) (hN : Ntot t ≠ 0) (hX : D3 (3 * t + 3) ≠ 0)
    (ha1 : aa t k false - 1 ≠ 0) (ha2 : aa t k false - 2 ≠ 0) (hb1 : bb t k false - 1 ≠ 0)
    (hb2 : bb t k false - 2 ≠ 0) (hden : poly den t k ≠ 0)
    (hc : marginCheck (dat false) b₀ b₁ b₂ b₃ num den = true) :
    exprB (Wst t (k - 3) false) t k false b₀ b₁ b₂ b₃ = poly num t k / poly den t k := by
  have hg : exprB (Wst t (k - 3) false) t k false b₀ b₁ b₂ b₃ = gExpr (aa t k false) (bb t k false) (mm t) (rho t)
      (Wst t (k - 3) false 0) (Wst t (k - 3) false 1) (Wst t (k - 3) false 2) (Wst t (k - 3) false 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t k, rho_poly t k, W_poly_0_0 t k, W_poly_0_1 t k, W_poly_0_2 t k, W_poly_0_3 t k]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t k ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD t k ≠ 0 := by rw [WD_poly]; exact mul_ne_zero (by norm_num) hX
  exact margin_link (dat false) t k b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2 hb1 hb2 hden hc

theorem linkK30 (t : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : List ℤ) (hN : Ntot t ≠ 0) (hX : D3 (3 * t + 3) ≠ 0)
    (ha1 : aa t 3 false - 1 ≠ 0) (ha2 : aa t 3 false - 2 ≠ 0) (hb1 : bb t 3 false - 1 ≠ 0)
    (hb2 : bb t 3 false - 2 ≠ 0) (hden : uni den t ≠ 0)
    (hc : marginCheck ((dat false).at 3) b₀ b₁ b₂ b₃ [num] [den] = true) :
    exprB (Wst t 0 false) t 3 false b₀ b₁ b₂ b₃ = uni num t / uni den t := by
  have hg : exprB (Wst t 0 false) t 3 false b₀ b₁ b₂ b₃ = gExpr (aa t 3 false) (bb t 3 false) (mm t) (rho t)
      (Wst t 0 false 0) (Wst t 0 false 1) (Wst t 0 false 2) (Wst t 0 false 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t 3, rho_poly t 3, W0_poly_0_0 t, W0_poly_0_1 t, W0_poly_0_2 t, W0_poly_0_3 t]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t 3 ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD t 3 ≠ 0 := by rw [WD_poly]; exact mul_ne_zero (by norm_num) hX
  exact margin_link_at (dat false) 3 t 3 (by norm_num) b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2
    hb1 hb2 hden hc

theorem link1 (t k : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : BP) (hN : Ntot t ≠ 0) (hX : D3 (3 * t + 3) ≠ 0)
    (ha1 : aa t k true - 1 ≠ 0) (ha2 : aa t k true - 2 ≠ 0) (hb1 : bb t k true - 1 ≠ 0)
    (hb2 : bb t k true - 2 ≠ 0) (hden : poly den t k ≠ 0)
    (hc : marginCheck (dat true) b₀ b₁ b₂ b₃ num den = true) :
    exprB (Wst t (k - 3) true) t k true b₀ b₁ b₂ b₃ = poly num t k / poly den t k := by
  have hg : exprB (Wst t (k - 3) true) t k true b₀ b₁ b₂ b₃ = gExpr (aa t k true) (bb t k true) (mm t) (rho t)
      (Wst t (k - 3) true 0) (Wst t (k - 3) true 1) (Wst t (k - 3) true 2) (Wst t (k - 3) true 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t k, rho_poly t k, W_poly_1_0 t k, W_poly_1_1 t k, W_poly_1_2 t k, W_poly_1_3 t k]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t k ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD t k ≠ 0 := by rw [WD_poly]; exact mul_ne_zero (by norm_num) hX
  exact margin_link (dat true) t k b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2 hb1 hb2 hden hc

theorem linkK31 (t : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : List ℤ) (hN : Ntot t ≠ 0) (hX : D3 (3 * t + 3) ≠ 0)
    (ha1 : aa t 3 true - 1 ≠ 0) (ha2 : aa t 3 true - 2 ≠ 0) (hb1 : bb t 3 true - 1 ≠ 0)
    (hb2 : bb t 3 true - 2 ≠ 0) (hden : uni den t ≠ 0)
    (hc : marginCheck ((dat true).at 3) b₀ b₁ b₂ b₃ [num] [den] = true) :
    exprB (Wst t 0 true) t 3 true b₀ b₁ b₂ b₃ = uni num t / uni den t := by
  have hg : exprB (Wst t 0 true) t 3 true b₀ b₁ b₂ b₃ = gExpr (aa t 3 true) (bb t 3 true) (mm t) (rho t)
      (Wst t 0 true 0) (Wst t 0 true 1) (Wst t 0 true 2) (Wst t 0 true 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t 3, rho_poly t 3, W0_poly_1_0 t, W0_poly_1_1 t, W0_poly_1_2 t, W0_poly_1_3 t]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t 3 ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD t 3 ≠ 0 := by rw [WD_poly]; exact mul_ne_zero (by norm_num) hX
  exact margin_link_at (dat true) 3 t 3 (by norm_num) b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2
    hb1 hb2 hden hc

theorem linkK21 (t : ℚ) (b₀ b₁ b₂ b₃ : Bool) (num den : List ℤ) (hN : Ntot t ≠ 0) (hX : D3 (3 * t + 3) ≠ 0)
    (ha1 : aa t 2 true - 1 ≠ 0) (ha2 : aa t 2 true - 2 ≠ 0) (hb1 : bb t 2 true - 1 ≠ 0)
    (hb2 : bb t 2 true - 2 ≠ 0) (hden : uni den t ≠ 0)
    (hc : marginCheck ((dat2 true).at 2) b₀ b₁ b₂ b₃ [num] [den] = true) :
    exprB (Wk2 t) t 2 true b₀ b₁ b₂ b₃ = uni num t / uni den t := by
  have hg : exprB (Wk2 t) t 2 true b₀ b₁ b₂ b₃ = gExpr (aa t 2 true) (bb t 2 true) (mm t) (rho t)
      (Wk2 t 0) (Wk2 t 1) (Wk2 t 2) (Wk2 t 3) b₀ b₁ b₂ b₃ := rfl
  rw [hg, aa_poly, bb_poly, mm_poly t 2, rho_poly t 2, W2_poly_1_0 t 2, W2_poly_1_1 t 2, W2_poly_1_2 t 2, W2_poly_1_3 t 2]
  rw [aa_poly] at ha1 ha2
  rw [bb_poly] at hb1 hb2
  have hrd : poly lRD t 2 ≠ 0 := by rw [RD_poly]; exact mul_ne_zero (by norm_num) hN
  have hwd : poly lWD2 t 2 ≠ 0 := by rw [WD2_poly]; exact mul_ne_zero (by norm_num) hX
  exact margin_link_at (dat2 true) 2 t 2 (by norm_num) b₀ b₁ b₂ b₃ num den hrd hwd ha1 ha2
    hb1 hb2 hden hc

theorem link_e0_stable_m00 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10)
    (hden : poly CertR10.e0_stable_m00_den t k ≠ 0) :
    base t k false - (0 + 0 + 0 + 0) = poly CertR10.e0_stable_m00_num t k / poly CertR10.e0_stable_m00_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false false false false CertR10.e0_stable_m00_num CertR10.e0_stable_m00_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m00 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < poly CertR10.e0_stable_m00_num t k ∧ 0 < poly CertR10.e0_stable_m00_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_stable_m00_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m00_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m00_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m00_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m00_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m00 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < exprB (Wst t (k - 3) false) t k false false false false false := by
  show 0 < base t k false - (0 + 0 + 0 + 0)
  have hc := cert_e0_stable_m00 t k ht hk0 hk1
  rw [link_e0_stable_m00 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m01 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10)
    (hden : poly CertR10.e0_stable_m01_den t k ≠ 0) :
    base t k false - (term (Wst t (k - 3) false) t k false 0 + 0 + 0 + 0) = poly CertR10.e0_stable_m01_num t k / poly CertR10.e0_stable_m01_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true false false false CertR10.e0_stable_m01_num CertR10.e0_stable_m01_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m01 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < poly CertR10.e0_stable_m01_num t k ∧ 0 < poly CertR10.e0_stable_m01_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_stable_m01_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m01_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m01_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m01_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m01_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m01 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < exprB (Wst t (k - 3) false) t k false true false false false := by
  show 0 < base t k false - (term (Wst t (k - 3) false) t k false 0 + 0 + 0 + 0)
  have hc := cert_e0_stable_m01 t k ht hk0 hk1
  rw [link_e0_stable_m01 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m02 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10)
    (hden : poly CertR10.e0_stable_m02_den t k ≠ 0) :
    base t k false - (0 + term (Wst t (k - 3) false) t k false 1 + 0 + 0) = poly CertR10.e0_stable_m02_num t k / poly CertR10.e0_stable_m02_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false true false false CertR10.e0_stable_m02_num CertR10.e0_stable_m02_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m02 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < poly CertR10.e0_stable_m02_num t k ∧ 0 < poly CertR10.e0_stable_m02_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_stable_m02_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m02_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m02_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m02_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m02_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m02 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < exprB (Wst t (k - 3) false) t k false false true false false := by
  show 0 < base t k false - (0 + term (Wst t (k - 3) false) t k false 1 + 0 + 0)
  have hc := cert_e0_stable_m02 t k ht hk0 hk1
  rw [link_e0_stable_m02 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m03 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10)
    (hden : poly CertR10.e0_stable_m03_den t k ≠ 0) :
    base t k false - (term (Wst t (k - 3) false) t k false 0 + term (Wst t (k - 3) false) t k false 1 + 0 + 0) = poly CertR10.e0_stable_m03_num t k / poly CertR10.e0_stable_m03_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true true false false CertR10.e0_stable_m03_num CertR10.e0_stable_m03_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m03 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < poly CertR10.e0_stable_m03_num t k ∧ 0 < poly CertR10.e0_stable_m03_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_stable_m03_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m03_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m03_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m03_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m03_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m03 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < exprB (Wst t (k - 3) false) t k false true true false false := by
  show 0 < base t k false - (term (Wst t (k - 3) false) t k false 0 + term (Wst t (k - 3) false) t k false 1 + 0 + 0)
  have hc := cert_e0_stable_m03 t k ht hk0 hk1
  rw [link_e0_stable_m03 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m04 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10)
    (hden : poly CertR10.e0_stable_m04_den t k ≠ 0) :
    base t k false - (0 + 0 + term (Wst t (k - 3) false) t k false 2 + 0) = poly CertR10.e0_stable_m04_num t k / poly CertR10.e0_stable_m04_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false false true false CertR10.e0_stable_m04_num CertR10.e0_stable_m04_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m04 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < poly CertR10.e0_stable_m04_num t k ∧ 0 < poly CertR10.e0_stable_m04_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_stable_m04_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m04_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m04_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m04_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m04_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m04 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < exprB (Wst t (k - 3) false) t k false false false true false := by
  show 0 < base t k false - (0 + 0 + term (Wst t (k - 3) false) t k false 2 + 0)
  have hc := cert_e0_stable_m04 t k ht hk0 hk1
  rw [link_e0_stable_m04 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m05 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10)
    (hden : poly CertR10.e0_stable_m05_den t k ≠ 0) :
    base t k false - (term (Wst t (k - 3) false) t k false 0 + 0 + term (Wst t (k - 3) false) t k false 2 + 0) = poly CertR10.e0_stable_m05_num t k / poly CertR10.e0_stable_m05_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true false true false CertR10.e0_stable_m05_num CertR10.e0_stable_m05_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m05 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < poly CertR10.e0_stable_m05_num t k ∧ 0 < poly CertR10.e0_stable_m05_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_stable_m05_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m05_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m05_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m05_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m05_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m05 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < exprB (Wst t (k - 3) false) t k false true false true false := by
  show 0 < base t k false - (term (Wst t (k - 3) false) t k false 0 + 0 + term (Wst t (k - 3) false) t k false 2 + 0)
  have hc := cert_e0_stable_m05 t k ht hk0 hk1
  rw [link_e0_stable_m05 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m06 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10)
    (hden : poly CertR10.e0_stable_m06_den t k ≠ 0) :
    base t k false - (0 + term (Wst t (k - 3) false) t k false 1 + term (Wst t (k - 3) false) t k false 2 + 0) = poly CertR10.e0_stable_m06_num t k / poly CertR10.e0_stable_m06_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false true true false CertR10.e0_stable_m06_num CertR10.e0_stable_m06_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m06 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < poly CertR10.e0_stable_m06_num t k ∧ 0 < poly CertR10.e0_stable_m06_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_stable_m06_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m06_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m06_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m06_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m06_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m06 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < exprB (Wst t (k - 3) false) t k false false true true false := by
  show 0 < base t k false - (0 + term (Wst t (k - 3) false) t k false 1 + term (Wst t (k - 3) false) t k false 2 + 0)
  have hc := cert_e0_stable_m06 t k ht hk0 hk1
  rw [link_e0_stable_m06 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m07 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10)
    (hden : poly CertR10.e0_stable_m07_den t k ≠ 0) :
    base t k false - (term (Wst t (k - 3) false) t k false 0 + term (Wst t (k - 3) false) t k false 1 + term (Wst t (k - 3) false) t k false 2 + 0) = poly CertR10.e0_stable_m07_num t k / poly CertR10.e0_stable_m07_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true true true false CertR10.e0_stable_m07_num CertR10.e0_stable_m07_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m07 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < poly CertR10.e0_stable_m07_num t k ∧ 0 < poly CertR10.e0_stable_m07_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_stable_m07_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m07_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m07_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m07_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m07_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m07 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < exprB (Wst t (k - 3) false) t k false true true true false := by
  show 0 < base t k false - (term (Wst t (k - 3) false) t k false 0 + term (Wst t (k - 3) false) t k false 1 + term (Wst t (k - 3) false) t k false 2 + 0)
  have hc := cert_e0_stable_m07 t k ht hk0 hk1
  rw [link_e0_stable_m07 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m08 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10)
    (hden : poly CertR10.e0_stable_m08_den t k ≠ 0) :
    base t k false - (0 + 0 + 0 + term (Wst t (k - 3) false) t k false 3) = poly CertR10.e0_stable_m08_num t k / poly CertR10.e0_stable_m08_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false false false true CertR10.e0_stable_m08_num CertR10.e0_stable_m08_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m08 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < poly CertR10.e0_stable_m08_num t k ∧ 0 < poly CertR10.e0_stable_m08_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_stable_m08_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m08_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m08_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m08_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m08_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m08 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < exprB (Wst t (k - 3) false) t k false false false false true := by
  show 0 < base t k false - (0 + 0 + 0 + term (Wst t (k - 3) false) t k false 3)
  have hc := cert_e0_stable_m08 t k ht hk0 hk1
  rw [link_e0_stable_m08 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m09 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10)
    (hden : poly CertR10.e0_stable_m09_den t k ≠ 0) :
    base t k false - (term (Wst t (k - 3) false) t k false 0 + 0 + 0 + term (Wst t (k - 3) false) t k false 3) = poly CertR10.e0_stable_m09_num t k / poly CertR10.e0_stable_m09_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true false false true CertR10.e0_stable_m09_num CertR10.e0_stable_m09_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m09 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < poly CertR10.e0_stable_m09_num t k ∧ 0 < poly CertR10.e0_stable_m09_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_stable_m09_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m09_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m09_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m09_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m09_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m09 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < exprB (Wst t (k - 3) false) t k false true false false true := by
  show 0 < base t k false - (term (Wst t (k - 3) false) t k false 0 + 0 + 0 + term (Wst t (k - 3) false) t k false 3)
  have hc := cert_e0_stable_m09 t k ht hk0 hk1
  rw [link_e0_stable_m09 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m10 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10)
    (hden : poly CertR10.e0_stable_m10_den t k ≠ 0) :
    base t k false - (0 + term (Wst t (k - 3) false) t k false 1 + 0 + term (Wst t (k - 3) false) t k false 3) = poly CertR10.e0_stable_m10_num t k / poly CertR10.e0_stable_m10_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false true false true CertR10.e0_stable_m10_num CertR10.e0_stable_m10_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m10 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < poly CertR10.e0_stable_m10_num t k ∧ 0 < poly CertR10.e0_stable_m10_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_stable_m10_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m10_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m10_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m10_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m10_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m10 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < exprB (Wst t (k - 3) false) t k false false true false true := by
  show 0 < base t k false - (0 + term (Wst t (k - 3) false) t k false 1 + 0 + term (Wst t (k - 3) false) t k false 3)
  have hc := cert_e0_stable_m10 t k ht hk0 hk1
  rw [link_e0_stable_m10 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m11 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10)
    (hden : poly CertR10.e0_stable_m11_den t k ≠ 0) :
    base t k false - (term (Wst t (k - 3) false) t k false 0 + term (Wst t (k - 3) false) t k false 1 + 0 + term (Wst t (k - 3) false) t k false 3) = poly CertR10.e0_stable_m11_num t k / poly CertR10.e0_stable_m11_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true true false true CertR10.e0_stable_m11_num CertR10.e0_stable_m11_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m11 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < poly CertR10.e0_stable_m11_num t k ∧ 0 < poly CertR10.e0_stable_m11_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_stable_m11_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m11_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m11_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m11_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m11_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m11 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < exprB (Wst t (k - 3) false) t k false true true false true := by
  show 0 < base t k false - (term (Wst t (k - 3) false) t k false 0 + term (Wst t (k - 3) false) t k false 1 + 0 + term (Wst t (k - 3) false) t k false 3)
  have hc := cert_e0_stable_m11 t k ht hk0 hk1
  rw [link_e0_stable_m11 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m12 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10)
    (hden : poly CertR10.e0_stable_m12_den t k ≠ 0) :
    base t k false - (0 + 0 + term (Wst t (k - 3) false) t k false 2 + term (Wst t (k - 3) false) t k false 3) = poly CertR10.e0_stable_m12_num t k / poly CertR10.e0_stable_m12_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false false true true CertR10.e0_stable_m12_num CertR10.e0_stable_m12_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m12 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < poly CertR10.e0_stable_m12_num t k ∧ 0 < poly CertR10.e0_stable_m12_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_stable_m12_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m12_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m12_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m12_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m12_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m12 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < exprB (Wst t (k - 3) false) t k false false false true true := by
  show 0 < base t k false - (0 + 0 + term (Wst t (k - 3) false) t k false 2 + term (Wst t (k - 3) false) t k false 3)
  have hc := cert_e0_stable_m12 t k ht hk0 hk1
  rw [link_e0_stable_m12 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m13 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10)
    (hden : poly CertR10.e0_stable_m13_den t k ≠ 0) :
    base t k false - (term (Wst t (k - 3) false) t k false 0 + 0 + term (Wst t (k - 3) false) t k false 2 + term (Wst t (k - 3) false) t k false 3) = poly CertR10.e0_stable_m13_num t k / poly CertR10.e0_stable_m13_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true false true true CertR10.e0_stable_m13_num CertR10.e0_stable_m13_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m13 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < poly CertR10.e0_stable_m13_num t k ∧ 0 < poly CertR10.e0_stable_m13_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_stable_m13_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m13_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m13_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m13_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m13_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m13 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < exprB (Wst t (k - 3) false) t k false true false true true := by
  show 0 < base t k false - (term (Wst t (k - 3) false) t k false 0 + 0 + term (Wst t (k - 3) false) t k false 2 + term (Wst t (k - 3) false) t k false 3)
  have hc := cert_e0_stable_m13 t k ht hk0 hk1
  rw [link_e0_stable_m13 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m14 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10)
    (hden : poly CertR10.e0_stable_m14_den t k ≠ 0) :
    base t k false - (0 + term (Wst t (k - 3) false) t k false 1 + term (Wst t (k - 3) false) t k false 2 + term (Wst t (k - 3) false) t k false 3) = poly CertR10.e0_stable_m14_num t k / poly CertR10.e0_stable_m14_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k false true true true CertR10.e0_stable_m14_num CertR10.e0_stable_m14_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m14 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < poly CertR10.e0_stable_m14_num t k ∧ 0 < poly CertR10.e0_stable_m14_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_stable_m14_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m14_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m14_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m14_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m14_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m14 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < exprB (Wst t (k - 3) false) t k false false true true true := by
  show 0 < base t k false - (0 + term (Wst t (k - 3) false) t k false 1 + term (Wst t (k - 3) false) t k false 2 + term (Wst t (k - 3) false) t k false 3)
  have hc := cert_e0_stable_m14 t k ht hk0 hk1
  rw [link_e0_stable_m14 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_stable_m15 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10)
    (hden : poly CertR10.e0_stable_m15_den t k ≠ 0) :
    base t k false - (term (Wst t (k - 3) false) t k false 0 + term (Wst t (k - 3) false) t k false 1 + term (Wst t (k - 3) false) t k false 2 + term (Wst t (k - 3) false) t k false 3) = poly CertR10.e0_stable_m15_num t k / poly CertR10.e0_stable_m15_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link0 t k true true true true CertR10.e0_stable_m15_num CertR10.e0_stable_m15_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_stable_m15 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < poly CertR10.e0_stable_m15_num t k ∧ 0 < poly CertR10.e0_stable_m15_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_stable_m15_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m15_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m15_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e0_stable_m15_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e0_stable_m15_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e0_stable_m15 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) :
    0 < exprB (Wst t (k - 3) false) t k false true true true true := by
  show 0 < base t k false - (term (Wst t (k - 3) false) t k false 0 + term (Wst t (k - 3) false) t k false 1 + term (Wst t (k - 3) false) t k false 2 + term (Wst t (k - 3) false) t k false 3)
  have hc := cert_e0_stable_m15 t k ht hk0 hk1
  rw [link_e0_stable_m15 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem cert_pos_e0_stable (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 10) (b₀ b₁ b₂ b₃ : Bool) :
    0 < exprB (Wst t (k - 3) false) t k false b₀ b₁ b₂ b₃ := by
  match b₀, b₁, b₂, b₃ with
  | false, false, false, false => exact pos_e0_stable_m00 t k ht hk0 hk1
  | true, false, false, false => exact pos_e0_stable_m01 t k ht hk0 hk1
  | false, true, false, false => exact pos_e0_stable_m02 t k ht hk0 hk1
  | true, true, false, false => exact pos_e0_stable_m03 t k ht hk0 hk1
  | false, false, true, false => exact pos_e0_stable_m04 t k ht hk0 hk1
  | true, false, true, false => exact pos_e0_stable_m05 t k ht hk0 hk1
  | false, true, true, false => exact pos_e0_stable_m06 t k ht hk0 hk1
  | true, true, true, false => exact pos_e0_stable_m07 t k ht hk0 hk1
  | false, false, false, true => exact pos_e0_stable_m08 t k ht hk0 hk1
  | true, false, false, true => exact pos_e0_stable_m09 t k ht hk0 hk1
  | false, true, false, true => exact pos_e0_stable_m10 t k ht hk0 hk1
  | true, true, false, true => exact pos_e0_stable_m11 t k ht hk0 hk1
  | false, false, true, true => exact pos_e0_stable_m12 t k ht hk0 hk1
  | true, false, true, true => exact pos_e0_stable_m13 t k ht hk0 hk1
  | false, true, true, true => exact pos_e0_stable_m14 t k ht hk0 hk1
  | true, true, true, true => exact pos_e0_stable_m15 t k ht hk0 hk1

theorem link_e1_stable_m00 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9)
    (hden : poly CertR10.e1_stable_m00_den t k ≠ 0) :
    base t k true - (0 + 0 + 0 + 0) = poly CertR10.e1_stable_m00_num t k / poly CertR10.e1_stable_m00_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false false false false CertR10.e1_stable_m00_num CertR10.e1_stable_m00_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m00 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < poly CertR10.e1_stable_m00_num t k ∧ 0 < poly CertR10.e1_stable_m00_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_stable_m00_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m00_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m00_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m00_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m00_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m00 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < exprB (Wst t (k - 3) true) t k true false false false false := by
  show 0 < base t k true - (0 + 0 + 0 + 0)
  have hc := cert_e1_stable_m00 t k ht hk0 hk1
  rw [link_e1_stable_m00 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m01 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9)
    (hden : poly CertR10.e1_stable_m01_den t k ≠ 0) :
    base t k true - (term (Wst t (k - 3) true) t k true 0 + 0 + 0 + 0) = poly CertR10.e1_stable_m01_num t k / poly CertR10.e1_stable_m01_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true false false false CertR10.e1_stable_m01_num CertR10.e1_stable_m01_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m01 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < poly CertR10.e1_stable_m01_num t k ∧ 0 < poly CertR10.e1_stable_m01_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_stable_m01_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m01_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m01_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m01_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m01_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m01 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < exprB (Wst t (k - 3) true) t k true true false false false := by
  show 0 < base t k true - (term (Wst t (k - 3) true) t k true 0 + 0 + 0 + 0)
  have hc := cert_e1_stable_m01 t k ht hk0 hk1
  rw [link_e1_stable_m01 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m02 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9)
    (hden : poly CertR10.e1_stable_m02_den t k ≠ 0) :
    base t k true - (0 + term (Wst t (k - 3) true) t k true 1 + 0 + 0) = poly CertR10.e1_stable_m02_num t k / poly CertR10.e1_stable_m02_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false true false false CertR10.e1_stable_m02_num CertR10.e1_stable_m02_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m02 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < poly CertR10.e1_stable_m02_num t k ∧ 0 < poly CertR10.e1_stable_m02_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_stable_m02_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m02_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m02_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m02_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m02_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m02 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < exprB (Wst t (k - 3) true) t k true false true false false := by
  show 0 < base t k true - (0 + term (Wst t (k - 3) true) t k true 1 + 0 + 0)
  have hc := cert_e1_stable_m02 t k ht hk0 hk1
  rw [link_e1_stable_m02 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m03 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9)
    (hden : poly CertR10.e1_stable_m03_den t k ≠ 0) :
    base t k true - (term (Wst t (k - 3) true) t k true 0 + term (Wst t (k - 3) true) t k true 1 + 0 + 0) = poly CertR10.e1_stable_m03_num t k / poly CertR10.e1_stable_m03_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true true false false CertR10.e1_stable_m03_num CertR10.e1_stable_m03_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m03 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < poly CertR10.e1_stable_m03_num t k ∧ 0 < poly CertR10.e1_stable_m03_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_stable_m03_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m03_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m03_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m03_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m03_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m03 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < exprB (Wst t (k - 3) true) t k true true true false false := by
  show 0 < base t k true - (term (Wst t (k - 3) true) t k true 0 + term (Wst t (k - 3) true) t k true 1 + 0 + 0)
  have hc := cert_e1_stable_m03 t k ht hk0 hk1
  rw [link_e1_stable_m03 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m04 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9)
    (hden : poly CertR10.e1_stable_m04_den t k ≠ 0) :
    base t k true - (0 + 0 + term (Wst t (k - 3) true) t k true 2 + 0) = poly CertR10.e1_stable_m04_num t k / poly CertR10.e1_stable_m04_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false false true false CertR10.e1_stable_m04_num CertR10.e1_stable_m04_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m04 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < poly CertR10.e1_stable_m04_num t k ∧ 0 < poly CertR10.e1_stable_m04_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_stable_m04_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m04_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m04_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m04_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m04_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m04 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < exprB (Wst t (k - 3) true) t k true false false true false := by
  show 0 < base t k true - (0 + 0 + term (Wst t (k - 3) true) t k true 2 + 0)
  have hc := cert_e1_stable_m04 t k ht hk0 hk1
  rw [link_e1_stable_m04 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m05 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9)
    (hden : poly CertR10.e1_stable_m05_den t k ≠ 0) :
    base t k true - (term (Wst t (k - 3) true) t k true 0 + 0 + term (Wst t (k - 3) true) t k true 2 + 0) = poly CertR10.e1_stable_m05_num t k / poly CertR10.e1_stable_m05_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true false true false CertR10.e1_stable_m05_num CertR10.e1_stable_m05_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m05 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < poly CertR10.e1_stable_m05_num t k ∧ 0 < poly CertR10.e1_stable_m05_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_stable_m05_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m05_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m05_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m05_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m05_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m05 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < exprB (Wst t (k - 3) true) t k true true false true false := by
  show 0 < base t k true - (term (Wst t (k - 3) true) t k true 0 + 0 + term (Wst t (k - 3) true) t k true 2 + 0)
  have hc := cert_e1_stable_m05 t k ht hk0 hk1
  rw [link_e1_stable_m05 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m06 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9)
    (hden : poly CertR10.e1_stable_m06_den t k ≠ 0) :
    base t k true - (0 + term (Wst t (k - 3) true) t k true 1 + term (Wst t (k - 3) true) t k true 2 + 0) = poly CertR10.e1_stable_m06_num t k / poly CertR10.e1_stable_m06_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false true true false CertR10.e1_stable_m06_num CertR10.e1_stable_m06_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m06 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < poly CertR10.e1_stable_m06_num t k ∧ 0 < poly CertR10.e1_stable_m06_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_stable_m06_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m06_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m06_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m06_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m06_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m06 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < exprB (Wst t (k - 3) true) t k true false true true false := by
  show 0 < base t k true - (0 + term (Wst t (k - 3) true) t k true 1 + term (Wst t (k - 3) true) t k true 2 + 0)
  have hc := cert_e1_stable_m06 t k ht hk0 hk1
  rw [link_e1_stable_m06 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m07 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9)
    (hden : poly CertR10.e1_stable_m07_den t k ≠ 0) :
    base t k true - (term (Wst t (k - 3) true) t k true 0 + term (Wst t (k - 3) true) t k true 1 + term (Wst t (k - 3) true) t k true 2 + 0) = poly CertR10.e1_stable_m07_num t k / poly CertR10.e1_stable_m07_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true true true false CertR10.e1_stable_m07_num CertR10.e1_stable_m07_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m07 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < poly CertR10.e1_stable_m07_num t k ∧ 0 < poly CertR10.e1_stable_m07_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_stable_m07_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m07_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m07_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m07_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m07_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m07 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < exprB (Wst t (k - 3) true) t k true true true true false := by
  show 0 < base t k true - (term (Wst t (k - 3) true) t k true 0 + term (Wst t (k - 3) true) t k true 1 + term (Wst t (k - 3) true) t k true 2 + 0)
  have hc := cert_e1_stable_m07 t k ht hk0 hk1
  rw [link_e1_stable_m07 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m08 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9)
    (hden : poly CertR10.e1_stable_m08_den t k ≠ 0) :
    base t k true - (0 + 0 + 0 + term (Wst t (k - 3) true) t k true 3) = poly CertR10.e1_stable_m08_num t k / poly CertR10.e1_stable_m08_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false false false true CertR10.e1_stable_m08_num CertR10.e1_stable_m08_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m08 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < poly CertR10.e1_stable_m08_num t k ∧ 0 < poly CertR10.e1_stable_m08_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_stable_m08_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m08_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m08_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m08_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m08_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m08 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < exprB (Wst t (k - 3) true) t k true false false false true := by
  show 0 < base t k true - (0 + 0 + 0 + term (Wst t (k - 3) true) t k true 3)
  have hc := cert_e1_stable_m08 t k ht hk0 hk1
  rw [link_e1_stable_m08 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m09 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9)
    (hden : poly CertR10.e1_stable_m09_den t k ≠ 0) :
    base t k true - (term (Wst t (k - 3) true) t k true 0 + 0 + 0 + term (Wst t (k - 3) true) t k true 3) = poly CertR10.e1_stable_m09_num t k / poly CertR10.e1_stable_m09_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true false false true CertR10.e1_stable_m09_num CertR10.e1_stable_m09_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m09 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < poly CertR10.e1_stable_m09_num t k ∧ 0 < poly CertR10.e1_stable_m09_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_stable_m09_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m09_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m09_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m09_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m09_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m09 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < exprB (Wst t (k - 3) true) t k true true false false true := by
  show 0 < base t k true - (term (Wst t (k - 3) true) t k true 0 + 0 + 0 + term (Wst t (k - 3) true) t k true 3)
  have hc := cert_e1_stable_m09 t k ht hk0 hk1
  rw [link_e1_stable_m09 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m10 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9)
    (hden : poly CertR10.e1_stable_m10_den t k ≠ 0) :
    base t k true - (0 + term (Wst t (k - 3) true) t k true 1 + 0 + term (Wst t (k - 3) true) t k true 3) = poly CertR10.e1_stable_m10_num t k / poly CertR10.e1_stable_m10_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false true false true CertR10.e1_stable_m10_num CertR10.e1_stable_m10_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m10 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < poly CertR10.e1_stable_m10_num t k ∧ 0 < poly CertR10.e1_stable_m10_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_stable_m10_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m10_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m10_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m10_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m10_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m10 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < exprB (Wst t (k - 3) true) t k true false true false true := by
  show 0 < base t k true - (0 + term (Wst t (k - 3) true) t k true 1 + 0 + term (Wst t (k - 3) true) t k true 3)
  have hc := cert_e1_stable_m10 t k ht hk0 hk1
  rw [link_e1_stable_m10 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m11 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9)
    (hden : poly CertR10.e1_stable_m11_den t k ≠ 0) :
    base t k true - (term (Wst t (k - 3) true) t k true 0 + term (Wst t (k - 3) true) t k true 1 + 0 + term (Wst t (k - 3) true) t k true 3) = poly CertR10.e1_stable_m11_num t k / poly CertR10.e1_stable_m11_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true true false true CertR10.e1_stable_m11_num CertR10.e1_stable_m11_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m11 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < poly CertR10.e1_stable_m11_num t k ∧ 0 < poly CertR10.e1_stable_m11_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_stable_m11_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m11_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m11_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m11_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m11_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m11 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < exprB (Wst t (k - 3) true) t k true true true false true := by
  show 0 < base t k true - (term (Wst t (k - 3) true) t k true 0 + term (Wst t (k - 3) true) t k true 1 + 0 + term (Wst t (k - 3) true) t k true 3)
  have hc := cert_e1_stable_m11 t k ht hk0 hk1
  rw [link_e1_stable_m11 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m12 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9)
    (hden : poly CertR10.e1_stable_m12_den t k ≠ 0) :
    base t k true - (0 + 0 + term (Wst t (k - 3) true) t k true 2 + term (Wst t (k - 3) true) t k true 3) = poly CertR10.e1_stable_m12_num t k / poly CertR10.e1_stable_m12_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false false true true CertR10.e1_stable_m12_num CertR10.e1_stable_m12_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m12 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < poly CertR10.e1_stable_m12_num t k ∧ 0 < poly CertR10.e1_stable_m12_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_stable_m12_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m12_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m12_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m12_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m12_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m12 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < exprB (Wst t (k - 3) true) t k true false false true true := by
  show 0 < base t k true - (0 + 0 + term (Wst t (k - 3) true) t k true 2 + term (Wst t (k - 3) true) t k true 3)
  have hc := cert_e1_stable_m12 t k ht hk0 hk1
  rw [link_e1_stable_m12 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m13 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9)
    (hden : poly CertR10.e1_stable_m13_den t k ≠ 0) :
    base t k true - (term (Wst t (k - 3) true) t k true 0 + 0 + term (Wst t (k - 3) true) t k true 2 + term (Wst t (k - 3) true) t k true 3) = poly CertR10.e1_stable_m13_num t k / poly CertR10.e1_stable_m13_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true false true true CertR10.e1_stable_m13_num CertR10.e1_stable_m13_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m13 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < poly CertR10.e1_stable_m13_num t k ∧ 0 < poly CertR10.e1_stable_m13_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_stable_m13_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m13_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m13_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m13_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m13_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m13 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < exprB (Wst t (k - 3) true) t k true true false true true := by
  show 0 < base t k true - (term (Wst t (k - 3) true) t k true 0 + 0 + term (Wst t (k - 3) true) t k true 2 + term (Wst t (k - 3) true) t k true 3)
  have hc := cert_e1_stable_m13 t k ht hk0 hk1
  rw [link_e1_stable_m13 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m14 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9)
    (hden : poly CertR10.e1_stable_m14_den t k ≠ 0) :
    base t k true - (0 + term (Wst t (k - 3) true) t k true 1 + term (Wst t (k - 3) true) t k true 2 + term (Wst t (k - 3) true) t k true 3) = poly CertR10.e1_stable_m14_num t k / poly CertR10.e1_stable_m14_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k false true true true CertR10.e1_stable_m14_num CertR10.e1_stable_m14_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m14 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < poly CertR10.e1_stable_m14_num t k ∧ 0 < poly CertR10.e1_stable_m14_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_stable_m14_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m14_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m14_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m14_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m14_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m14 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < exprB (Wst t (k - 3) true) t k true false true true true := by
  show 0 < base t k true - (0 + term (Wst t (k - 3) true) t k true 1 + term (Wst t (k - 3) true) t k true 2 + term (Wst t (k - 3) true) t k true 3)
  have hc := cert_e1_stable_m14 t k ht hk0 hk1
  rw [link_e1_stable_m14 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_stable_m15 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9)
    (hden : poly CertR10.e1_stable_m15_den t k ≠ 0) :
    base t k true - (term (Wst t (k - 3) true) t k true 0 + term (Wst t (k - 3) true) t k true 1 + term (Wst t (k - 3) true) t k true 2 + term (Wst t (k - 3) true) t k true 3) = poly CertR10.e1_stable_m15_num t k / poly CertR10.e1_stable_m15_den t k := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t k true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t k true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t k true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t k true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact link1 t k true true true true CertR10.e1_stable_m15_num CertR10.e1_stable_m15_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_stable_m15 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < poly CertR10.e1_stable_m15_num t k ∧ 0 < poly CertR10.e1_stable_m15_den t k := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_stable_m15_early t k ht h3 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  rcases le_total t 24 with h24 | h24
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m15_midFixed t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m15_midScaled t k h3 h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
  · rcases le_total k 8 with h8 | h8
    · exact CertR10.e1_stable_m15_rayFixed t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)
    · exact CertR10.e1_stable_m15_rayScaled t k h24 (by simp only [Band.lower]; push_cast; linarith)
        (by simp only [Band.upper]; push_cast; linarith)

theorem pos_e1_stable_m15 (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) :
    0 < exprB (Wst t (k - 3) true) t k true true true true true := by
  show 0 < base t k true - (term (Wst t (k - 3) true) t k true 0 + term (Wst t (k - 3) true) t k true 1 + term (Wst t (k - 3) true) t k true 2 + term (Wst t (k - 3) true) t k true 3)
  have hc := cert_e1_stable_m15 t k ht hk0 hk1
  rw [link_e1_stable_m15 t k ht hk0 hk1 hc.2.ne']
  exact div_pos hc.1 hc.2

theorem cert_pos_e1_stable (t k : ℚ) (ht : 0 ≤ t) (hk0 : 4 ≤ k) (hk1 : 2 * k ≤ 3 * t + 9) (b₀ b₁ b₂ b₃ : Bool) :
    0 < exprB (Wst t (k - 3) true) t k true b₀ b₁ b₂ b₃ := by
  match b₀, b₁, b₂, b₃ with
  | false, false, false, false => exact pos_e1_stable_m00 t k ht hk0 hk1
  | true, false, false, false => exact pos_e1_stable_m01 t k ht hk0 hk1
  | false, true, false, false => exact pos_e1_stable_m02 t k ht hk0 hk1
  | true, true, false, false => exact pos_e1_stable_m03 t k ht hk0 hk1
  | false, false, true, false => exact pos_e1_stable_m04 t k ht hk0 hk1
  | true, false, true, false => exact pos_e1_stable_m05 t k ht hk0 hk1
  | false, true, true, false => exact pos_e1_stable_m06 t k ht hk0 hk1
  | true, true, true, false => exact pos_e1_stable_m07 t k ht hk0 hk1
  | false, false, false, true => exact pos_e1_stable_m08 t k ht hk0 hk1
  | true, false, false, true => exact pos_e1_stable_m09 t k ht hk0 hk1
  | false, true, false, true => exact pos_e1_stable_m10 t k ht hk0 hk1
  | true, true, false, true => exact pos_e1_stable_m11 t k ht hk0 hk1
  | false, false, true, true => exact pos_e1_stable_m12 t k ht hk0 hk1
  | true, false, true, true => exact pos_e1_stable_m13 t k ht hk0 hk1
  | false, true, true, true => exact pos_e1_stable_m14 t k ht hk0 hk1
  | true, true, true, true => exact pos_e1_stable_m15 t k ht hk0 hk1

theorem link_e0_k3_m00 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e0_k3_m00_den t ≠ 0) :
    base t 3 false - (0 + 0 + 0 + 0) = uni CertR10.e0_k3_m00_num t / uni CertR10.e0_k3_m00_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK30 t false false false false CertR10.e0_k3_m00_num CertR10.e0_k3_m00_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k3_m00 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e0_k3_m00_num t ∧ 0 < uni CertR10.e0_k3_m00_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_k3_m00_early t ht h3
  · exact CertR10.e0_k3_m00_ray t h3

theorem pos_e0_k3_m00 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 false) t 3 false false false false false := by
  show 0 < base t 3 false - (0 + 0 + 0 + 0)
  have hc := cert_e0_k3_m00 t ht
  rw [link_e0_k3_m00 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k3_m01 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e0_k3_m01_den t ≠ 0) :
    base t 3 false - (term (Wst t 0 false) t 3 false 0 + 0 + 0 + 0) = uni CertR10.e0_k3_m01_num t / uni CertR10.e0_k3_m01_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK30 t true false false false CertR10.e0_k3_m01_num CertR10.e0_k3_m01_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k3_m01 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e0_k3_m01_num t ∧ 0 < uni CertR10.e0_k3_m01_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_k3_m01_early t ht h3
  · exact CertR10.e0_k3_m01_ray t h3

theorem pos_e0_k3_m01 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 false) t 3 false true false false false := by
  show 0 < base t 3 false - (term (Wst t 0 false) t 3 false 0 + 0 + 0 + 0)
  have hc := cert_e0_k3_m01 t ht
  rw [link_e0_k3_m01 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k3_m02 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e0_k3_m02_den t ≠ 0) :
    base t 3 false - (0 + term (Wst t 0 false) t 3 false 1 + 0 + 0) = uni CertR10.e0_k3_m02_num t / uni CertR10.e0_k3_m02_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK30 t false true false false CertR10.e0_k3_m02_num CertR10.e0_k3_m02_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k3_m02 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e0_k3_m02_num t ∧ 0 < uni CertR10.e0_k3_m02_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_k3_m02_early t ht h3
  · exact CertR10.e0_k3_m02_ray t h3

theorem pos_e0_k3_m02 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 false) t 3 false false true false false := by
  show 0 < base t 3 false - (0 + term (Wst t 0 false) t 3 false 1 + 0 + 0)
  have hc := cert_e0_k3_m02 t ht
  rw [link_e0_k3_m02 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k3_m03 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e0_k3_m03_den t ≠ 0) :
    base t 3 false - (term (Wst t 0 false) t 3 false 0 + term (Wst t 0 false) t 3 false 1 + 0 + 0) = uni CertR10.e0_k3_m03_num t / uni CertR10.e0_k3_m03_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK30 t true true false false CertR10.e0_k3_m03_num CertR10.e0_k3_m03_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k3_m03 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e0_k3_m03_num t ∧ 0 < uni CertR10.e0_k3_m03_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_k3_m03_early t ht h3
  · exact CertR10.e0_k3_m03_ray t h3

theorem pos_e0_k3_m03 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 false) t 3 false true true false false := by
  show 0 < base t 3 false - (term (Wst t 0 false) t 3 false 0 + term (Wst t 0 false) t 3 false 1 + 0 + 0)
  have hc := cert_e0_k3_m03 t ht
  rw [link_e0_k3_m03 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k3_m04 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e0_k3_m04_den t ≠ 0) :
    base t 3 false - (0 + 0 + term (Wst t 0 false) t 3 false 2 + 0) = uni CertR10.e0_k3_m04_num t / uni CertR10.e0_k3_m04_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK30 t false false true false CertR10.e0_k3_m04_num CertR10.e0_k3_m04_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k3_m04 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e0_k3_m04_num t ∧ 0 < uni CertR10.e0_k3_m04_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_k3_m04_early t ht h3
  · exact CertR10.e0_k3_m04_ray t h3

theorem pos_e0_k3_m04 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 false) t 3 false false false true false := by
  show 0 < base t 3 false - (0 + 0 + term (Wst t 0 false) t 3 false 2 + 0)
  have hc := cert_e0_k3_m04 t ht
  rw [link_e0_k3_m04 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k3_m05 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e0_k3_m05_den t ≠ 0) :
    base t 3 false - (term (Wst t 0 false) t 3 false 0 + 0 + term (Wst t 0 false) t 3 false 2 + 0) = uni CertR10.e0_k3_m05_num t / uni CertR10.e0_k3_m05_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK30 t true false true false CertR10.e0_k3_m05_num CertR10.e0_k3_m05_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k3_m05 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e0_k3_m05_num t ∧ 0 < uni CertR10.e0_k3_m05_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_k3_m05_early t ht h3
  · exact CertR10.e0_k3_m05_ray t h3

theorem pos_e0_k3_m05 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 false) t 3 false true false true false := by
  show 0 < base t 3 false - (term (Wst t 0 false) t 3 false 0 + 0 + term (Wst t 0 false) t 3 false 2 + 0)
  have hc := cert_e0_k3_m05 t ht
  rw [link_e0_k3_m05 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k3_m06 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e0_k3_m06_den t ≠ 0) :
    base t 3 false - (0 + term (Wst t 0 false) t 3 false 1 + term (Wst t 0 false) t 3 false 2 + 0) = uni CertR10.e0_k3_m06_num t / uni CertR10.e0_k3_m06_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK30 t false true true false CertR10.e0_k3_m06_num CertR10.e0_k3_m06_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k3_m06 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e0_k3_m06_num t ∧ 0 < uni CertR10.e0_k3_m06_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_k3_m06_early t ht h3
  · exact CertR10.e0_k3_m06_ray t h3

theorem pos_e0_k3_m06 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 false) t 3 false false true true false := by
  show 0 < base t 3 false - (0 + term (Wst t 0 false) t 3 false 1 + term (Wst t 0 false) t 3 false 2 + 0)
  have hc := cert_e0_k3_m06 t ht
  rw [link_e0_k3_m06 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k3_m07 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e0_k3_m07_den t ≠ 0) :
    base t 3 false - (term (Wst t 0 false) t 3 false 0 + term (Wst t 0 false) t 3 false 1 + term (Wst t 0 false) t 3 false 2 + 0) = uni CertR10.e0_k3_m07_num t / uni CertR10.e0_k3_m07_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK30 t true true true false CertR10.e0_k3_m07_num CertR10.e0_k3_m07_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k3_m07 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e0_k3_m07_num t ∧ 0 < uni CertR10.e0_k3_m07_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_k3_m07_early t ht h3
  · exact CertR10.e0_k3_m07_ray t h3

theorem pos_e0_k3_m07 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 false) t 3 false true true true false := by
  show 0 < base t 3 false - (term (Wst t 0 false) t 3 false 0 + term (Wst t 0 false) t 3 false 1 + term (Wst t 0 false) t 3 false 2 + 0)
  have hc := cert_e0_k3_m07 t ht
  rw [link_e0_k3_m07 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k3_m08 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e0_k3_m08_den t ≠ 0) :
    base t 3 false - (0 + 0 + 0 + term (Wst t 0 false) t 3 false 3) = uni CertR10.e0_k3_m08_num t / uni CertR10.e0_k3_m08_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK30 t false false false true CertR10.e0_k3_m08_num CertR10.e0_k3_m08_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k3_m08 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e0_k3_m08_num t ∧ 0 < uni CertR10.e0_k3_m08_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_k3_m08_early t ht h3
  · exact CertR10.e0_k3_m08_ray t h3

theorem pos_e0_k3_m08 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 false) t 3 false false false false true := by
  show 0 < base t 3 false - (0 + 0 + 0 + term (Wst t 0 false) t 3 false 3)
  have hc := cert_e0_k3_m08 t ht
  rw [link_e0_k3_m08 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k3_m09 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e0_k3_m09_den t ≠ 0) :
    base t 3 false - (term (Wst t 0 false) t 3 false 0 + 0 + 0 + term (Wst t 0 false) t 3 false 3) = uni CertR10.e0_k3_m09_num t / uni CertR10.e0_k3_m09_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK30 t true false false true CertR10.e0_k3_m09_num CertR10.e0_k3_m09_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k3_m09 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e0_k3_m09_num t ∧ 0 < uni CertR10.e0_k3_m09_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_k3_m09_early t ht h3
  · exact CertR10.e0_k3_m09_ray t h3

theorem pos_e0_k3_m09 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 false) t 3 false true false false true := by
  show 0 < base t 3 false - (term (Wst t 0 false) t 3 false 0 + 0 + 0 + term (Wst t 0 false) t 3 false 3)
  have hc := cert_e0_k3_m09 t ht
  rw [link_e0_k3_m09 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k3_m10 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e0_k3_m10_den t ≠ 0) :
    base t 3 false - (0 + term (Wst t 0 false) t 3 false 1 + 0 + term (Wst t 0 false) t 3 false 3) = uni CertR10.e0_k3_m10_num t / uni CertR10.e0_k3_m10_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK30 t false true false true CertR10.e0_k3_m10_num CertR10.e0_k3_m10_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k3_m10 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e0_k3_m10_num t ∧ 0 < uni CertR10.e0_k3_m10_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_k3_m10_early t ht h3
  · exact CertR10.e0_k3_m10_ray t h3

theorem pos_e0_k3_m10 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 false) t 3 false false true false true := by
  show 0 < base t 3 false - (0 + term (Wst t 0 false) t 3 false 1 + 0 + term (Wst t 0 false) t 3 false 3)
  have hc := cert_e0_k3_m10 t ht
  rw [link_e0_k3_m10 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k3_m11 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e0_k3_m11_den t ≠ 0) :
    base t 3 false - (term (Wst t 0 false) t 3 false 0 + term (Wst t 0 false) t 3 false 1 + 0 + term (Wst t 0 false) t 3 false 3) = uni CertR10.e0_k3_m11_num t / uni CertR10.e0_k3_m11_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK30 t true true false true CertR10.e0_k3_m11_num CertR10.e0_k3_m11_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k3_m11 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e0_k3_m11_num t ∧ 0 < uni CertR10.e0_k3_m11_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_k3_m11_early t ht h3
  · exact CertR10.e0_k3_m11_ray t h3

theorem pos_e0_k3_m11 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 false) t 3 false true true false true := by
  show 0 < base t 3 false - (term (Wst t 0 false) t 3 false 0 + term (Wst t 0 false) t 3 false 1 + 0 + term (Wst t 0 false) t 3 false 3)
  have hc := cert_e0_k3_m11 t ht
  rw [link_e0_k3_m11 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k3_m12 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e0_k3_m12_den t ≠ 0) :
    base t 3 false - (0 + 0 + term (Wst t 0 false) t 3 false 2 + term (Wst t 0 false) t 3 false 3) = uni CertR10.e0_k3_m12_num t / uni CertR10.e0_k3_m12_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK30 t false false true true CertR10.e0_k3_m12_num CertR10.e0_k3_m12_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k3_m12 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e0_k3_m12_num t ∧ 0 < uni CertR10.e0_k3_m12_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_k3_m12_early t ht h3
  · exact CertR10.e0_k3_m12_ray t h3

theorem pos_e0_k3_m12 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 false) t 3 false false false true true := by
  show 0 < base t 3 false - (0 + 0 + term (Wst t 0 false) t 3 false 2 + term (Wst t 0 false) t 3 false 3)
  have hc := cert_e0_k3_m12 t ht
  rw [link_e0_k3_m12 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k3_m13 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e0_k3_m13_den t ≠ 0) :
    base t 3 false - (term (Wst t 0 false) t 3 false 0 + 0 + term (Wst t 0 false) t 3 false 2 + term (Wst t 0 false) t 3 false 3) = uni CertR10.e0_k3_m13_num t / uni CertR10.e0_k3_m13_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK30 t true false true true CertR10.e0_k3_m13_num CertR10.e0_k3_m13_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k3_m13 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e0_k3_m13_num t ∧ 0 < uni CertR10.e0_k3_m13_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_k3_m13_early t ht h3
  · exact CertR10.e0_k3_m13_ray t h3

theorem pos_e0_k3_m13 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 false) t 3 false true false true true := by
  show 0 < base t 3 false - (term (Wst t 0 false) t 3 false 0 + 0 + term (Wst t 0 false) t 3 false 2 + term (Wst t 0 false) t 3 false 3)
  have hc := cert_e0_k3_m13 t ht
  rw [link_e0_k3_m13 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k3_m14 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e0_k3_m14_den t ≠ 0) :
    base t 3 false - (0 + term (Wst t 0 false) t 3 false 1 + term (Wst t 0 false) t 3 false 2 + term (Wst t 0 false) t 3 false 3) = uni CertR10.e0_k3_m14_num t / uni CertR10.e0_k3_m14_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK30 t false true true true CertR10.e0_k3_m14_num CertR10.e0_k3_m14_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k3_m14 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e0_k3_m14_num t ∧ 0 < uni CertR10.e0_k3_m14_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_k3_m14_early t ht h3
  · exact CertR10.e0_k3_m14_ray t h3

theorem pos_e0_k3_m14 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 false) t 3 false false true true true := by
  show 0 < base t 3 false - (0 + term (Wst t 0 false) t 3 false 1 + term (Wst t 0 false) t 3 false 2 + term (Wst t 0 false) t 3 false 3)
  have hc := cert_e0_k3_m14 t ht
  rw [link_e0_k3_m14 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e0_k3_m15 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e0_k3_m15_den t ≠ 0) :
    base t 3 false - (term (Wst t 0 false) t 3 false 0 + term (Wst t 0 false) t 3 false 1 + term (Wst t 0 false) t 3 false 2 + term (Wst t 0 false) t 3 false 3) = uni CertR10.e0_k3_m15_num t / uni CertR10.e0_k3_m15_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 false - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 false - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 false - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 false - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK30 t true true true true CertR10.e0_k3_m15_num CertR10.e0_k3_m15_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e0_k3_m15 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e0_k3_m15_num t ∧ 0 < uni CertR10.e0_k3_m15_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e0_k3_m15_early t ht h3
  · exact CertR10.e0_k3_m15_ray t h3

theorem pos_e0_k3_m15 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 false) t 3 false true true true true := by
  show 0 < base t 3 false - (term (Wst t 0 false) t 3 false 0 + term (Wst t 0 false) t 3 false 1 + term (Wst t 0 false) t 3 false 2 + term (Wst t 0 false) t 3 false 3)
  have hc := cert_e0_k3_m15 t ht
  rw [link_e0_k3_m15 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem cert_pos_e0_k3 (t : ℚ) (ht : 0 ≤ t)  (b₀ b₁ b₂ b₃ : Bool) :
    0 < exprB (Wst t 0 false) t 3 false b₀ b₁ b₂ b₃ := by
  match b₀, b₁, b₂, b₃ with
  | false, false, false, false => exact pos_e0_k3_m00 t ht
  | true, false, false, false => exact pos_e0_k3_m01 t ht
  | false, true, false, false => exact pos_e0_k3_m02 t ht
  | true, true, false, false => exact pos_e0_k3_m03 t ht
  | false, false, true, false => exact pos_e0_k3_m04 t ht
  | true, false, true, false => exact pos_e0_k3_m05 t ht
  | false, true, true, false => exact pos_e0_k3_m06 t ht
  | true, true, true, false => exact pos_e0_k3_m07 t ht
  | false, false, false, true => exact pos_e0_k3_m08 t ht
  | true, false, false, true => exact pos_e0_k3_m09 t ht
  | false, true, false, true => exact pos_e0_k3_m10 t ht
  | true, true, false, true => exact pos_e0_k3_m11 t ht
  | false, false, true, true => exact pos_e0_k3_m12 t ht
  | true, false, true, true => exact pos_e0_k3_m13 t ht
  | false, true, true, true => exact pos_e0_k3_m14 t ht
  | true, true, true, true => exact pos_e0_k3_m15 t ht

theorem link_e1_k3_m00 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k3_m00_den t ≠ 0) :
    base t 3 true - (0 + 0 + 0 + 0) = uni CertR10.e1_k3_m00_num t / uni CertR10.e1_k3_m00_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK31 t false false false false CertR10.e1_k3_m00_num CertR10.e1_k3_m00_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k3_m00 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k3_m00_num t ∧ 0 < uni CertR10.e1_k3_m00_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k3_m00_early t ht h3
  · exact CertR10.e1_k3_m00_ray t h3

theorem pos_e1_k3_m00 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 true) t 3 true false false false false := by
  show 0 < base t 3 true - (0 + 0 + 0 + 0)
  have hc := cert_e1_k3_m00 t ht
  rw [link_e1_k3_m00 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k3_m01 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k3_m01_den t ≠ 0) :
    base t 3 true - (term (Wst t 0 true) t 3 true 0 + 0 + 0 + 0) = uni CertR10.e1_k3_m01_num t / uni CertR10.e1_k3_m01_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK31 t true false false false CertR10.e1_k3_m01_num CertR10.e1_k3_m01_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k3_m01 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k3_m01_num t ∧ 0 < uni CertR10.e1_k3_m01_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k3_m01_early t ht h3
  · exact CertR10.e1_k3_m01_ray t h3

theorem pos_e1_k3_m01 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 true) t 3 true true false false false := by
  show 0 < base t 3 true - (term (Wst t 0 true) t 3 true 0 + 0 + 0 + 0)
  have hc := cert_e1_k3_m01 t ht
  rw [link_e1_k3_m01 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k3_m02 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k3_m02_den t ≠ 0) :
    base t 3 true - (0 + term (Wst t 0 true) t 3 true 1 + 0 + 0) = uni CertR10.e1_k3_m02_num t / uni CertR10.e1_k3_m02_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK31 t false true false false CertR10.e1_k3_m02_num CertR10.e1_k3_m02_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k3_m02 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k3_m02_num t ∧ 0 < uni CertR10.e1_k3_m02_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k3_m02_early t ht h3
  · exact CertR10.e1_k3_m02_ray t h3

theorem pos_e1_k3_m02 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 true) t 3 true false true false false := by
  show 0 < base t 3 true - (0 + term (Wst t 0 true) t 3 true 1 + 0 + 0)
  have hc := cert_e1_k3_m02 t ht
  rw [link_e1_k3_m02 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k3_m03 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k3_m03_den t ≠ 0) :
    base t 3 true - (term (Wst t 0 true) t 3 true 0 + term (Wst t 0 true) t 3 true 1 + 0 + 0) = uni CertR10.e1_k3_m03_num t / uni CertR10.e1_k3_m03_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK31 t true true false false CertR10.e1_k3_m03_num CertR10.e1_k3_m03_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k3_m03 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k3_m03_num t ∧ 0 < uni CertR10.e1_k3_m03_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k3_m03_early t ht h3
  · exact CertR10.e1_k3_m03_ray t h3

theorem pos_e1_k3_m03 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 true) t 3 true true true false false := by
  show 0 < base t 3 true - (term (Wst t 0 true) t 3 true 0 + term (Wst t 0 true) t 3 true 1 + 0 + 0)
  have hc := cert_e1_k3_m03 t ht
  rw [link_e1_k3_m03 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k3_m04 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k3_m04_den t ≠ 0) :
    base t 3 true - (0 + 0 + term (Wst t 0 true) t 3 true 2 + 0) = uni CertR10.e1_k3_m04_num t / uni CertR10.e1_k3_m04_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK31 t false false true false CertR10.e1_k3_m04_num CertR10.e1_k3_m04_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k3_m04 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k3_m04_num t ∧ 0 < uni CertR10.e1_k3_m04_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k3_m04_early t ht h3
  · exact CertR10.e1_k3_m04_ray t h3

theorem pos_e1_k3_m04 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 true) t 3 true false false true false := by
  show 0 < base t 3 true - (0 + 0 + term (Wst t 0 true) t 3 true 2 + 0)
  have hc := cert_e1_k3_m04 t ht
  rw [link_e1_k3_m04 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k3_m05 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k3_m05_den t ≠ 0) :
    base t 3 true - (term (Wst t 0 true) t 3 true 0 + 0 + term (Wst t 0 true) t 3 true 2 + 0) = uni CertR10.e1_k3_m05_num t / uni CertR10.e1_k3_m05_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK31 t true false true false CertR10.e1_k3_m05_num CertR10.e1_k3_m05_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k3_m05 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k3_m05_num t ∧ 0 < uni CertR10.e1_k3_m05_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k3_m05_early t ht h3
  · exact CertR10.e1_k3_m05_ray t h3

theorem pos_e1_k3_m05 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 true) t 3 true true false true false := by
  show 0 < base t 3 true - (term (Wst t 0 true) t 3 true 0 + 0 + term (Wst t 0 true) t 3 true 2 + 0)
  have hc := cert_e1_k3_m05 t ht
  rw [link_e1_k3_m05 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k3_m06 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k3_m06_den t ≠ 0) :
    base t 3 true - (0 + term (Wst t 0 true) t 3 true 1 + term (Wst t 0 true) t 3 true 2 + 0) = uni CertR10.e1_k3_m06_num t / uni CertR10.e1_k3_m06_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK31 t false true true false CertR10.e1_k3_m06_num CertR10.e1_k3_m06_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k3_m06 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k3_m06_num t ∧ 0 < uni CertR10.e1_k3_m06_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k3_m06_early t ht h3
  · exact CertR10.e1_k3_m06_ray t h3

theorem pos_e1_k3_m06 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 true) t 3 true false true true false := by
  show 0 < base t 3 true - (0 + term (Wst t 0 true) t 3 true 1 + term (Wst t 0 true) t 3 true 2 + 0)
  have hc := cert_e1_k3_m06 t ht
  rw [link_e1_k3_m06 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k3_m07 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k3_m07_den t ≠ 0) :
    base t 3 true - (term (Wst t 0 true) t 3 true 0 + term (Wst t 0 true) t 3 true 1 + term (Wst t 0 true) t 3 true 2 + 0) = uni CertR10.e1_k3_m07_num t / uni CertR10.e1_k3_m07_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK31 t true true true false CertR10.e1_k3_m07_num CertR10.e1_k3_m07_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k3_m07 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k3_m07_num t ∧ 0 < uni CertR10.e1_k3_m07_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k3_m07_early t ht h3
  · exact CertR10.e1_k3_m07_ray t h3

theorem pos_e1_k3_m07 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 true) t 3 true true true true false := by
  show 0 < base t 3 true - (term (Wst t 0 true) t 3 true 0 + term (Wst t 0 true) t 3 true 1 + term (Wst t 0 true) t 3 true 2 + 0)
  have hc := cert_e1_k3_m07 t ht
  rw [link_e1_k3_m07 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k3_m08 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k3_m08_den t ≠ 0) :
    base t 3 true - (0 + 0 + 0 + term (Wst t 0 true) t 3 true 3) = uni CertR10.e1_k3_m08_num t / uni CertR10.e1_k3_m08_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK31 t false false false true CertR10.e1_k3_m08_num CertR10.e1_k3_m08_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k3_m08 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k3_m08_num t ∧ 0 < uni CertR10.e1_k3_m08_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k3_m08_early t ht h3
  · exact CertR10.e1_k3_m08_ray t h3

theorem pos_e1_k3_m08 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 true) t 3 true false false false true := by
  show 0 < base t 3 true - (0 + 0 + 0 + term (Wst t 0 true) t 3 true 3)
  have hc := cert_e1_k3_m08 t ht
  rw [link_e1_k3_m08 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k3_m09 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k3_m09_den t ≠ 0) :
    base t 3 true - (term (Wst t 0 true) t 3 true 0 + 0 + 0 + term (Wst t 0 true) t 3 true 3) = uni CertR10.e1_k3_m09_num t / uni CertR10.e1_k3_m09_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK31 t true false false true CertR10.e1_k3_m09_num CertR10.e1_k3_m09_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k3_m09 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k3_m09_num t ∧ 0 < uni CertR10.e1_k3_m09_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k3_m09_early t ht h3
  · exact CertR10.e1_k3_m09_ray t h3

theorem pos_e1_k3_m09 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 true) t 3 true true false false true := by
  show 0 < base t 3 true - (term (Wst t 0 true) t 3 true 0 + 0 + 0 + term (Wst t 0 true) t 3 true 3)
  have hc := cert_e1_k3_m09 t ht
  rw [link_e1_k3_m09 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k3_m10 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k3_m10_den t ≠ 0) :
    base t 3 true - (0 + term (Wst t 0 true) t 3 true 1 + 0 + term (Wst t 0 true) t 3 true 3) = uni CertR10.e1_k3_m10_num t / uni CertR10.e1_k3_m10_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK31 t false true false true CertR10.e1_k3_m10_num CertR10.e1_k3_m10_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k3_m10 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k3_m10_num t ∧ 0 < uni CertR10.e1_k3_m10_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k3_m10_early t ht h3
  · exact CertR10.e1_k3_m10_ray t h3

theorem pos_e1_k3_m10 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 true) t 3 true false true false true := by
  show 0 < base t 3 true - (0 + term (Wst t 0 true) t 3 true 1 + 0 + term (Wst t 0 true) t 3 true 3)
  have hc := cert_e1_k3_m10 t ht
  rw [link_e1_k3_m10 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k3_m11 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k3_m11_den t ≠ 0) :
    base t 3 true - (term (Wst t 0 true) t 3 true 0 + term (Wst t 0 true) t 3 true 1 + 0 + term (Wst t 0 true) t 3 true 3) = uni CertR10.e1_k3_m11_num t / uni CertR10.e1_k3_m11_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK31 t true true false true CertR10.e1_k3_m11_num CertR10.e1_k3_m11_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k3_m11 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k3_m11_num t ∧ 0 < uni CertR10.e1_k3_m11_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k3_m11_early t ht h3
  · exact CertR10.e1_k3_m11_ray t h3

theorem pos_e1_k3_m11 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 true) t 3 true true true false true := by
  show 0 < base t 3 true - (term (Wst t 0 true) t 3 true 0 + term (Wst t 0 true) t 3 true 1 + 0 + term (Wst t 0 true) t 3 true 3)
  have hc := cert_e1_k3_m11 t ht
  rw [link_e1_k3_m11 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k3_m12 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k3_m12_den t ≠ 0) :
    base t 3 true - (0 + 0 + term (Wst t 0 true) t 3 true 2 + term (Wst t 0 true) t 3 true 3) = uni CertR10.e1_k3_m12_num t / uni CertR10.e1_k3_m12_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK31 t false false true true CertR10.e1_k3_m12_num CertR10.e1_k3_m12_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k3_m12 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k3_m12_num t ∧ 0 < uni CertR10.e1_k3_m12_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k3_m12_early t ht h3
  · exact CertR10.e1_k3_m12_ray t h3

theorem pos_e1_k3_m12 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 true) t 3 true false false true true := by
  show 0 < base t 3 true - (0 + 0 + term (Wst t 0 true) t 3 true 2 + term (Wst t 0 true) t 3 true 3)
  have hc := cert_e1_k3_m12 t ht
  rw [link_e1_k3_m12 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k3_m13 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k3_m13_den t ≠ 0) :
    base t 3 true - (term (Wst t 0 true) t 3 true 0 + 0 + term (Wst t 0 true) t 3 true 2 + term (Wst t 0 true) t 3 true 3) = uni CertR10.e1_k3_m13_num t / uni CertR10.e1_k3_m13_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK31 t true false true true CertR10.e1_k3_m13_num CertR10.e1_k3_m13_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k3_m13 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k3_m13_num t ∧ 0 < uni CertR10.e1_k3_m13_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k3_m13_early t ht h3
  · exact CertR10.e1_k3_m13_ray t h3

theorem pos_e1_k3_m13 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 true) t 3 true true false true true := by
  show 0 < base t 3 true - (term (Wst t 0 true) t 3 true 0 + 0 + term (Wst t 0 true) t 3 true 2 + term (Wst t 0 true) t 3 true 3)
  have hc := cert_e1_k3_m13 t ht
  rw [link_e1_k3_m13 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k3_m14 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k3_m14_den t ≠ 0) :
    base t 3 true - (0 + term (Wst t 0 true) t 3 true 1 + term (Wst t 0 true) t 3 true 2 + term (Wst t 0 true) t 3 true 3) = uni CertR10.e1_k3_m14_num t / uni CertR10.e1_k3_m14_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK31 t false true true true CertR10.e1_k3_m14_num CertR10.e1_k3_m14_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k3_m14 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k3_m14_num t ∧ 0 < uni CertR10.e1_k3_m14_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k3_m14_early t ht h3
  · exact CertR10.e1_k3_m14_ray t h3

theorem pos_e1_k3_m14 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 true) t 3 true false true true true := by
  show 0 < base t 3 true - (0 + term (Wst t 0 true) t 3 true 1 + term (Wst t 0 true) t 3 true 2 + term (Wst t 0 true) t 3 true 3)
  have hc := cert_e1_k3_m14 t ht
  rw [link_e1_k3_m14 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k3_m15 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k3_m15_den t ≠ 0) :
    base t 3 true - (term (Wst t 0 true) t 3 true 0 + term (Wst t 0 true) t 3 true 1 + term (Wst t 0 true) t 3 true 2 + term (Wst t 0 true) t 3 true 3) = uni CertR10.e1_k3_m15_num t / uni CertR10.e1_k3_m15_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 3 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 3 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 3 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 3 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK31 t true true true true CertR10.e1_k3_m15_num CertR10.e1_k3_m15_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k3_m15 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k3_m15_num t ∧ 0 < uni CertR10.e1_k3_m15_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k3_m15_early t ht h3
  · exact CertR10.e1_k3_m15_ray t h3

theorem pos_e1_k3_m15 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wst t 0 true) t 3 true true true true true := by
  show 0 < base t 3 true - (term (Wst t 0 true) t 3 true 0 + term (Wst t 0 true) t 3 true 1 + term (Wst t 0 true) t 3 true 2 + term (Wst t 0 true) t 3 true 3)
  have hc := cert_e1_k3_m15 t ht
  rw [link_e1_k3_m15 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem cert_pos_e1_k3 (t : ℚ) (ht : 0 ≤ t)  (b₀ b₁ b₂ b₃ : Bool) :
    0 < exprB (Wst t 0 true) t 3 true b₀ b₁ b₂ b₃ := by
  match b₀, b₁, b₂, b₃ with
  | false, false, false, false => exact pos_e1_k3_m00 t ht
  | true, false, false, false => exact pos_e1_k3_m01 t ht
  | false, true, false, false => exact pos_e1_k3_m02 t ht
  | true, true, false, false => exact pos_e1_k3_m03 t ht
  | false, false, true, false => exact pos_e1_k3_m04 t ht
  | true, false, true, false => exact pos_e1_k3_m05 t ht
  | false, true, true, false => exact pos_e1_k3_m06 t ht
  | true, true, true, false => exact pos_e1_k3_m07 t ht
  | false, false, false, true => exact pos_e1_k3_m08 t ht
  | true, false, false, true => exact pos_e1_k3_m09 t ht
  | false, true, false, true => exact pos_e1_k3_m10 t ht
  | true, true, false, true => exact pos_e1_k3_m11 t ht
  | false, false, true, true => exact pos_e1_k3_m12 t ht
  | true, false, true, true => exact pos_e1_k3_m13 t ht
  | false, true, true, true => exact pos_e1_k3_m14 t ht
  | true, true, true, true => exact pos_e1_k3_m15 t ht

theorem link_e1_k2_m00 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k2_m00_den t ≠ 0) :
    base t 2 true - (0 + 0 + 0 + 0) = uni CertR10.e1_k2_m00_num t / uni CertR10.e1_k2_m00_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK21 t false false false false CertR10.e1_k2_m00_num CertR10.e1_k2_m00_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k2_m00 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k2_m00_num t ∧ 0 < uni CertR10.e1_k2_m00_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k2_m00_early t ht h3
  · exact CertR10.e1_k2_m00_ray t h3

theorem pos_e1_k2_m00 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wk2 t) t 2 true false false false false := by
  show 0 < base t 2 true - (0 + 0 + 0 + 0)
  have hc := cert_e1_k2_m00 t ht
  rw [link_e1_k2_m00 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m01 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k2_m01_den t ≠ 0) :
    base t 2 true - (term (Wk2 t) t 2 true 0 + 0 + 0 + 0) = uni CertR10.e1_k2_m01_num t / uni CertR10.e1_k2_m01_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK21 t true false false false CertR10.e1_k2_m01_num CertR10.e1_k2_m01_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k2_m01 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k2_m01_num t ∧ 0 < uni CertR10.e1_k2_m01_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k2_m01_early t ht h3
  · exact CertR10.e1_k2_m01_ray t h3

theorem pos_e1_k2_m01 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wk2 t) t 2 true true false false false := by
  show 0 < base t 2 true - (term (Wk2 t) t 2 true 0 + 0 + 0 + 0)
  have hc := cert_e1_k2_m01 t ht
  rw [link_e1_k2_m01 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m02 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k2_m02_den t ≠ 0) :
    base t 2 true - (0 + term (Wk2 t) t 2 true 1 + 0 + 0) = uni CertR10.e1_k2_m02_num t / uni CertR10.e1_k2_m02_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK21 t false true false false CertR10.e1_k2_m02_num CertR10.e1_k2_m02_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k2_m02 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k2_m02_num t ∧ 0 < uni CertR10.e1_k2_m02_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k2_m02_early t ht h3
  · exact CertR10.e1_k2_m02_ray t h3

theorem pos_e1_k2_m02 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wk2 t) t 2 true false true false false := by
  show 0 < base t 2 true - (0 + term (Wk2 t) t 2 true 1 + 0 + 0)
  have hc := cert_e1_k2_m02 t ht
  rw [link_e1_k2_m02 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m03 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k2_m03_den t ≠ 0) :
    base t 2 true - (term (Wk2 t) t 2 true 0 + term (Wk2 t) t 2 true 1 + 0 + 0) = uni CertR10.e1_k2_m03_num t / uni CertR10.e1_k2_m03_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK21 t true true false false CertR10.e1_k2_m03_num CertR10.e1_k2_m03_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k2_m03 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k2_m03_num t ∧ 0 < uni CertR10.e1_k2_m03_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k2_m03_early t ht h3
  · exact CertR10.e1_k2_m03_ray t h3

theorem pos_e1_k2_m03 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wk2 t) t 2 true true true false false := by
  show 0 < base t 2 true - (term (Wk2 t) t 2 true 0 + term (Wk2 t) t 2 true 1 + 0 + 0)
  have hc := cert_e1_k2_m03 t ht
  rw [link_e1_k2_m03 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m04 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k2_m04_den t ≠ 0) :
    base t 2 true - (0 + 0 + term (Wk2 t) t 2 true 2 + 0) = uni CertR10.e1_k2_m04_num t / uni CertR10.e1_k2_m04_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK21 t false false true false CertR10.e1_k2_m04_num CertR10.e1_k2_m04_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k2_m04 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k2_m04_num t ∧ 0 < uni CertR10.e1_k2_m04_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k2_m04_early t ht h3
  · exact CertR10.e1_k2_m04_ray t h3

theorem pos_e1_k2_m04 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wk2 t) t 2 true false false true false := by
  show 0 < base t 2 true - (0 + 0 + term (Wk2 t) t 2 true 2 + 0)
  have hc := cert_e1_k2_m04 t ht
  rw [link_e1_k2_m04 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m05 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k2_m05_den t ≠ 0) :
    base t 2 true - (term (Wk2 t) t 2 true 0 + 0 + term (Wk2 t) t 2 true 2 + 0) = uni CertR10.e1_k2_m05_num t / uni CertR10.e1_k2_m05_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK21 t true false true false CertR10.e1_k2_m05_num CertR10.e1_k2_m05_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k2_m05 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k2_m05_num t ∧ 0 < uni CertR10.e1_k2_m05_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k2_m05_early t ht h3
  · exact CertR10.e1_k2_m05_ray t h3

theorem pos_e1_k2_m05 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wk2 t) t 2 true true false true false := by
  show 0 < base t 2 true - (term (Wk2 t) t 2 true 0 + 0 + term (Wk2 t) t 2 true 2 + 0)
  have hc := cert_e1_k2_m05 t ht
  rw [link_e1_k2_m05 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m06 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k2_m06_den t ≠ 0) :
    base t 2 true - (0 + term (Wk2 t) t 2 true 1 + term (Wk2 t) t 2 true 2 + 0) = uni CertR10.e1_k2_m06_num t / uni CertR10.e1_k2_m06_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK21 t false true true false CertR10.e1_k2_m06_num CertR10.e1_k2_m06_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k2_m06 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k2_m06_num t ∧ 0 < uni CertR10.e1_k2_m06_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k2_m06_early t ht h3
  · exact CertR10.e1_k2_m06_ray t h3

theorem pos_e1_k2_m06 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wk2 t) t 2 true false true true false := by
  show 0 < base t 2 true - (0 + term (Wk2 t) t 2 true 1 + term (Wk2 t) t 2 true 2 + 0)
  have hc := cert_e1_k2_m06 t ht
  rw [link_e1_k2_m06 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m07 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k2_m07_den t ≠ 0) :
    base t 2 true - (term (Wk2 t) t 2 true 0 + term (Wk2 t) t 2 true 1 + term (Wk2 t) t 2 true 2 + 0) = uni CertR10.e1_k2_m07_num t / uni CertR10.e1_k2_m07_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK21 t true true true false CertR10.e1_k2_m07_num CertR10.e1_k2_m07_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k2_m07 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k2_m07_num t ∧ 0 < uni CertR10.e1_k2_m07_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k2_m07_early t ht h3
  · exact CertR10.e1_k2_m07_ray t h3

theorem pos_e1_k2_m07 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wk2 t) t 2 true true true true false := by
  show 0 < base t 2 true - (term (Wk2 t) t 2 true 0 + term (Wk2 t) t 2 true 1 + term (Wk2 t) t 2 true 2 + 0)
  have hc := cert_e1_k2_m07 t ht
  rw [link_e1_k2_m07 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m08 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k2_m08_den t ≠ 0) :
    base t 2 true - (0 + 0 + 0 + term (Wk2 t) t 2 true 3) = uni CertR10.e1_k2_m08_num t / uni CertR10.e1_k2_m08_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK21 t false false false true CertR10.e1_k2_m08_num CertR10.e1_k2_m08_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k2_m08 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k2_m08_num t ∧ 0 < uni CertR10.e1_k2_m08_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k2_m08_early t ht h3
  · exact CertR10.e1_k2_m08_ray t h3

theorem pos_e1_k2_m08 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wk2 t) t 2 true false false false true := by
  show 0 < base t 2 true - (0 + 0 + 0 + term (Wk2 t) t 2 true 3)
  have hc := cert_e1_k2_m08 t ht
  rw [link_e1_k2_m08 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m09 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k2_m09_den t ≠ 0) :
    base t 2 true - (term (Wk2 t) t 2 true 0 + 0 + 0 + term (Wk2 t) t 2 true 3) = uni CertR10.e1_k2_m09_num t / uni CertR10.e1_k2_m09_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK21 t true false false true CertR10.e1_k2_m09_num CertR10.e1_k2_m09_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k2_m09 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k2_m09_num t ∧ 0 < uni CertR10.e1_k2_m09_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k2_m09_early t ht h3
  · exact CertR10.e1_k2_m09_ray t h3

theorem pos_e1_k2_m09 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wk2 t) t 2 true true false false true := by
  show 0 < base t 2 true - (term (Wk2 t) t 2 true 0 + 0 + 0 + term (Wk2 t) t 2 true 3)
  have hc := cert_e1_k2_m09 t ht
  rw [link_e1_k2_m09 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m10 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k2_m10_den t ≠ 0) :
    base t 2 true - (0 + term (Wk2 t) t 2 true 1 + 0 + term (Wk2 t) t 2 true 3) = uni CertR10.e1_k2_m10_num t / uni CertR10.e1_k2_m10_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK21 t false true false true CertR10.e1_k2_m10_num CertR10.e1_k2_m10_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k2_m10 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k2_m10_num t ∧ 0 < uni CertR10.e1_k2_m10_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k2_m10_early t ht h3
  · exact CertR10.e1_k2_m10_ray t h3

theorem pos_e1_k2_m10 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wk2 t) t 2 true false true false true := by
  show 0 < base t 2 true - (0 + term (Wk2 t) t 2 true 1 + 0 + term (Wk2 t) t 2 true 3)
  have hc := cert_e1_k2_m10 t ht
  rw [link_e1_k2_m10 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m11 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k2_m11_den t ≠ 0) :
    base t 2 true - (term (Wk2 t) t 2 true 0 + term (Wk2 t) t 2 true 1 + 0 + term (Wk2 t) t 2 true 3) = uni CertR10.e1_k2_m11_num t / uni CertR10.e1_k2_m11_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK21 t true true false true CertR10.e1_k2_m11_num CertR10.e1_k2_m11_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k2_m11 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k2_m11_num t ∧ 0 < uni CertR10.e1_k2_m11_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k2_m11_early t ht h3
  · exact CertR10.e1_k2_m11_ray t h3

theorem pos_e1_k2_m11 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wk2 t) t 2 true true true false true := by
  show 0 < base t 2 true - (term (Wk2 t) t 2 true 0 + term (Wk2 t) t 2 true 1 + 0 + term (Wk2 t) t 2 true 3)
  have hc := cert_e1_k2_m11 t ht
  rw [link_e1_k2_m11 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m12 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k2_m12_den t ≠ 0) :
    base t 2 true - (0 + 0 + term (Wk2 t) t 2 true 2 + term (Wk2 t) t 2 true 3) = uni CertR10.e1_k2_m12_num t / uni CertR10.e1_k2_m12_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK21 t false false true true CertR10.e1_k2_m12_num CertR10.e1_k2_m12_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k2_m12 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k2_m12_num t ∧ 0 < uni CertR10.e1_k2_m12_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k2_m12_early t ht h3
  · exact CertR10.e1_k2_m12_ray t h3

theorem pos_e1_k2_m12 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wk2 t) t 2 true false false true true := by
  show 0 < base t 2 true - (0 + 0 + term (Wk2 t) t 2 true 2 + term (Wk2 t) t 2 true 3)
  have hc := cert_e1_k2_m12 t ht
  rw [link_e1_k2_m12 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m13 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k2_m13_den t ≠ 0) :
    base t 2 true - (term (Wk2 t) t 2 true 0 + 0 + term (Wk2 t) t 2 true 2 + term (Wk2 t) t 2 true 3) = uni CertR10.e1_k2_m13_num t / uni CertR10.e1_k2_m13_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK21 t true false true true CertR10.e1_k2_m13_num CertR10.e1_k2_m13_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k2_m13 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k2_m13_num t ∧ 0 < uni CertR10.e1_k2_m13_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k2_m13_early t ht h3
  · exact CertR10.e1_k2_m13_ray t h3

theorem pos_e1_k2_m13 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wk2 t) t 2 true true false true true := by
  show 0 < base t 2 true - (term (Wk2 t) t 2 true 0 + 0 + term (Wk2 t) t 2 true 2 + term (Wk2 t) t 2 true 3)
  have hc := cert_e1_k2_m13 t ht
  rw [link_e1_k2_m13 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m14 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k2_m14_den t ≠ 0) :
    base t 2 true - (0 + term (Wk2 t) t 2 true 1 + term (Wk2 t) t 2 true 2 + term (Wk2 t) t 2 true 3) = uni CertR10.e1_k2_m14_num t / uni CertR10.e1_k2_m14_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK21 t false true true true CertR10.e1_k2_m14_num CertR10.e1_k2_m14_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k2_m14 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k2_m14_num t ∧ 0 < uni CertR10.e1_k2_m14_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k2_m14_early t ht h3
  · exact CertR10.e1_k2_m14_ray t h3

theorem pos_e1_k2_m14 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wk2 t) t 2 true false true true true := by
  show 0 < base t 2 true - (0 + term (Wk2 t) t 2 true 1 + term (Wk2 t) t 2 true 2 + term (Wk2 t) t 2 true 3)
  have hc := cert_e1_k2_m14 t ht
  rw [link_e1_k2_m14 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem link_e1_k2_m15 (t : ℚ) (ht : 0 ≤ t) 
    (hden : uni CertR10.e1_k2_m15_den t ≠ 0) :
    base t 2 true - (term (Wk2 t) t 2 true 0 + term (Wk2 t) t 2 true 1 + term (Wk2 t) t 2 true 2 + term (Wk2 t) t 2 true 3) = uni CertR10.e1_k2_m15_num t / uni CertR10.e1_k2_m15_den t := by
  have hD := (D3_pos t ht).ne'
  have hN := (Ntot_pos t ht).ne'
  have ha1 : aa t 2 true - 1 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have ha2 : aa t 2 true - 2 ≠ 0 := by simp only [aa]; exact ne_of_gt (by linarith)
  have hb1 : bb t 2 true - 1 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  have hb2 : bb t 2 true - 2 ≠ 0 := by simp only [bb]; exact ne_of_gt (by linarith)
  exact linkK21 t true true true true CertR10.e1_k2_m15_num CertR10.e1_k2_m15_den hN hD ha1 ha2 hb1 hb2 hden
    (by decide +kernel)

theorem cert_e1_k2_m15 (t : ℚ) (ht : 0 ≤ t) : 0 < uni CertR10.e1_k2_m15_num t ∧ 0 < uni CertR10.e1_k2_m15_den t := by
  rcases le_total t 3 with h3 | h3
  · exact CertR10.e1_k2_m15_early t ht h3
  · exact CertR10.e1_k2_m15_ray t h3

theorem pos_e1_k2_m15 (t : ℚ) (ht : 0 ≤ t) : 0 < exprB (Wk2 t) t 2 true true true true true := by
  show 0 < base t 2 true - (term (Wk2 t) t 2 true 0 + term (Wk2 t) t 2 true 1 + term (Wk2 t) t 2 true 2 + term (Wk2 t) t 2 true 3)
  have hc := cert_e1_k2_m15 t ht
  rw [link_e1_k2_m15 t ht hc.2.ne']
  exact div_pos hc.1 hc.2

theorem cert_pos_e1_k2 (t : ℚ) (ht : 0 ≤ t)  (b₀ b₁ b₂ b₃ : Bool) :
    0 < exprB (Wk2 t) t 2 true b₀ b₁ b₂ b₃ := by
  match b₀, b₁, b₂, b₃ with
  | false, false, false, false => exact pos_e1_k2_m00 t ht
  | true, false, false, false => exact pos_e1_k2_m01 t ht
  | false, true, false, false => exact pos_e1_k2_m02 t ht
  | true, true, false, false => exact pos_e1_k2_m03 t ht
  | false, false, true, false => exact pos_e1_k2_m04 t ht
  | true, false, true, false => exact pos_e1_k2_m05 t ht
  | false, true, true, false => exact pos_e1_k2_m06 t ht
  | true, true, true, false => exact pos_e1_k2_m07 t ht
  | false, false, false, true => exact pos_e1_k2_m08 t ht
  | true, false, false, true => exact pos_e1_k2_m09 t ht
  | false, true, false, true => exact pos_e1_k2_m10 t ht
  | true, true, false, true => exact pos_e1_k2_m11 t ht
  | false, false, true, true => exact pos_e1_k2_m12 t ht
  | true, false, true, true => exact pos_e1_k2_m13 t ht
  | false, true, true, true => exact pos_e1_k2_m14 t ht
  | true, true, true, true => exact pos_e1_k2_m15 t ht

end Tuza32.Margin.C10

end
