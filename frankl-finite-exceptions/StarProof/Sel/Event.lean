module

public import StarProof.Sel.Num
public import StarProof.Low.Rows

@[expose] public section

open Finset
namespace Sel
open StarProofLastStretch
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {z m d : ℕ} {g : ι → Finset ℕ → ℝ}

/-- the numbers of the window: `β = r d / n`, `K = z + 1 = (β - 1) n + t` -/
structure Win (t β ρ r l U : ℝ) (K : ℕ) : Prop where
  ht : 2 ≤ t
  hβ1 : 1 ≤ β
  hρ0 : 0 ≤ ρ
  hρ : ρ * (100 - β) ≤ β
  hρr : ρ * r * (100 - β) ≤ 100 * t * β
  hK : t * β + 200 * t * (β - 1) ≤ K * β
  hU : U ≤ ρ * r
  hl : 194 ≤ l
  hlr : l ≤ r

namespace Win
variable {t β ρ r l U : ℝ} {K : ℕ} (w : Win t β ρ r l U K)
include w

theorem rho_le {b ρ0 : ℝ} (hb : β ≤ b) (hb2 : b ≤ 50) (h : b ≤ ρ0 * (100 - b)) : ρ ≤ ρ0 := by
  by_contra hn; push Not at hn
  have h1 := mul_le_mul_of_nonneg_left (by linarith : 100 - b ≤ 100 - β) w.hρ0
  have h2 := mul_lt_mul_of_pos_right hn (by linarith : 0 < 100 - b)
  linarith [w.hρ]

theorem K_ge {a : ℕ} {b : ℝ} (hb : b ≤ β) (hb1 : 1 ≤ b) (h : (a:ℝ) * b < 402 * b - 400) : a + 1 ≤ K := by
  by_contra hn
  have h1 : (K:ℝ) ≤ a := by exact_mod_cast (by omega : K ≤ a)
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ β)
  have h3 := mul_le_mul_of_nonneg_right w.ht (by linarith [w.hβ1] : 0 ≤ β + 200 * (β - 1))
  have h4 : (a:ℝ) < 402 := by
    by_contra hx; push Not at hx
    have := mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ b); linarith
  have h5 := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 402 - (a:ℝ))
  linarith [w.hK]

/-- `w U ≤ K` follows from a quadratic inequality in `β` -/
theorem wU {v : ℝ} (hv : 0 ≤ v) (hβ : β ≤ 50) (h : 100 * v * β^2 ≤ (201 * β - 200) * (100 - β)) : v * U ≤ K := by
  have h1 := w.hβ1; have ht := w.ht
  have hq : 0 < β * (100 - β) := mul_pos (by linarith) (by linarith)
  refine le_of_mul_le_mul_right ?_ hq
  have a1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w.hU hv) hq.le
  have a2 := mul_le_mul_of_nonneg_left w.hρr (mul_nonneg hv (by linarith : 0 ≤ β))
  have a3 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ t)
  have a4 := mul_le_mul_of_nonneg_right w.hK (by linarith : 0 ≤ 100 - β)
  linarith
end Win

theorem pp_empty (h : S = ∅) : Low.PP S z m (fun _ => d) g = 1 := by
  subst h; unfold Low.PP; rw [toList_empty]; rfl

/-- one row of the table and its event bound -/
theorem event {t β ρ r l U : ℝ} (w : Win t β ρ r l U (z+1)) (hβ : β ≤ 1.35) (hβt : t = 2 ∨ β ≤ 1.3)
    (adm : Low.Adm S z m (fun _ => d) g) (hm : 0 < m) (hU0 : 0 ≤ U) (hS : S = ∅ ∨ 0.51 ≤ U)
    (hZ : Real.exp (-U) ≤ Low.ZZ S z m (fun _ => d) g)
    (hp : ∀ ρ0 : ℝ, ρ ≤ ρ0 → ((∑ _i ∈ S, d : ℕ):ℝ) ≤ ρ0/0.51 * (400/399) * ((z+m:ℕ):ℝ)) :
    ∃ lam θ : ℝ, Row ρ l lam θ ∧ Real.exp (-(lam*U)) ≤ Low.PP S z m (fun _ => d) g := by
  have h1 := w.hβ1
  have hM : (0:ℝ) ≤ ((z+m:ℕ):ℝ) := Nat.cast_nonneg _
  have triv : ∀ lam : ℝ, 0 ≤ lam → S = ∅ → Real.exp (-(lam*U)) ≤ Low.PP S z m (fun _ => d) g := fun lam h0 e => by
    rw [pp_empty e]; exact Real.exp_le_one_iff.mpr (by have := mul_nonneg h0 hU0; linarith)
  have pb : ∀ ρ0 p : ℝ, ρ ≤ ρ0 → ρ0/0.51 * (400/399) ≤ p → ((∑ _i ∈ S, d : ℕ):ℝ) ≤ p * ((z+m:ℕ):ℝ) := fun ρ0 p a b =>
    (hp ρ0 a).trans (mul_le_mul_of_nonneg_right b hM)
  rcases le_total β 1.02 with c1 | c1
  · have hr := w.rho_le (ρ0 := 0.0103052) c1 (by norm_num) (by norm_num)
    refine ⟨2.25, 1.193, row1 w.hρ0 hr w.hl, ?_⟩
    rcases hS with e | hU
    · exact triv _ (by norm_num) e
    exact Low.event_lower adm hm (p := 0.0203) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (pb _ _ hr (by norm_num)) Low.rho1_pos Low.E1_ok
      (Low.row1 hU (w.K_ge (a := 1) h1 le_rfl (by norm_num)) (w.wU (by norm_num) (by linarith) (by norm_num at *; nlinarith))) hZ
  rcases le_total β 1.05 with c2 | c2
  · have hr := w.rho_le (ρ0 := 0.0106115) c2 (by norm_num) (by norm_num)
    refine ⟨1.5, 0.93, row2 w.hρ0 hr w.hl, ?_⟩
    rcases hS with e | hU
    · exact triv _ (by norm_num) e
    exact Low.event_lower adm hm (p := 0.0209) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (pb _ _ hr (by norm_num)) Low.rho2_pos Low.E2_ok
      (Low.row2 hU (w.K_ge (a := 9) c1 (by norm_num) (by norm_num)) (w.wU (by norm_num) (by linarith) (by norm_num at *; nlinarith))) hZ
  rcases le_total β 1.25 with c3 | c3
  · have hr := w.rho_le (ρ0 := 0.0126583) c3 (by norm_num) (by norm_num)
    refine ⟨1.3, 0.8473, row3 w.hρ0 hr w.hl, ?_⟩
    rcases hS with e | hU
    · exact triv _ (by norm_num) e
    exact Low.event_lower adm hm (p := 0.0249) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (pb _ _ hr (by norm_num)) Low.rho3_pos Low.E3_ok
      (Low.row3 hU (w.K_ge (a := 21) c2 (by norm_num) (by norm_num)) (w.wU (by norm_num) (by linarith) (by norm_num at *; nlinarith))) hZ
  have hr := w.rho_le (ρ0 := 0.0136848) hβ (by norm_num) (by norm_num)
  have ev : Real.exp (-(1.12*U)) ≤ Low.PP S z m (fun _ => d) g := by
    rcases hS with e | hU
    · exact triv _ (by norm_num) e
    exact Low.event_lower adm hm (p := 0.027) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (pb _ _ hr (by norm_num)) Low.rho4_pos Low.E4_ok
      (Low.row4 hU (w.K_ge (a := 81) c3 (by norm_num) (by norm_num)) (w.wU (by norm_num) (by linarith) (by norm_num at *; nlinarith))) hZ
  rcases le_total β 1.3 with c4 | c4
  · exact ⟨1.12, 0.766, row4 w.hρ0 (w.rho_le c4 (by norm_num) (by norm_num)) w.hl, ev⟩
  have ht2 : t = 2 ∨ β = 1.3 := hβt.imp_right fun h => le_antisymm h c4
  rcases ht2 with ht2 | e
  · refine ⟨1.12, 0.766, row5 w.hρ0 hr w.hl ?_, ev⟩
    refine (mul_le_mul_of_nonneg_left w.hlr w.hρ0).trans ?_
    have h2 := w.hρr
    rw [ht2] at h2
    by_contra hn; push Not at hn
    have h3 := mul_lt_mul_of_pos_right hn (by linarith : 0 < 100 - β)
    norm_num at *; linarith
  · exact ⟨1.12, 0.766, row4 w.hρ0 (w.rho_le e.le (by norm_num) (by norm_num)) w.hl, ev⟩

end Sel
