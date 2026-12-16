module

public import EK.Basic
public import EMC.SwapAvg

@[expose] public section


/-! The nonuniform square (8). The two multipliers are independent.
Use ζ = 1 for the original square or 3/5 for the strengthened square,
and β = 1 for the large ranks or k/(k+1) for the finite adjustment. -/

open Finset EMC
noncomputable section
namespace EK.Square

structure Params where
  M : ℝ
  B : ℝ
  J : ℝ
  l : ℝ
  τ : ℝ
  W : ℝ
  C : ℝ
  d : ℝ
  γ : ℝ
  ζ : ℝ
  β : ℝ

namespace Params
variable (p : Params)

def Q := -2*p.M / (1+p.M^2)
def σ := (1-p.M^2) / (1+p.M^2)
def D := p.J^2/(2*p.B)-p.d
def R := (1-p.Q)*(p.l+2*p.B*p.τ) + p.σ*p.J
def H := (p.C-(1-p.Q)*(p.W-p.B*p.τ^2)-p.Q*p.D)/p.σ
def P (L : ℝ) := p.B*L^2+p.l*L+p.W
def P' (L : ℝ) := p.J*L+p.H
def A₂ := p.ζ*(1-p.Q)*p.B
def A₁ := p.β*p.R-2*p.τ*p.A₂
def A₀ := p.A₂*p.τ^2
def correction (L : ℝ) := p.A₀+p.A₁*L+p.A₂*L^2

structure Valid : Prop where
  hσ : p.σ ≠ 0
  hB : 0 < p.B
  hγ : 0 ≤ p.γ
  hR : 0 ≤ p.R
  hζ : 0 ≤ p.ζ

lemma circle : p.Q^2+p.σ^2=1 := by
  have h : 0 < 1 + p.M^2 := by positivity
  unfold Q σ
  field_simp
  ring

lemma Q_le : p.Q ≤ 1 := by nlinarith [p.circle, sq_nonneg p.σ]

lemma A₂_nonneg (h : p.Valid) : 0 ≤ p.A₂ :=
  mul_nonneg (mul_nonneg h.hζ (sub_nonneg.mpr p.Q_le)) h.hB.le

lemma correction_eq (L : ℝ) :
    p.correction L = p.β*p.R*L+p.ζ*(1-p.Q)*p.B*(L-p.τ)^2 := by
  unfold correction A₀ A₁ A₂
  ring

/-- The constant T correction has already cancelled the corresponding
part of -2 C Y₀. The remaining term involves only GU and the linear test. -/
def raw (G U T L : ℝ) :=
    (U+p.P L)^2 + G*(p.D^2+(p.P' L)^2-2*p.D*p.P L)
    - 2*p.C*(G*U) - 2*p.R*((G*U+p.γ*p.β*T)*L) + 2*p.γ*(T*p.correction L)

lemma identity (hs : p.σ ≠ 0) (G U T L : ℝ) :
    p.raw G U T L =
    (1-G)*(U+p.P L)^2 + G*((p.P L-p.D+p.Q*U)^2+(p.P' L-p.σ*U)^2) +
    2*(1-p.Q)*p.B*(G*U+p.ζ*p.γ*T)*(L-p.τ)^2 := by
  have shift : p.σ*p.H = p.C-(1-p.Q)*(p.W-p.B*p.τ^2)-p.Q*p.D :=
    mul_div_cancel₀ _ hs
  have he : (1-p.Q)*(p.P L-p.B*(L-p.τ)^2)+p.Q*p.D+p.σ*p.P' L = p.C+p.R*L := by
    rw [P,P',R,mul_add p.σ,shift]
    ring
  rw [raw, correction_eq]
  linear_combination 2*G*U*he - G*U^2*p.circle

lemma nonneg (h : p.Valid) {G U T : ℝ} (hG : 0 ≤ G ∧ G ≤ 1)
    (hY : 0 ≤ G*U+p.ζ*p.γ*T) (L : ℝ) : 0 ≤ p.raw G U T L := by
  rw [p.identity h.hσ]
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hG.2) (sq_nonneg _))
    (mul_nonneg hG.1 (add_nonneg (sq_nonneg _) (sq_nonneg _))))
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr p.Q_le)) h.hB.le) hY) (sq_nonneg _))

/-- Linear form in the moments, before applying the spectral inequalities. -/
def terms (U₂ U G L L₂ L₃ L₄ UL GL₁ GU YL Z E : ℝ) :=
  U₂ + 2*p.W*U + p.W^2 + (p.D^2+p.H^2-2*p.D*p.W)*G
    + (-2*p.C)*GU + (-2*p.R)*YL + 2*p.W*p.l*L + (p.l^2+2*p.B*p.W)*L₂
    + 2*p.l*UL + (2*p.J*p.H-2*p.D*p.l)*GL₁
    + 2*p.B*Z + 2*p.B*p.l*L₃ + p.B^2*L₄ + 2*p.γ*E

lemma expand (h : p.Valid) (G U T L : ℝ) :
    p.terms (U^2) U G L (L^2) (L^3) (L^4) (U*L) (G*L) (G*U)
      ((G*U+p.γ*p.β*T)*L) ((U+p.d*G)*L^2) (T*p.correction L) = p.raw G U T L := by
  have hj : p.J^2 = 2*p.B*(p.D+p.d) := by
    rw [D, sub_add_cancel, mul_div_cancel₀ _ (mul_pos (by norm_num) h.hB).ne']
  unfold terms raw P P'
  linear_combination -G*L^2*hj

variable {α : Type*} {S : Finset α} {G U T L : α → ℝ}

lemma expectation (h : p.Valid) (hs : S.Nonempty)
    (hg : ∀ x ∈ S, 0 ≤ G x ∧ G x ≤ 1)
    (hy : ∀ x ∈ S, 0 ≤ G x*U x+p.ζ*p.γ*T x) (L : α → ℝ) :
    0 ≤ p.terms (avg S fun x => U x^2) (avg S U) (avg S G) (avg S L)
      (avg S fun x => L x^2) (avg S fun x => L x^3) (avg S fun x => L x^4)
      (avg S fun x => U x*L x) (avg S fun x => G x*L x) (avg S fun x => G x*U x)
      (avg S fun x => (G x*U x+p.γ*p.β*T x)*L x)
      (avg S fun x => (U x+p.d*G x)*L x^2) (avg S fun x => T x*p.correction (L x)) := by
  have hh : 0 ≤ avg S (fun x => p.terms (U x^2) (U x) (G x) (L x)
      (L x^2) (L x^3) (L x^4) (U x*L x) (G x*L x) (G x*U x)
      ((G x*U x+p.γ*p.β*T x)*L x) ((U x+p.d*G x)*L x^2) (T x*p.correction (L x))) := by
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro x hx
    rw [p.expand h]
    exact p.nonneg h (hg x hx) (hy x hx) _
  simpa only [terms, avg_add, avg_mul_left, avg_const hs] using hh

def bound (B₂ c₀ a m w L₃ L₄ E : ℝ) :=
    B₂+2*p.W*c₀+p.W^2+a*(p.D^2+p.H^2-2*p.D*p.W)-2*p.C*m
    +(p.l^2+2*(1-p.D)*p.l+2*p.J*p.H-2*p.R*p.d+2*p.B*(c₀+p.d*a+p.W))*w
    +2*p.B*(1+p.d+p.l)*L₃+p.B^2*L₄+2*p.γ*E

/-- Common inequality used by both numerical certificates. -/
theorem test (h : p.Valid) (hs : S.Nonempty)
    (hg : ∀ x ∈ S, 0 ≤ G x ∧ G x ≤ 1)
    (hy : ∀ x ∈ S, 0 ≤ G x*U x+p.ζ*p.γ*T x)
    {B₂ c₀ a m w L₃ L₄ E : ℝ}
    (hu₂ : avg S (fun x => U x^2) ≤ B₂)
    (hu : avg S U = c₀) (ha : avg S G = a) (hm : avg S (fun x => G x*U x) = m)
    (hl : avg S L = 0) (hl₂ : avg S (fun x => L x^2) = w)
    (hl₃ : avg S (fun x => L x^3) = L₃) (hl₄ : avg S (fun x => L x^4) = L₄)
    (hul : avg S (fun x => U x*L x) = w) (hgl : avg S (fun x => G x*L x) = w)
    (hlin : p.d*w ≤ avg S (fun x => (G x*U x+p.γ*p.β*T x)*L x))
    (hz : avg S (fun x => (U x+p.d*G x)*L x^2) = (c₀+p.d*a)*w+(1+p.d)*L₃)
    (he : avg S (fun x => T x*p.correction (L x)) ≤ E) :
    0 ≤ p.bound B₂ c₀ a m w L₃ L₄ E := by
  have hn := p.expectation h hs hg hy L
  rw [hu, ha, hm, hl, hl₂, hl₃, hl₄, hul, hgl, hz] at hn
  unfold bound
  unfold terms at hn
  have hr := h.hR
  have hγ := h.hγ
  linear_combination hn + hu₂ + 2*p.R*hlin + 2*p.γ*he

end Params
end EK.Square
