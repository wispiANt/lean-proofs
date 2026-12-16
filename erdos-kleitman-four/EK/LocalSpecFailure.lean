module

public import EK.LocalSpecSpare

@[expose] public section


open Finset EMC EMC.Spec EMC.Cert
noncomputable section
namespace EK.LocalSpec

def C (k : ℝ) := 5 * ρ k / 3
def b (k : ℝ) := 1 / ((3*k+1)*(1-C k))
def D (k : ℝ) := b k / 3
def D₀ (k : ℝ) := min (D k) ((C k-ρ k)/(2*(1+ρ k)))
def ωmax (k : ℝ) := D₀ k * (C k-ρ k-(1+ρ k)*D₀ k)/gap k
def wmin (k : ℝ) := p₁ k * (1-p₁ k) -
  (C k-ρ k-(1-2*p₁ k)*gap k)^2 / (4*gap k*(1+ρ k-gap k))

variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ} {G : Finset α → ℝ}

theorem rho_bounds (hk : 3 ≤ k) :
    0 < ρ k ∧ ρ k < C k ∧ C k < 1 ∧ 0 < gap k ∧ gap k < 1+ρ k := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0:ℝ) < k := by linarith
  have h1 : 0 < (k:ℝ)-1 := by linarith
  have h2 : 0 < (k:ℝ)-2 := by linarith
  have h3 : 0 < 2*(k:ℝ)-1 := by linarith
  have hp : 0 < ρ k := by unfold ρ; positivity
  have hu : ρ k < 1/2 := by unfold ρ; field_simp; linarith
  have ht : 0 < t k := by unfold t d; positivity
  have h4 : 0 < (k:ℝ)*2-1 := by linarith
  have ht' : t k < 1 := by unfold t d; field_simp; nlinarith
  unfold gap C
  refine ⟨hp, by linarith, by linarith, mul_pos hp (by linarith), ?_⟩
  nlinarith

private theorem peak {x y A B : ℝ} (hb : 0 < B) (hx : x ≤ y) :
    x*(A-B*x) ≤ min y (A/(2*B))*(A-B*min y (A/(2*B))) := by
  rcases le_total y (A/(2*B)) with h|h
  · rw [min_eq_left h]
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ A-B*(x+y) by nlinarith)]
  rw [min_eq_right h]
  field_simp
  nlinarith only [sq_nonneg (A-2*B*x)]

private theorem trough {x r A B g : ℝ} (hg : 0 < g) (hb : 0 < B-g) :
    r*(1-r) - (A-(1-2*r)*g)^2/(4*g*(B-g)) ≤
      (r+x)*(1-(r+x)) - x*(A-B*x)/g := by
  field_simp
  nlinarith only [sq_nonneg (A-(1-2*r)*g-2*(B-g)*x)]

/-- Quantitative restrictions forced by a violation of local supersaturation. -/
structure Failure (k : ℕ) (G : Finset α → ℝ) : Prop where
  pos : 0 < z k G - p₁ k
  small : z k G - p₁ k < D k
  off : ∀ i : α, z k G - p₁ k < b k * avg (layer k (univ \ {i})) G
  quadratic : ω k G < (z k G - p₁ k)*(C k-ρ k-(1+ρ k)*(z k G-p₁ k))/gap k
  upper : ω k G < ωmax k
  lower : wmin k < w k G

theorem failure (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1)
    (hg : ∀ X ∈ layer k univ, G X = 0 ∨ G X = 1)
    (hfail : J k G < C k * (z k G - p₁ k)) : Failure k G := by
  obtain ⟨hr,hc,hc',hg₀,hg'⟩ := rho_bounds hk
  have hpos : 0 < z k G - p₁ k :=
    pos_of_mul_pos_right ((pair_nonneg (subset_univ _) hg).trans_lt hfail) (hr.trans hc).le
  have hp : 0 < 1-C k := sub_pos.mpr hc'
  have hm : (1+ρ k)*p₁ k = ρ k := by unfold ρ p₁; field_simp; ring
  have hs : z k G - p₁ k < D k := by
    have h := (disjoint_triple (by rw [card_univ,hn]; omega) hg).trans_lt hfail
    rw [← z] at h
    have hu : 1/3 - p₁ k = 1 / (3*(3*(k:ℝ)+1)) := by unfold p₁; field_simp; ring
    have hh : (z k G - p₁ k)*(1-C k) < 1 / (3*(3*(k:ℝ)+1)) := by linarith
    rw [← lt_div_iff₀ hp] at hh
    unfold D b
    exact hh.trans_eq (by rw [div_div,div_div]; ring)
  have hq : ω k G < (z k G - p₁ k)*(C k-ρ k-(1+ρ k)*(z k G-p₁ k))/gap k := by
    rw [lt_div_iff₀ hg₀]
    linarith only [(spectral hk hn hg).trans_lt hfail,
      congrArg (fun y => y * (z k G - p₁ k)) hm]
  refine ⟨hpos,hs,?_,hq,hq.trans_le (div_le_div_of_nonneg_right
    (peak (by linarith : 0 < 1+ρ k) hs.le) hg₀.le),?_⟩
  · intro i
    have h := (spare hn hg i).trans_lt hfail
    unfold b
    rw [div_mul_eq_mul_div,one_mul,lt_div_iff₀ (by positivity)]
    rw [sub_lt_iff_lt_add', ← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)] at h
    linarith
  · refine (trough (x:=z k G-p₁ k) (r:=p₁ k) (A:=C k-ρ k) hg₀
      (sub_pos.mpr hg')).trans_lt ?_
    rw [add_sub_cancel]
    linarith only [hq,variance hk hn hg]

end EK.LocalSpec
