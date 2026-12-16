module

public import EK.LocalSpecFailure
public import EK.Trans

@[expose] public section


open Finset EMC EMC.Cert
noncomputable section
namespace EK.LocalSpec

def p (k : ℝ) := (1-p₁ k)/3
def N (k : ℝ) := 3*k+1
def top (k : ℝ) := p₁ k + D k
def low (k : ℝ) := ((1-1/(N k-1))*(C k-ρ k)/gap k+(1-2*p₁ k)/(N k-1))*
  b k*p₁ k/(1-b k)/p k
def ceilingD (k : ℝ) := max ((low k+1/N k)/(1-1/N k)) (top k/(1-p₁ k))
def ceilingU (k : ℝ) := ((N k-2)*ωmax k+top k*(1-top k))/(N k*p k)

variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ} {G : Finset α → ℝ}

theorem p_eq {x : ℝ} (hx : 0 < x) : kap (3*x+1) x = p x := by
  unfold kap p p₁
  rw [add_sub_cancel_right]
  field_simp

theorem p_bounds {x : ℝ} (hx : 0 < x) :
    0 < p₁ x ∧ p₁ x < 1/3 ∧ 2/9 < p x ∧ 0 < p x := by
  have hr : p₁ x < 1/3 := by unfold p₁; field_simp; linarith
  exact ⟨by unfold p₁; positivity,hr,by unfold p; linarith,by unfold p; linarith⟩

private theorem pos_bound {r n P B x m q R u : ℝ}
    (hn : 2 < n) (hp : 0 < P) (hr : 0 < r) (hr' : r < 1/3)
    (hb : 0 < B) (hb' : B < 1) (hR : 0 < R)
    (he : n*(r*(1-r)) = P*(n-1))
    (hx : 0 < x) (hδ : x < B*(x+r-r*(n/(n-1)*u)))
    (hq : q ≤ x*R) (hm : m = (x+r)*(1-(x+r))-q)
    (hS : n*P*u*(1-u) ≤ (n-1)*q + m) :
    u ≤ ((1-1/(n-1))*R+(1-2*r)/(n-1))*B*r/(1-B)/P + 1/n := by
  have hn' : 0 < n-1 := by linarith
  have hn₀ : 0 < n := by linarith
  have hp' : 0 < 1-B := by linarith
  have hx' : (1-B)*(n-1)*x < B*r*(n-1-n*u) := by
    field_simp at hδ
    linarith
  have hu : 0 < n-1-n*u := pos_of_mul_pos_right
    (lt_trans (by positivity) hx') (by positivity)
  have h₀ : P*(n-1-n*u)*(u-1/n) ≤ ((n-2)*R+(1-2*r))*x := by
    have hid : P*(n-1-n*u)*(u-1/n) = n*P*u*(1-u)-r*(1-r) := by
      field_simp
      linarith only [he]
    rw [hid]
    linarith only [hS,hm,sq_nonneg x,mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ n-2)]
  have h₁ := (mul_le_mul_of_nonneg_left h₀ (show 0 ≤ (1-B)*(n-1) by positivity))
  have h₂ := mul_le_mul_of_nonneg_left hx'.le
    (show 0 ≤ (n-2)*R+(1-2*r) by
      exact add_nonneg (mul_nonneg (by linarith) hR.le) (by linarith))
  rw [← sub_le_iff_le_add]
  have hh : P*(u-1/n)*((1-B)*(n-1)) ≤ ((n-2)*R+(1-2*r))*B*r := by
    apply le_of_mul_le_mul_left _ hu
    linarith only [h₁,h₂]
  field_simp
  field_simp at hh
  linarith only [hh]

theorem quad_bound (hk : 3 ≤ k) (h : Failure k G) :
    ω k G ≤ (z k G - p₁ k)*((C k-ρ k)/gap k) := by
  obtain ⟨hr,_,_,hg,_⟩ := rho_bounds hk
  rw [← mul_div_assoc]
  refine h.quadratic.le.trans (div_le_div_of_nonneg_right ?_ hg.le)
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (by linarith) h.pos.le)) h.pos.le

theorem coarse (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1)
    (hg : ∀ X ∈ layer k univ, G X = 0 ∨ G X = 1) (h : Failure k G)
    (hb : b k < 1) (hd : ceilingD k < 2/3) (i : α) : |coeff k G i| < 2/3 := by
  have hx : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨hr,hr',_,hp⟩ := p_bounds hx
  obtain ⟨_,hc,hc',hg₀,_⟩ := rho_bounds hk
  have hN : 2 < N k := by unfold N; have hh : (3:ℝ) ≤ k := (by exact_mod_cast hk); linarith
  have hn₀ : 0 < N k := by linarith
  have hn' : 0 < N k - 1 := by linarith
  have hratio : 1 ≤ N k / (N k-1) := (one_le_div hn').mpr (by linarith)
  obtain ⟨hi,ho⟩ := Trans.sections hk hn G i
  have hS := Trans.coefficient hk hn hg i
  dsimp only at hS
  rw [p_eq hx] at hS
  have e : N k-1 = 3*(k:ℝ) := by unfold N; ring
  obtain ⟨hpos,hneg⟩ := max_lt_iff.mp hd
  rcases le_total 0 (coeff k G i) with hc₀|hc₀
  · rw [abs_of_nonneg hc₀] at hS ⊢
    have hb₀ : 0 < b k := by unfold b; exact one_div_pos.mpr (mul_pos (by positivity) (by linarith))
    have hz : z k G - p₁ k < b k * (z k G-p₁ k+p₁ k-p₁ k*(N k/(N k-1)*coeff k G i)) := by
      rw [sub_add_cancel,e]
      simpa only [ho,p₁,N] using h.off i
    have he : N k*(p₁ k*(1-p₁ k)) = p k*(N k-1) := by
      unfold p p₁ N
      field_simp
      ring
    have h₁ := pos_bound hN hp hr hr' hb₀ hb (div_pos (sub_pos.mpr hc) hg₀)
      he h.pos hz (quad_bound hk h) (m:=w k G) (by
        rw [sub_add_cancel]; linarith only [variance hk hn hg]) (by rw [e]; exact hS)
    have h₂ : 0 < 1-1/N k := sub_pos.mpr ((div_lt_one hn₀).mpr (by linarith))
    rw [div_lt_iff₀ h₂] at hpos
    unfold low at hpos
    rw [mul_div_assoc _ (C k-ρ k)] at hpos
    exact h₁.trans_lt (hpos.trans_le (by linarith [one_div_pos.mpr hn₀]))
  rw [abs_of_nonpos hc₀]
  have hi' : 0 ≤ avg (layer (k-1) (univ \ {i})) (fun A => G (insert i A)) := by
    unfold avg
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro A ha
    obtain ⟨ha',ha''⟩ := mem_powersetCard.mp ha
    have hnA : i ∉ A := fun h => (mem_sdiff.mp (ha' h)).2 (mem_singleton_self _)
    rcases hg (insert i A) (mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_insert_of_notMem hnA,ha'']; omega⟩) with h|h <;> simp [h]
  rw [hi] at hi'
  refine lt_of_le_of_lt ?_ hneg
  rw [le_div_iff₀ (by linarith : 0 < 1-p₁ k)]
  have h₃ := mul_le_mul_of_nonpos_right hratio hc₀
  rw [e,one_mul] at h₃
  change 0 ≤ z k G + (1-p₁ k)*(N k/(3*k)*coeff k G i) at hi'
  unfold top
  linarith only [hi',h.small,mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ 1-p₁ k)]

theorem sum_sq (hn : Fintype.card α = 3*k+1) (hk : 3 ≤ k) :
    w k G = p k * ∑ i, coeff k G i ^ 2 := by
  unfold w
  rw [hn]
  push_cast
  rw [p_eq (by exact_mod_cast (show 0 < k by omega))]

theorem S_rewrite (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1)
    (hg : ∀ X ∈ layer k univ, G X = 0 ∨ G X = 1) (i : α) :
    N k * p k * (|coeff k G i| * (1-|coeff k G i|)) ≤
      (N k - 2)*ω k G + z k G*(1-z k G) := by
  have hs := Trans.coefficient hk hn hg i
  dsimp only at hs
  rw [p_eq (by exact_mod_cast (show 0 < k by omega))] at hs
  unfold N
  linarith only [hs,variance hk hn hg]

theorem fine (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1)
    (hg : ∀ X ∈ layer k univ, G X = 0 ∨ G X = 1) (h : Failure k G)
    (hb : b k < 1) (hd : ceilingD k < 2/3)
    (hc : ∀ i, |coeff k G i| * (1-|coeff k G i|) < 2/9)
    (i : α) : |coeff k G i| < 1/3 := by
  by_contra! hx
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx)
    (sub_nonneg.mpr (coarse hk hn hg h hb hd i).le),hc i]

end EK.LocalSpec
