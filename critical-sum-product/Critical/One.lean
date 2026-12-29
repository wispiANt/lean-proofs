module
public import Critical.Width
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany Real
namespace Critical
variable {r : ℕ} {p : Fin r → ℝ}
namespace One

theorem union_cost (hp : Parameters p) (S : Finset (Fin r)) (k : ℕ) :
    1 - k*(∑ i ∈ S, (1-p i)) ≤ (∏ i ∈ S, p i)^k := by
  let b := ∏ i ∈ S, p i
  have l : 0 ≤ b := prod_nonneg fun i _ => (hp.valid i).1.le
  have h : b ≤ 1 := prod_le_one₀ (fun i _ => (hp.valid i).1.le) (fun i _ => (hp.valid i).2.le)
  have u := prod_lower hp S
  change 1 - _ ≤ b at u
  change _ ≤ b^k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right ih l,u,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
        (sum_nonneg (s := S) fun i _ => (hp.omit i).1.le)) (sub_nonneg.mpr h)]

theorem construct (hp : Parameters p) (hr : 3 ≤ r) : Improves p := by
  by_contra h
  obtain ⟨high,a,g⟩ := reduce hp hr h
  obtain ⟨b,e,f⟩ := extra_bound hp hr high g
  let w := 8*(1/4-G p)
  have l : 0 < w := by unfold w; linarith [(two_small hp hr).1]
  have u : w < 1/8 := by unfold w; linarith
  obtain ⟨k,hk,z,v⟩ := width (hp.valid a).1 (by linarith) l u
  obtain ⟨D,d,y⟩ := half_down (hp.omit a) g.le k
  apply h
  refine ⟨k,a,b,D,hk,e,d,paired_cross e d,?_⟩
  rw [paired_value e]
  let x := μ (1-p a) D
  let m := (∏ i ∈ rest a b, p i)^k
  have ml : 0 ≤ m := pow_nonneg (prod_nonneg fun i _ => (hp.valid i).1.le) _
  have mu : m ≤ 1 := pow_le_one₀ (prod_nonneg fun i _ => (hp.valid i).1.le)
    (prod_le_one₀ (fun i _ => (hp.valid i).1.le) (fun i _ => (hp.valid i).2.le))
  have a1 : G p < x*(1-x)*m := by
    have cost : 1-m ≤ 3/8*w := by
      have c := union_cost hp (rest a b) k
      change _ ≤ m at c
      change _ ≤ p a*w^2 at f
      linarith only [c,mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℝ) k),
        mul_le_mul_of_nonneg_right v.le l.le]
    have y' : |x-1/2|^2 ≤ ((1-p a)^k/2)^2 := pow_le_pow_left₀ (abs_nonneg _) y _
    rw [sq_abs] at y'
    have b1 : 1/4-w/36 ≤ x*(1-x) := by linarith only [y',z]
    linarith only [cost,mul_le_mul_of_nonneg_right b1 ml,mul_le_mul_of_nonneg_left mu l.le,
      l,show w = 8*(1/4-G p) from rfl]
  exact a1.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (decreasing_mass (hp.omit a) (hp.valid b) (pair hp e) d) 1)
    (mass_mem (hp.omit a) D).1) ml)
end One

theorem one (hp : Parameters p) (hr : 3 ≤ r) :
    G p < M p 1 ∧ One.Improves p ∧
    ∃ T : ℕ, 2 ≤ T ∧ T ≤ r ∧ (∀ t, 1 ≤ t → (M p t = G p ↔ T ≤ t)) := by
  have g := One.construct hp hr
  have z : G p < M p 1 := by
    obtain ⟨k,i,j,D,_,_,_,h,l⟩ := g
    exact l.trans_le ((score_le_Mn hp h).trans (Mn_le_M hp _ _))
  obtain ⟨T,l,u,_,e,_⟩ := threshold hp
  exact ⟨z,g,T,by have := mt (e 1 le_rfl).mpr z.ne'; omega,u,e⟩
end Critical
