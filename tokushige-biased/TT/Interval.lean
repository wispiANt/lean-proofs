module

public import TT.Roots

@[expose] public section

/-! A single closed interval rules out a normalized triple. -/
namespace TT.Cells
noncomputable section
open Finset

def cost (N k : ℕ) : ℝ := ∑ j ∈ range k,
  (N.choose j : ℝ)*((1-lo)^j * hi^(N-j))*((k-j:ℕ):ℝ)

def Side (N d e : ℕ) (v s l h r : ℝ) : Prop :=
  (N < 9 ∧ s*(hi+N*(1-lo)) ≤ 1-hi) ∨
  (0 < v ∧ 0 < l ∧ h^e*r^d ≤ v^e*l^d)

def Cell (N d e : ℕ) (L H : ℝ) : Prop :=
  ∃ (k : ℕ) (s t u c f g l r i j m n : ℝ),
    Point d s c l r ∧ Point d t f i j ∧ Point d u g m n ∧
    0 < N ∧ 0 < L ∧ 0 ≤ r ∧ 1 < c+f+g ∧
    0 ≤ (k:ℝ)-N*s ∧ cost N k ≤ (k-N*s)*lo^3*L^e ∧
    Side N d e ((3-H)/2) t i H r ∧ Side N d e (3-2*H) u m H r

structure Entry (N d e : ℕ) (D x X a : ℝ) : Prop where
  pos : 0 < x
  xpos : 0 < X
  power : X^d = x^e
  an : 0 ≤ a
  aq : a < Q
  floorBound : N < 9 → Q ≤ a*(P+N*Q)
  short : ∀ k : ℕ, (k-N*a)*P^3*x^e ≤ cost N k
  gap : D ≤ X*R d a

variable {N d e : ℕ} {D x X a y Y b z Z w s c l r L H v : ℝ}

theorem A_anti (ha : a ≤ s) (hs : s < Q) : A d s ≤ A d a :=
  Real.rpow_le_rpow (div_nonneg (sub_nonneg.mpr (hs.trans Q_lt_one).le) P_pos.le)
    (div_le_div_of_nonneg_right (sub_le_sub_left ha _) P_pos.le) (by positivity)

theorem charge (hd : 0 < d) (h : Entry N d e D x X a) (p : Point d s c l r)
    (hs : s ≤ a ∨ D ≤ X*l) : c*D ≤ X*(A d a-1) := by
  rcases le_total s a with ha|ha
  · have t := p.transfer hd ha h.aq.le
    calc
      _ ≤ c*(X*R d a) := mul_le_mul_of_nonneg_left h.gap p.c0
      _ = X*(c*R d a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left t h.xpos.le
  rcases hs with hs|hs
  · exact (mul_le_mul_of_nonneg_left h.gap p.c0).trans (by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (p.transfer hd hs h.aq.le) h.xpos.le)
  have hR := p.lower
  have hA : A d s ≤ A d a := A_anti ha p.lt
  calc
    _ ≤ c*(X*l) := mul_le_mul_of_nonneg_left hs p.c0
    _ = X*(c*l) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hR p.c0).trans
      ((p.transfer hd le_rfl p.lt.le).trans (sub_le_sub hA le_rfl))) h.xpos.le

theorem side (hd : 0 < d) (hD : 0 < D) (h : Entry N d e D y Y b)
    (hv : v ≤ y) (hs : Side N d e v s l H r)
    (hu : D^d ≤ H^e*r^d) : s ≤ b ∨ D ≤ Y*l := by
  rcases hs with ⟨hN,hp⟩|⟨hv',hl,hp⟩
  · left
    have hq : Q ≤ 1-lo := sub_le_sub_left bracket.1 _
    have hq' : 1-hi ≤ Q := sub_le_sub_left bracket.2 _
    have hb : b*(hi+N*(1-lo)) ≥ Q := (h.floorBound hN).trans
      (mul_le_mul_of_nonneg_left (add_le_add bracket.2 (mul_le_mul_of_nonneg_left hq
        (Nat.cast_nonneg _))) h.an)
    exact le_of_mul_le_mul_right ((hp.trans hq').trans hb)
      (by
        have : 0 < 1-lo := by unfold lo; norm_num
        have : 0 < hi := by unfold hi; positivity
        positivity)
  right
  by_contra! he
  have hy := h.xpos
  have hf := pow_lt_pow_left₀ he (by positivity) hd.ne'
  rw [mul_pow,h.power] at hf
  exact hf.not_ge ((hu.trans hp).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hv'.le hv e) (pow_nonneg hl.le _)))

theorem exclude (hd : 0 < d) (hD : 0 < D) (cell : Cell N d e L H)
    (hx : Entry N d e D x X a) (hy : Entry N d e D y Y b) (hz : Entry N d e D z Z w)
    (hL : L ≤ x) (hH : x ≤ H) (hxy : y ≤ x) (hyz : z ≤ y) (ht : x+y+z = 3) :
    D < X*(A d a-1)+Y*(A d b-1)+Z*(A d w-1) := by
  obtain ⟨k,s,t,u,c,f,g,l,r,i,j,m,n,p,q,o,hN,hLp,hr,hc,hk,hw,hs,hu⟩ := cell
  have hsa : s ≤ a := by
    have hlo : 0 ≤ lo := by unfold lo; positivity
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo bracket.1 3) hk
    have h1 := mul_le_mul hp (pow_le_pow_left₀ hLp.le hL e) (pow_nonneg hLp.le _)
      (mul_nonneg hk (pow_nonneg P_pos.le _))
    have h2 := le_of_mul_le_mul_right (((hx.short k).trans hw).trans h1) (pow_pos hx.pos e)
    have h3 := le_of_mul_le_mul_right h2 (pow_pos P_pos 3)
    exact le_of_mul_le_mul_left (by linarith : (N:ℝ)*s ≤ N*a) (by positivity)
  have ht' : T d s ≤ T d a := Real.rpow_le_rpow (div_nonneg p.nonneg Q_pos.le)
    (div_le_div_of_nonneg_right hsa Q_pos.le) (by positivity)
  have hb := hx.gap.trans (mul_le_mul_of_nonneg_left
    ((sub_le_sub (A_anti hsa hx.aq) ht').trans p.upper) hx.xpos.le)
  have hh := pow_le_pow_left₀ hD.le hb d
  rw [mul_pow,hx.power] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.pos.le hH e)
    (pow_nonneg hr d))
  have h1 := charge hd hx p (.inl hsa)
  have h2 := charge hd hy q (side hd hD hy (by linarith) hs hh')
  have h3 := charge hd hz o (side hd hD hz (by linarith) hu hh')
  linarith only [h1,h2,h3,mul_lt_mul_of_pos_right hc hD]
end
end TT.Cells
