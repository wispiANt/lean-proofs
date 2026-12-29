module

public import Myers.Kernel

@[expose] public section

/-! The binomial estimates. Instead of the argument by limits
we propagate a rational lower bound in the odd case at s = 15, then use
induction in s. -/
namespace Myers.K7

def B (s i : ℕ) : ℚ := R s i

theorem Bpos (s i) : 0 < B s i := by
  rw [B, R, w_choose]
  exact_mod_cast Nat.choose_pos (by omega : s ≤ i+s)

theorem B_symm (s i) : B s i = B i s := by
  simp only [B,R,w_choose]
  rw [add_comm i s, Nat.choose_symm_add]

theorem B_succ_s (s i) :
    B (s+1) i = B s i * ((i:ℚ)+s+1) / (s+1) := by
  rw [eq_div_iff (by positivity)]
  simp only [B,R,w_choose,← add_assoc i]
  have e := Nat.add_one_mul_choose_eq (i+s) s
  rw [mul_comm ((Nat.choose (i+s) s):ℚ)]
  exact_mod_cast e.symm

theorem B_succ (s i) :
    B s (i+1) = B s i * ((i:ℚ)+s+1) / (i+1) := by
  rw [B_symm,B_succ_s,B_symm i,add_comm (s:ℚ)]

def g (s l : ℕ) : ℚ := B (2*s+1) (2*l+1) / (B s l * B (s+1) l)

theorem g_succ_l (s l) :
    g s (l+1) = g s l * ((2*((s:ℚ)+l+1)+1)*(l+1)) / (((s:ℚ)+l+1)*(2*l+3)) := by
  have h1 := Bpos s l
  have h2 := Bpos (s+1) l
  unfold g
  rw [show 2*(l+1)+1=2*l+1+1+1 by omega, B_succ, B_succ _ (2*l+1), B_succ s, B_succ (s+1)]
  push_cast
  field_simp
  ring

theorem g_succ_s (s l) :
    g (s+1) l = g s l * ((2*((s:ℚ)+l+1)+1)*(s+2)) / (((s:ℚ)+l+1)*(2*s+3)) := by
  have h1 := Bpos s l
  have h2 := Bpos (s+1) l
  unfold g
  rw [show 2*(s+1)+1=2*s+1+1+1 by omega, B_succ_s, B_succ_s (2*s+1), B_succ_s (s+1),B_succ_s s]
  push_cast
  field_simp
  ring

def G15 (x : ℚ) := 7 + (53*x+127)/((x+1)*(x+5))

theorem G15_step (x : ℚ) (hx : 1 ≤ x) :
    G15 (x+1) ≤ G15 x * ((2*(15+x+1)+1)*(x+1)) / ((15+x+1)*(2*x+3)) := by
  have hx' : 0 < x := by linarith
  unfold G15
  field_simp
  have hx'' := sub_nonneg.mpr hx
  have q : 0 ≤ (x-1)^3 + 206*((x-1)-347/412)^2 + 93 := by positivity
  have qp : 0 ≤ (x-1)^3 + 206*(x-1)^2 - 347*(x-1) + 240 := by linarith
  have qm := mul_nonneg (show 0 ≤ x+1 by positivity) qp
  linarith

theorem G15_bound (l : ℕ) (hl : 1 ≤ l) : G15 l ≤ g 15 l := by
  induction l, hl using Nat.le_induction with
  | base =>
    have e : Nat.choose (3+31) 31 = 5984 := by
      rw [← Nat.choose_symm_add]
      decide +kernel
    norm_num [G15,g,B,R,w_choose,show Nat.choose 34 31 = 5984 from e]
  | succ l hl ih =>
    rw [g_succ_l]
    push_cast
    exact (G15_step l (by exact_mod_cast hl)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ih (by positivity)) (by positivity))

theorem g_large (s l : ℕ) (hs : 15 ≤ s) (hl : 1 ≤ l) : 7 + 2*(s:ℚ)/(l+1) ≤ g s l := by
  induction s, hs using Nat.le_induction with
  | base =>
    refine le_trans ?_ (G15_bound l hl)
    unfold G15
    push_cast
    field_simp
    have : 1 ≤ (l:ℚ) := by exact_mod_cast hl
    linarith
  | succ s hs ih =>
    rw [g_succ_s]
    push_cast
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ih (by positivity)) (by positivity))
    field_simp
    have : 0 ≤ 12*(s:ℚ)*l + 10*s + 7*l^2 + 22*l + 15 := by positivity
    linarith

theorem g_even (s l : ℕ) (hs : 15 ≤ s) (hl : 1 ≤ l) :
    6 + 2*(s:ℚ)/(l+1) ≤ B (2*s) (2*l+1) / (B s l * B s l) := by
  have he : g s l =
      (B (2*s) (2*l+1) / (B s l * B s l)) * (2*((s:ℚ)+1)) / (2*s+1) := by
    have := Bpos s l
    rw [g,B_succ_s,B_succ_s s]
    push_cast
    field_simp
    ring
  have e := g_large s l hs hl
  rw [he,le_div_iff₀ (by positivity)] at e
  have h1 : 1 ≤ (l:ℚ) := by exact_mod_cast hl
  have h2 : 15 ≤ (s:ℚ) := by exact_mod_cast hs
  have h3 : 2*(s:ℚ)/(l+1) ≤ s := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  apply le_of_mul_le_mul_right _ (show 0 < 2*((s:ℚ)+1) by positivity)
  linarith

theorem fivehalf_ratio (o : Bool) (s l : ℕ) (hs : 15 ≤ s) (hl : 1 ≤ l) :
    ((5 + (if o then 2 else 1 : ℚ)) * B s l + 2*(B s (l+1)-B s l)) *
      B (s+o.toNat) l ≤ B (2*s+o.toNat) (2*l+1) := by
  have e : (5 + (if o then 2 else 1 : ℚ)) + 2*(s:ℚ)/(l+1) ≤
      B (2*s+o.toNat) (2*l+1) / (B s l * B (s+o.toNat) l) := by
    cases o
    · norm_num; exact g_even s l hs hl
    · norm_num; exact g_large s l hs hl
  rw [le_div_iff₀ (mul_pos (Bpos _ _) (Bpos _ _))] at e
  refine le_trans (le_of_eq ?_) e
  rw [B_succ]
  field_simp
  ring

end Myers.K7
