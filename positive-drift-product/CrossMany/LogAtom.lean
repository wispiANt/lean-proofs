module
public import CrossMany.Common
@[expose] public section
noncomputable section
open Real Finset
namespace CrossMany.Atom
variable {x y v H : ℝ} {m j : ℕ}

theorem log_near (hy : 0 < y) (u : |x-y| ≤ v*y) (v0 : 0 ≤ v) (v1 : v ≤ 1/2) :
    0 < x ∧ |log x-log y| ≤ 2*v := by
  obtain ⟨a,b⟩ := abs_le.mp u
  have xp : 0 < x := by nlinarith
  refine ⟨xp,abs_le.mpr ⟨?_,?_⟩⟩
  · have l := log_le_sub_one_of_pos (div_pos hy xp)
    rw [log_div hy.ne' xp.ne'] at l
    have e : y/x ≤ 1+2*v := by
      rw [div_le_iff₀ xp]
      nlinarith [mul_nonneg v0 (show 0 ≤ 2*x-y by nlinarith)]
    linarith
  have l := log_le_sub_one_of_pos (div_pos xp hy)
  rw [log_div xp.ne' hy.ne'] at l
  have e : x/y ≤ 1+v := (div_le_iff₀ hy).mpr (by linarith)
  linarith

theorem rel_of_log (hx : 0 < x) (hy : 0 < y)
    (u : |log x-log y| ≤ v) (v0 : 0 ≤ v) (v1 : v ≤ 1/2) :
    (1-2*v)*y ≤ x ∧ x ≤ (1+2*v)*y := by
  obtain ⟨a,b⟩ := abs_le.mp u
  have f : 1-v ≤ x/y := by
    have e := add_one_le_exp (log (x/y))
    rw [exp_log (div_pos hx hy),log_div hx.ne' hy.ne'] at e
    linarith
  have g : 1-v ≤ y/x := by
    have e := add_one_le_exp (log (y/x))
    rw [exp_log (div_pos hy hx),log_div hy.ne' hx.ne'] at e
    linarith
  rw [le_div_iff₀ hy] at f
  rw [le_div_iff₀ hx] at g
  constructor
  · nlinarith
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-v)
  nlinarith [mul_nonneg (show 0 ≤ v-2*v^2 by nlinarith) hy.le]

def err (y : ℝ) (m : ℕ) := log (m.factorial:ℝ)-m*log y
theorem err_bound (h : 3200 ≤ H) (l : 100*H^50 ≤ y) (a : |(m:ℝ)-y| ≤ 4*H^18)
    (b : |(j:ℝ)-y| ≤ 4*H^18) :
    |err y m-err y j| ≤ 1/H^12 := by
  have hp : 0 < H := by linarith
  have y0 : 0 < y := by linarith [pow_pos hp 50]
  have h1 : 1 ≤ H := by linarith
  have v1 : 1/H^31 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (by linarith [pow_le_pow_right₀ h1 (by decide : 1 ≤ 31)])
  have step (i : ℕ) (u : |((i+1:ℕ):ℝ)-y| ≤ 4*H^18) :
      |err y (i+1)-err y i| ≤ 2*(1/H^31) := by
    have v : 4*H^18 ≤ 1/H^31*y := by
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
      linarith [pow_le_pow_right₀ h1 (by decide : 49 ≤ 50),pow_pos hp 50]
    have e := (log_near y0 (u.trans v) (by positivity) v1).2
    have f : 0 < (i.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [err,err,Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) f.ne']
    push_cast at *
    convert e using 2
    ring
  suffices ∀ u v : ℕ, u ≤ v → |(u:ℝ)-y| ≤ 4*H^18 → |(v:ℝ)-y| ≤ 4*H^18 →
      |err y v-err y u| ≤ 1/H^12 by
    rcases le_total j m with g|g
    · exact this j m g b a
    rw [abs_sub_comm]; exact this m j g a b
  intro u w le au aw
  have sub (i : ℕ) (ui : u ≤ i) (iw : i ≤ w) : |(i:ℝ)-y| ≤ 4*H^18 := by
    rw [abs_le] at *
    constructor <;> linarith [show (u:ℝ) ≤ i by exact_mod_cast ui,show (i:ℝ) ≤ w by exact_mod_cast iw]
  have g : ∀ i, u ≤ i → i ≤ w →
      |err y i-err y u| ≤ ((i:ℝ)-u)*(2*(1/H^31)) := by
    intro i ui
    induction i,ui using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      intro iw
      apply (abs_sub_le _ (err y i) _).trans
      apply (add_le_add (step i (sub (i+1) (by omega) iw)) (ih (by omega))).trans
      push_cast
      exact le_of_eq (by ring)
  have z : (w:ℝ)-u ≤ 8*H^18 := by linarith [(abs_le.mp aw).2,(abs_le.mp au).1]
  apply (g w le le_rfl).trans
  apply (mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ 2*(1/H^31))).trans
  field_simp
  linarith

theorem bin_log (hj : j ≤ m) :
    log (ThreeWise.bin m j) = log (m.factorial:ℝ)-log (j.factorial:ℝ)-log ((m-j).factorial:ℝ) := by
  have f (j : ℕ) : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have v : ThreeWise.bin m j*(j.factorial:ℝ)*((m-j).factorial:ℝ) = m.factorial := by
    unfold ThreeWise.bin; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  rw [← v,log_mul (mul_pos (ThreeWise.bin_pos hj) (f j)).ne' (f _).ne',
    log_mul (ThreeWise.bin_pos hj).ne' (f j).ne']
  ring

variable {a k b : ℕ} {β l w C : ℝ}
def cell (m k j b : ℕ) (w C : ℝ) := ThreeWise.bin (m-k) (j-b)*w^j/C
def model (a k j b : ℕ) (β l : ℝ) :=
  (1-exp (-l))*exp (l*((j:ℝ)-a))*(β^b*(1-β)^(k-b))

set_option maxHeartbeats 800000 in
theorem comparison (h : 3200 ≤ H) (mp : 0 < (m:ℝ)) (ha : a ≤ m) (hk : k ≤ m)
    (bk : b ≤ k) (bj : b ≤ j) (jm : j-b ≤ m-k)
    (wp : 0 < w) (cp : 0 < C) (lp : 0 < l) (bp : 0 < β) (b1 : β < 1)
    (od : log w + log (1-β) - log β = l)
    (high : 100*H^50 ≤ m*β) (low : 100*H^50 ≤ m*(1-β))
    (ak : |(a:ℝ)-m*β| ≤ H^18) (jk : |(j:ℝ)-a| ≤ H^18) (kl : (k:ℝ) ≤ H^18)
    (pi : |topAtom w m a/C/(1-exp (-l))-1| ≤ 1/H^12) :
    (1-1/H^10)*model a k j b β l ≤ cell m k j b w C ∧
    cell m k j b w C ≤ (1+1/H^10)*model a k j b β l := by
  have hp : 0 < H := by linarith
  have h1 : 1 ≤ H := by linarith
  have pos := sub_pos.mpr b1
  have ep : 0 < 1-exp (-l) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have ap := ThreeWise.bin_pos ha
  have jp := ThreeWise.bin_pos jm
  have v1 : 1/H^12 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (by linarith [pow_le_pow_right₀ h1 (by decide : 1 ≤ 12)])
  have e := (log_near one_pos (pi.trans_eq (mul_one _).symm) (by positivity) v1).2
  unfold topAtom at e
  rw [log_one,sub_zero,log_div (by positivity) ep.ne',log_div (by positivity) cp.ne',
    log_mul ap.ne' (by positivity),log_pow,bin_log ha] at e
  have km : 100*H^50 ≤ m := by nlinarith
  have b0 : (0:ℝ) ≤ b := by positivity
  have v : (b:ℝ) ≤ k := by exact_mod_cast bk
  have t : 0 ≤ H^18 := by positivity
  obtain ⟨a1,a2⟩ := abs_le.mp ak
  obtain ⟨j1,j2⟩ := abs_le.mp jk
  have f := err_bound (m := m-k) (j := m) h km
    (by rw [Nat.cast_sub hk,abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith)
  have g := err_bound (m := j-b) (j := a) h high
    (by rw [Nat.cast_sub bj,abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith)
  have u := err_bound (m := m-k-(j-b)) (j := m-a) h low
    (by rw [Nat.cast_sub jm,Nat.cast_sub hk,Nat.cast_sub bj,abs_le]; constructor <;> linarith)
    (by rw [Nat.cast_sub ha,abs_le]; constructor <;> linarith)
  unfold err at f g u
  rw [Nat.cast_sub hk] at f
  rw [Nat.cast_sub bj,log_mul mp.ne' bp.ne'] at g
  rw [Nat.cast_sub jm,Nat.cast_sub hk,Nat.cast_sub bj,Nat.cast_sub ha,log_mul mp.ne' pos.ne'] at u
  have v2 : 1/H^10 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ h1)
  have bound : 5*(1/H^12) ≤ (1/H^10)/2 := by field_simp; nlinarith
  have xp : 0 < cell m k j b w C := by unfold cell; positivity
  have yp : 0 < model a k j b β l := by unfold model; positivity
  suffices abs (log (cell m k j b w C)-log (model a k j b β l)) ≤ (1/H^10)/2 by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_div_cancel_left₀] using
      rel_of_log xp yp this (by positivity) (by linarith)
  rw [cell,model,log_div (by positivity) cp.ne',log_mul jp.ne' (by positivity),
    log_pow,bin_log jm,log_mul (by positivity) (by positivity),
    log_mul ep.ne' (by positivity),log_exp,log_mul (by positivity) (by positivity),
    log_pow,log_pow,Nat.cast_sub bk]
  have y := congrArg (fun t : ℝ => t*((j:ℝ)-a)) od
  rw [abs_le] at e f g u ⊢
  constructor <;> linarith only [e,f,g,u,y,bound]
end CrossMany.Atom
