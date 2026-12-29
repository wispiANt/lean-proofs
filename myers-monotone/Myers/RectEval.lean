module

public import Myers.RectPack

@[expose] public section

namespace Myers.Rect

def unit64 (x : ℕ) : ℚ := x/64

namespace Ker

variable (k : Ker)

def go (x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | d+1, lo, hi =>
    bif Nat.ble hi lo then lo else
    let p := (lo+hi)/2
    bif Nat.ble (64 * get k.W k.r p) x then go x d (p+1) hi else go x d lo p

def step (x : ℕ) := k.go x (k.h+1) 0 (k.h+1)
def rAt (i : ℕ) := get k.W k.r i
def cAt (i : ℕ) := get k.W k.c i
def iAt (i : ℕ) := get k.W k.area i
def qAt (i : ℕ) := bif Nat.ble i k.h then
  bif k.o then k.cAt (k.h-i+1) else k.rAt (k.h-i)
  else 0
def radius (x : ℕ) := let i := k.step x; bif Nat.ble i k.h then k.rAt (k.h-i) else 0
def slope (x : ℕ) := k.qAt (k.step x)
def val (x : ℕ) := let i := k.step x; 4096 * k.iAt i + 64*x*k.qAt i
def zArea (x y i j : ℕ) := bif k.o then
  64*y*k.cAt i + (k.h+1-i-j)*x*y + 64*x*k.cAt j else x*y
def sig (x i j : ℕ) := bif k.o then 64*k.cAt i + (k.h+1-i-j)*x else x
def point (x y : ℕ) : ℕ × ℕ :=
  let i := k.step x
  let j := k.step y
  bif Nat.ble (i+j) k.h then (k.val x - k.zArea x y i j, k.sig x i j)
  else (4096*k.iAt (k.h+1) - k.val y, 64*k.slope y)
end Ker

theorem unit_nonneg (x : ℕ) : 0 ≤ unit64 x := by unfold unit64; positivity
theorem to_unit {r x : ℕ} : 64*r ≤ x ↔ (r : ℚ) ≤ unit64 x := by
  unfold unit64; rw [le_div_iff₀ (by norm_num),mul_comm]; norm_cast

namespace Correct
variable {k : Ker} {o : Bool} {s h : ℕ} (H : Correct k o s h)
include H

theorem go_ok (x d a b : ℕ) (ha : a ≤ b) (hb : b ≤ h+1) (hd : b-a ≤ d)
    (hl : ∀ i, i < a → (R s i : ℚ) ≤ unit64 x)
    (hr : ∀ i, b ≤ i → i ≤ h → unit64 x < R s i) :
    Step s h (unit64 x) (k.go x d a b) := by
  induction d generalizing a b with
  | zero =>
    have e : a = b := by omega
    subst b
    exact ⟨hb,hl,hr⟩
  | succ d ih =>
    rw [Ker.go]
    simp only [cond_eq_ite,Nat.ble_eq]
    split_ifs with e hp
    · have : a = b := by omega
      subst b; exact ⟨hb,hl,hr⟩

    · rw [H.r _ (by omega),to_unit] at hp
      refine ih _ _ (by omega) hb (by omega) ?_ hr
      intro i hi
      exact le_trans (by exact_mod_cast w_mono s (show i ≤ (a+b)/2 by omega)) hp
    · rw [H.r _ (by omega),to_unit,not_le] at hp
      refine ih _ _ (by omega) (by omega) (by omega) hl ?_
      intro i hi _
      exact hp.trans_le (by exact_mod_cast w_mono s hi)

theorem step_ok (x : ℕ) : Step s h (unit64 x) (k.step x) := by
  unfold Ker.step
  rw [H.height]
  exact H.go_ok x _ _ _ (by omega) le_rfl (by omega) (by intros; omega) (by intros; omega)

theorem q_ok (i : ℕ) : k.qAt i = Q o s h i := by
  unfold Ker.qAt Q
  simp only [cond_eq_ite,Nat.ble_eq]
  rw [H.height,H.parity]
  split_ifs with ha ho
  · subst o
    rw [Ker.cAt,H.c _ (by omega)]
    simp [C,R,w_succ,P]
  · cases o
    · exact H.r _ (by omega)
    · contradiction
  · rfl

variable {U : ℚ → ℚ} {A Z : ℚ → ℚ → ℚ} {l : ℚ → ℚ} {σ : ℚ → ℚ → ℚ} {T : ℚ → ℚ}
  (G : Formula o s h U A Z l σ T)
include G

theorem radius_ok (x : ℕ) : (k.radius x : ℚ) = T (unit64 x) := by
  rw [G.T_step _ _ (unit_nonneg x) (H.step_ok x)]
  simp only [Ker.radius,cond_eq_ite,Nat.ble_eq]
  rw [H.height]
  split_ifs
  · rw [Ker.rAt,H.r _ (by omega)]
  · simp

theorem slope_ok (x : ℕ) : (k.slope x : ℚ) = l (unit64 x) := by
  rw [G.l_step _ _ (unit_nonneg x) (H.step_ok x),Ker.slope,H.q_ok]

theorem val_ok (x : ℕ) : (k.val x : ℚ) = 4096 * U (unit64 x) := by
  rw [G.U_step _ _ (unit_nonneg x) (H.step_ok x)]
  dsimp only [Ker.val,Ker.iAt]
  rw [H.area _ (H.step_ok x).1,H.q_ok]
  push_cast; unfold unit64; ring

theorem area_ok (x y : ℕ) (hij : k.step x + k.step y ≤ h) :
    (k.zArea x y (k.step x) (k.step y) : ℚ) =
      4096 * Z (unit64 x) (unit64 y) := by
  rw [G.Z_step _ _ _ _ (unit_nonneg x) (unit_nonneg y) (H.step_ok x) (H.step_ok y) hij]
  unfold Ker.zArea Ker.cAt
  rw [cond_eq_ite,H.height,H.parity,H.c _ (H.step_ok x).1,H.c _ (H.step_ok y).1]
  split_ifs <;> push_cast <;> unfold unit64 <;> ring

theorem sig_ok (x y : ℕ) (hij : k.step x + k.step y ≤ h) :
    (k.sig x (k.step x) (k.step y) : ℚ) =
      64 * σ (unit64 x) (unit64 y) := by
  rw [G.σ_step _ _ _ _ (unit_nonneg x) (unit_nonneg y) (H.step_ok x) (H.step_ok y) hij]
  unfold Ker.sig Ker.cAt
  rw [cond_eq_ite,H.height,H.parity,H.c _ (H.step_ok x).1]
  split_ifs <;> push_cast <;> unfold unit64 <;> ring

omit H G in
private theorem sub_ok (a b : ℕ) (v : ℚ) (hv : 0 ≤ v)
    (he : (a : ℚ) - b = 4096*v) : ((a-b : ℕ) : ℚ) = 4096*v := by
  have h : (b : ℚ) ≤ a := by linarith
  rwa [Nat.cast_sub (show b ≤ a by exact_mod_cast h)]

theorem point_ok (x y : ℕ) :
    ((k.point x y).1 : ℚ) = 4096 * A (unit64 x) (unit64 y) ∧
    ((k.point x y).2 : ℚ) = 64 * σ (unit64 x) (unit64 y) := by
  have hx := unit_nonneg x
  have hy := unit_nonneg y
  have hA : 0 ≤ A (unit64 x) (unit64 y) := by
    have hA := G.A_mono 0 _ _ le_rfl hx hy
    rwa [G.A_eq,G.U_zero,G.Z_zero _ hy,sub_zero] at hA
  simp only [Ker.point,cond_eq_ite,Nat.ble_eq]
  rw [H.height]
  split_ifs with hxy
  · refine ⟨sub_ok _ _ _ hA ?_,H.sig_ok G x y hxy⟩
    rw [H.val_ok G,H.area_ok G _ _ hxy,G.A_eq]; ring
  · have ht := G.A_tail _ _ _ _ hx hy (H.step_ok x) (H.step_ok y) (by omega)
    have hs := G.σ_tail _ _ _ _ hx hy (H.step_ok x) (H.step_ok y) (by omega)
    refine ⟨sub_ok _ _ _ hA ?_, ?_⟩
    · rw [Nat.cast_mul,Ker.iAt,H.area _ le_rfl,H.val_ok G,ht]
      norm_num; ring
    · simp [hs, Ker.slope,H.q_ok]
end Correct
end Myers.Rect
