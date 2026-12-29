module

public import Myers.RectFormula

@[expose] public section

/-! Packed tables. Generating digits by recurrences avoids both carry
estimates for convolutions and storing one table per kernel. -/
namespace Myers.Rect
open Finset

def get (W p i : ℕ) : ℕ := Nat.mod (Nat.shiftRight p (W*i)) (Nat.pow 2 W)

def tab (W : ℕ) (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => some 0
  | n+1, i, x => bif Nat.blt x (2^W) then
      (tab W f n (i+1) (f i x)).map (fun z => x + Nat.shiftLeft z W)
    else none

theorem get_zero {W x z : ℕ} (hx : x < 2^W) :
    get W (x + Nat.shiftLeft z W) 0 = x := by
  change ((x + (z <<< W)) >>> (W*0)) % (2^W) = x
  rw [Nat.mul_zero,Nat.shiftRight_zero,Nat.shiftLeft_eq, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hx]

theorem get_succ {W x z : ℕ} (hx : x < 2^W) (i : ℕ) :
    get W (x + Nat.shiftLeft z W) (i+1) = get W z i := by
  change ((x + (z <<< W)) >>> (W*(i+1))) % (2^W) = (z >>> (W*i)) % (2^W)
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
    show W * (i+1) = W + W*i by ring,pow_add,← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt hx,zero_add]

theorem tab_ok {W n p : ℕ} {f : ℕ → ℕ → ℕ} (g : ℕ → ℕ) (i : ℕ)
    (he : ∀ j, i ≤ j → j+1 < i+n → f j (g j) = g (j+1))
    (h : tab W f n i (g i) = some p) (j : ℕ) (hj : j < n) :
    get W p j = g (i+j) := by
  induction n generalizing p i j with
  | zero => omega
  | succ n ih =>
    rw [tab] at h
    simp only [cond_eq_ite,Nat.blt_eq] at h
    split_ifs at h with hx
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp h
    cases j with
    | zero => exact get_zero hx
    | succ j =>
      rw [he _ le_rfl (by omega)] at hq
      rw [get_succ hx, show i+(j+1) = i+1+j by omega]
      exact ih _ (fun a ha hb => he _ (by omega) (by omega)) hq _ (by omega)

def nextR (s i x : ℕ) := x * (i+s+1) / (i+1)

theorem nextR_eq (s i : ℕ) : nextR s i (R s i) = R s (i+1) := by
  simp only [nextR, R, w_choose, Nat.choose_mul_succ_eq]
  rw [show i+s+1-s=i+1 by omega,Nat.mul_div_cancel _ (by omega),show i+s+1=i+1+s by omega]

def delta (o : Bool) (W r i : ℕ) : ℕ :=
  bif o then get W r i else bif Nat.beq i 0 then get W r i else get W r i - get W r (i-1)

structure Ker where
  o : Bool
  h : ℕ
  W : ℕ
  r : ℕ
  c : ℕ
  area : ℕ

def mk (o : Bool) (s h W : ℕ) : Option Ker := do
  let r ← tab W (nextR s) (h+1) 0 1
  let c ← tab W (fun i x => x + get W r i) (h+2) 0 0
  let area ← tab W (fun i x => x + get W r i * delta o W r (h-i)) (h+2) 0 0
  return ⟨o,h,W,r,c,area⟩

structure Correct (k : Ker) (o : Bool) (s h : ℕ) : Prop where
  parity : k.o = o
  height : k.h = h
  r : ∀ i, i ≤ h → get k.W k.r i = R s i
  c : ∀ i, i ≤ h+1 → get k.W k.c i = C s i
  area : ∀ i, i ≤ h+1 → get k.W k.area i = I o s h i

theorem delta_eq {s h W r : ℕ} (o : Bool) (hr : ∀ i, i ≤ h → get W r i = R s i)
    (j : ℕ) (hj : j ≤ h) : delta o W r j = w (s+o.toNat) j := by
  cases o with
  | true => simp [delta,cond_eq_ite,hr j hj,R]
  | false =>
    cases j with
    | zero => simp [delta,cond_eq_ite,hr 0 hj,R,w_succ,P_zero]
    | succ j =>
      simp [delta,cond_eq_ite,hr _ hj,hr j (by omega),R,w_succ,P_succ]

theorem mk_ok {s h W : ℕ} {o : Bool} {k : Ker} (hK : mk o s h W = some k) :
    Correct k o s h := by
  simp only [mk,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hK
  obtain ⟨r,hr,c,hc,a,ha,rfl⟩ := hK
  have er : ∀ i, i ≤ h → get W r i = R s i := by
    have hr' : tab W (nextR s) (h+1) 0 (R s 0) = some r := by simpa [R,w_choose] using hr
    intro i hi
    exact tab_ok (R s) 0 (fun j _ _ => nextR_eq _ _) hr' i (by omega) |>.trans (by simp)
  have ec : ∀ i, i ≤ h+1 → get W c i = C s i := by
    have hc' : tab W (fun i x => x + get W r i) (h+2) 0 (C s 0) = some c := by simpa [C] using hc
    intro i hi
    exact (tab_ok (C s) 0 (fun j _ hj => by simp [C,sum_range_succ,er j (by omega)]) hc' i
      (by omega)).trans (by simp)
  refine ⟨rfl,rfl,er,ec,?_⟩
  intro i hi
  have ha' : tab W (fun i x => x + get W r i * delta o W r (h-i)) (h+2) 0 (I o s h 0) = some a := by
    simpa [I] using ha
  exact (tab_ok (I o s h) 0 (fun j _ hj => by
    simp [I,sum_range_succ,er j (by omega),delta_eq o er (h-j) (by omega)]) ha' i (by omega)).trans (by simp)

end Myers.Rect
