module

public import EH26.LaterFee

/-! Backwards induction for two populations. The new law pays all
marked masses and the old law pays only the designated mass.
The exponent counts precisely the binary forks among marked paths. -/

@[expose] public section
noncomputable section
namespace EH26.Later
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process Laws
open scoped Classical
variable {X : Type}

def Bound (D : Rat) (P : X → Prop) (xs ys : List X) (ts us : List (Test X)) :=
  ∀ (zs : List X), 0 < zs.length → zs.Nodup → (∀ x ∈ zs, P x) → zs ⊆ xs → zs ⊆ ys →
  ∀ (hx : 0 < xs.length) (hy : 0 < ys.length) (z : X),
    weight ts xs hx (fun _ => true) zs ≤ D^(zs.length-1) * weight us ys hy (pick z) zs

variable {D : Rat} {P : X → Prop} {xs ys : List X} {ts us : List (Test X)}

theorem sub_total {f : X → Rat} (h : xs.Sublist ys) (p : ∀ x, 0 ≤ f x) :
    total xs f ≤ total ys f := by
  induction h with
  | slnil => exact Rat.le_refl
  | cons a _ ih => rw [total]; have := p a; grind
  | cons_cons _ _ ih => rw [total,total]; grind

theorem last (sub : xs.Sublist ys) (unique : ∀ x ∈ xs, P x → ∀ y ∈ xs, P y → x = y) :
    Bound D P xs ys ts us := by
  intro zs n nd k hx hy a b z
  cases zs with
  | nil => contradiction
  | cons x zs =>
    have e : zs = [] := by
      cases zs with
      | nil => rfl
      | cons y zs =>
        have h := List.mem_cons_self (a:=x) (l:=y::zs)
        have g : y ∈ x::y::zs := by simp
        have m := unique _ (hx h) (k _ h) _ (hx g) (k _ g)
        exact False.elim ((List.nodup_cons.mp nd).1 (by simp [m]))
    subst zs
    rw [show [x].length - 1 = 0 from rfl,Rat.pow_zero,Rat.one_mul]
    apply Rat.le_trans _ (weak _ _ _ _ _)
    rw [single,single]
    exact sub_total sub (by intro y; split <;> decide)

theorem ask (hd : 0 ≤ D) {ss rr : List (Test X)}
    (l : ∀ t ∈ ss, t.branch = false) (r : ∀ t ∈ rr, t.branch = false)
    (refine : ∀ x ∈ xs, ∀ y ∈ xs, Process.agrees ss x y = true → Process.agrees rr x y = true)
    (rest : ∀ x ∈ xs, P x → Bound D P (pool ss xs x) (pool rr ys x) ts us) :
    Bound D P xs ys (ss++ts) (rr++us) := by
  intro zs n nd k hx hy a b z
  obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos n)
  by_cases e : ∀ y ∈ zs, Process.agrees ss x y = true
  · have f := fun y hy' => refine x (hx m) y (hx hy') (e y hy')
    rw [draw_block _ ts _ ss l (hx m) m e,draw_block _ us _ rr r (hy m) m f]
    exact rest x (hx m) (k x m) _ n nd k
      (fun y h => List.mem_filter.mpr ⟨hx h,e y h⟩)
      (fun y h => List.mem_filter.mpr ⟨hy h,f y h⟩) _ _ _
  obtain ⟨y,h,g⟩ : ∃ y ∈ zs, Process.agrees ss x y ≠ true :=
    (Classical.not_forall.mp e).imp fun _ q =>
      Classical.byContradiction fun v => q fun f => Classical.byContradiction fun u => v ⟨f,u⟩
  rw [draw_zero _ ts _ ss l (hx m) m h g]
  exact Rat.mul_nonneg (Rat.pow_nonneg hd) (wnn ..)

theorem combine {x y D a b c d u v : Rat} {l r n : Nat}
    (p : 0 < x) (hd : 0 ≤ D) (safe : y ≤ D*x)
    (A : x*u ≤ a*b) (B : c*d ≤ y*v)
    (f : a ≤ D^(l-1)*c) (g : b ≤ D^(r-1)*d)
    (pb : 0 ≤ b) (pc : 0 ≤ c) (pv : 0 ≤ v)
    (pl : 0 < l) (pr : 0 < r) (sum : n = l+r) :
    u ≤ D^(n-1)*v := by
  apply Rat.le_of_mul_le_mul_left _ p
  apply Rat.le_trans A
  apply Rat.le_trans (mul_le f g pb (Rat.mul_nonneg (Rat.pow_nonneg hd) pc))
  have e := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans B
    (Rat.mul_le_mul_of_nonneg_right safe pv)) (Rat.pow_nonneg hd (n:=l-1+(r-1)))
  rw [show n-1=l-1+(r-1)+1 by omega,Rat.pow_succ,pow_add]
  rw [pow_add] at e
  grind

end EH26.Later
