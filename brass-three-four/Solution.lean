module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

public section

namespace Br34
open Finset
abbrev Color := Fin 3

def step (x y : Color) : ℤ :=
  if x = y then 0 else if x + 1 = y then 1 else -1

lemma reverseStep : ∀ x y, step x y = -step y x := by decide

lemma square : ∀ a b c d, a ≠ b → b ≠ c → a ≠ d → d ≠ c →
    step a b + step b c = step a d + step d c := by decide

lemma parity : ∀ a b, a ≠ b → (step a b : ZMod 2) = 1 := by decide

variable {n : ℕ} [NeZero n]
local notation "R" => ZMod n

def wind (a b : R → Color) : ℤ :=
  ∑ i, (step (a i) (b (i+1)) + step (b (i+1)) (a (i+1+1)))

def good (a b : R → Color) : Prop :=
  ∀ i, a i ≠ b (i+1) ∧ b (i+1) ≠ a (i+1+1)

lemma shift (f : R → ℤ) : (∑ i, f (i+1)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : R)) f

lemma transport {a b c d : R → Color} (ab : good a b) (cd : good c d)
    (ac : ∀ i, a i ≠ c i) (bd : ∀ i, b i ≠ d i) : wind a b = wind c d := by
  let f := fun i => step (a i) (c i)
  have hh : (∑ i, f (i+1+1)) = ∑ i, f i :=
    (shift (fun i => f (i+1))).trans (shift f)
  apply add_right_cancel (b := ∑ i, f (i+1+1))
  conv_rhs => rw [hh]
  unfold wind
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  dsimp [f]
  linarith [square _ _ _ _ (ab i).1 (bd _) (ac i) (cd i).1,
    square _ _ _ _ (ab i).2 (ac _) (bd _) (cd i).2]

lemma collapse {a b : R → Color} (ab : good a b) (v : Color) (av : ∀ i, a i ≠ v) :
    wind a b = 0 := by
  let f := fun i => step (a i) v
  have hh : (∑ i, f (i+1+1)) = ∑ i, f i :=
    (shift (fun i => f (i+1))).trans (shift f)
  calc
    _ = ∑ i, (f i - f (i+1+1)) := by
      apply sum_congr rfl
      intro i _
      rw [square _ _ _ _ (ab i).1 (ab i).2 (av i) (av _).symm,
        reverseStep v, sub_eq_add_neg]
    _ = 0 := by rw [sum_sub_distrib, hh, sub_self]

lemma allZero (g : R → R → Color) (hg : ∀ j, good (g j) (g (j+1)))
    (k : R) (hk : wind (g k) (g (k+1)) = 0) :
    ∀ j, wind (g j) (g (j+1)) = 0 := by
  have next (j : R) : wind (g j) (g (j+1)) = wind (g (j+1)) (g (j+1+1)) := by
    calc
      _ = wind (fun i => g (j+1) (i+1)) (fun i => g (j+1+1) (i+1)) :=
        transport (hg j) (fun i => hg (j+1) (i+1))
          (fun i => (hg j i).1) (fun i => (hg (j+1) i).1)
      _ = _ := shift (fun i => step (g (j+1) i) (g (j+1+1) (i+1)) +
                    step (g (j+1+1) (i+1)) (g (j+1) (i+1+1)))
  have aux (m : ℕ) : wind (g (k+m)) (g (k+m+1)) = 0 := by
    induction m with
    | zero => simpa using hk
    | succ m ih => rw [Nat.cast_succ, ← add_assoc, ← next, ih]
  intro j
  simpa using aux (j-k).val

lemma splitWind (a b : R → Color) : wind a b =
    (∑ i, step (a i) (b (i+1))) + ∑ i, step (b i) (a (i+1)) := by
  unfold wind
  rw [sum_add_distrib, shift (fun i => step (b i) (a (i+1)))]

lemma obstruction (odd : Odd n) (g : R → R → Color)
    (hr : ∀ j, good (g j) (g (j+1)))
    (hc : ∀ i, good (flip g i) (flip g (i+1)))
    (j i : R) (r : wind (g j) (g (j+1)) = 0)
    (c : wind (flip g i) (flip g (i+1)) = 0) : False := by
  let T := ∑ y, ∑ x, step (g y x) (g (y+1) (x+1))
  have zero : T = 0 := by
    have u : (∑ y, wind (g y) (g (y+1))) = 0 :=
      sum_eq_zero fun y _ => allZero g hr j r y
    have v : (∑ x, wind (flip g x) (flip g (x+1))) = 0 :=
      sum_eq_zero fun x _ => allZero (flip g) hc i c x
    simp only [splitWind, flip, sum_add_distrib] at u v
    rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun x y => step (g y (x+1)) (g (y+1) x))] at v
    have neg : (∑ y, ∑ x, step (g y (x+1)) (g (y+1) x)) =
        -(∑ y, ∑ x, step (g (y+1) x) (g y (x+1))) := by
      simp only [← sum_neg_distrib]
      exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => reverseStep _ _
    rw [neg] at v
    unfold T
    linarith
  have h := congrArg (fun z : ℤ => (z : ZMod 2)) zero
  have s (y x : R) : (step (g y x) (g (y+1) (x+1)) : ZMod 2) = 1 :=
    parity _ _ (hr y x).1
  simp only [T, Int.cast_sum, s, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    Int.cast_zero] at h
  obtain ⟨m, hm⟩ := odd
  rw [hm] at h
  norm_num [show (2 : ZMod 2) = 0 by decide] at h
  simp [show (2 : ZMod 2) = 0 by decide] at h
end Br34

namespace Br34
open Finset
variable {n h : ℕ} [NeZero n]
local notation "R" => ZMod n
local notation "H" => Fin (h+1)

lemma avoid {α β : Type} [Fintype β] [DecidableEq β] (s : Finset α)
    (f : α → β) (lt : s.card < Fintype.card β) : ∃ b, ∀ a ∈ s, f a ≠ b := by
  by_contra! bad
  have e : s.image f = univ := eq_univ_of_forall fun b => mem_image.mpr (bad b)
  have le := card_image_le (s := s) (f := f)
  rw [e, card_univ] at le
  omega

lemma avoidPair {α : Type} (s : Finset α) (f : α → R) (lt : 2*s.card < n) :
    ∃ b, ∀ a ∈ s, f a ≠ b ∧ f a ≠ b+1 := by
  classical
  let t := s.image f ∪ s.image (fun a => f a - 1)
  have size : t.card < Fintype.card R := by
    rw [ZMod.card]
    exact lt_of_le_of_lt ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le)) (by omega)
  obtain ⟨b,hb⟩ := avoid t id size
  refine ⟨b, fun a ha => ⟨hb _ (mem_union_left _ (mem_image_of_mem _ ha)), ?_⟩⟩
  intro eq
  exact hb _ (mem_union_right _ (mem_image_of_mem (fun a => f a - 1) ha))
    (by simp [eq])

lemma along (a b : H → R → Color) (g : ∀ l, good (a l) (b l))
    (va : ∀ l k : H, l.val+1=k.val → ∀ i, a l i ≠ a k i)
    (vb : ∀ l k : H, l.val+1=k.val → ∀ i, b l i ≠ b k i)
    (p q : H) : wind (a p) (b p) = wind (a q) (b q) := by
  have same (t : H) : wind (a 0) (b 0) = wind (a t) (b t) := by
    induction t using Fin.induction with
    | zero => rfl
    | succ i ih =>
      exact ih.trans (transport (g _) (g _) (va _ _ rfl) (vb _ _ rfl))
  exact (same p).symm.trans (same q)

abbrev Label (h n : ℕ) := (Fin (h+1) × ZMod n × ZMod n) ⊕ ZMod n ⊕ ZMod n
def X (l : H) (y x : R) : Label h n := .inl (l,y,x)
def L (x : R) : Label h n := .inr (.inl x)
def U (y : R) : Label h n := .inr (.inr y)

def Adj (x y : R) := x+1=y ∨ y+1=x

theorem layers (odd : Odd n) (s : Finset (Label h n))
    (hs : s.card ≤ h) (hn : 2*s.card < n)
    (f : Label h n → Color)
    (diag : ∀ l y x z w, X l y x ∉ s → X l z w ∉ s → Adj y z → Adj x w →
      f (X l y x) ≠ f (X l z w))
    (vert : ∀ (l k : H) y x, l.val+1=k.val → X l y x ∉ s → X k y x ∉ s →
      f (X l y x) ≠ f (X k y x))
    (low : ∀ y x, X 0 y x ∉ s → L x ∉ s → f (X 0 y x) ≠ f (L x))
    (high : ∀ y x, X (Fin.last h) y x ∉ s → U y ∉ s →
      f (X (Fin.last h) y x) ≠ f (U y)) : False := by
  obtain ⟨p,hp⟩ := avoid s (Sum.elim Prod.fst (fun _ => (0 : H)))
    (by simpa using Nat.lt_succ_of_le hs)
  obtain ⟨j,hj⟩ := avoidPair s (Sum.elim (fun t => t.2.1) (Sum.elim id id)) hn
  obtain ⟨i,hi⟩ := avoidPair s (Sum.elim (fun t => t.2.2) (Sum.elim id id)) hn
  have P (y x : R) : X p y x ∉ s := fun e => hp _ e rfl
  have J (l : H) (x : R) : X l j x ∉ s := fun e => (hj _ e).1 rfl
  have K (l : H) (x : R) : X l (j+1) x ∉ s := fun e => (hj _ e).2 rfl
  have I (l : H) (y : R) : X l y i ∉ s := fun e => (hi _ e).1 rfl
  have M (l : H) (y : R) : X l y (i+1) ∉ s := fun e => (hi _ e).2 rfl
  let g := fun l y x => f (X l y x)
  have row (l : H) (y : R) (a : ∀ x, X l y x ∉ s) (b : ∀ x, X l (y+1) x ∉ s) :
      good (g l y) (g l (y+1)) :=
    fun x => ⟨diag _ _ _ _ _ (a _) (b _) (.inl rfl) (.inl rfl),
      diag _ _ _ _ _ (b _) (a _) (.inr rfl) (.inl rfl)⟩
  have col (l : H) (x : R) (a : ∀ y, X l y x ∉ s) (b : ∀ y, X l y (x+1) ∉ s) :
      good (flip (g l) x) (flip (g l) (x+1)) :=
    fun y => ⟨diag _ _ _ _ _ (a _) (b _) (.inl rfl) (.inl rfl),
      diag _ _ _ _ _ (b _) (a _) (.inl rfl) (.inr rfl)⟩
  apply obstruction odd (g p) (fun y => row p y (P _) (P _))
    (fun x => col p x (fun y => P y _) (fun y => P y _)) j i
  · exact (along (fun l => g l j) (fun l => g l (j+1))
      (fun l => row l j (J l) (K l))
      (fun l k e x => vert l k _ _ e (J l x) (J k x))
      (fun l k e x => vert l k _ _ e (K l x) (K k x)) p (Fin.last h)).trans
      (collapse (row _ j (J _) (K _)) (f (U j))
        (fun x => high j x (J _ x) (fun e => (hj _ e).1 rfl)))
  · exact (along (fun l => flip (g l) i) (fun l => flip (g l) (i+1))
      (fun l => col l i (I l) (M l))
      (fun l k e y => vert l k _ _ e (I l y) (I k y))
      (fun l k e y => vert l k _ _ e (M l y) (M k y)) p 0).trans
      (collapse (col _ i (I _) (M _)) (f (L i))
        (fun y => low y i (I _ y) (fun e => (hi _ e).1 rfl)))
end Br34

noncomputable section
set_option linter.unusedSectionVars false
namespace Br34
open Real
structure Params (h n : ℕ) where
  size : n = 2*h+1
  pos : 0 < h
  t : ℝ
  tp : 0 < t
  period : n*t = π

namespace Params
variable {h n : ℕ} [NeZero n] (p : Params h n)
local notation "R" => ZMod n
local notation "H" => Fin (h+1)

lemma half : 2*(h:ℝ)*p.t + p.t = π := by
  have e := p.period
  conv at e => lhs; lhs; arg 1; rw [p.size]
  push_cast at e
  linarith

lemma small : p.t < π/2 := by
  have a : (1:ℝ) ≤ h := by exact_mod_cast p.pos
  nlinarith [p.half,p.tp]

lemma ct : 0 < cos p.t := cos_pos_of_mem_Ioo ⟨by linarith [p.tp,pi_pos],p.small⟩

def angle (x : R) := x.val * (π-p.t)
def dot (x y : R) := cos (p.angle x - p.angle y)

@[simp] lemma self (x : R) : p.dot x x = 1 := by simp [dot]
lemma sym (x y : R) : p.dot x y = p.dot y x := by
  unfold dot
  rw [← cos_neg, neg_sub]

lemma rangeDot (x y : R) (ne : x ≠ y) :
    -cos p.t ≤ p.dot x y ∧ p.dot x y < 1 := by
  wlog xy : y.val < x.val generalizing x y
  · rw [p.sym]
    have v : x.val ≠ y.val := fun a => ne (ZMod.val_injective n a)
    exact this y x ne.symm (by omega)
  let d := x.val - y.val
  have dp : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by unfold d; omega)
  have dl : (d:ℝ)+1 ≤ n := by
    exact_mod_cast (show d+1 ≤ n by unfold d; have := x.val_lt; omega)
  have a : p.t ≤ d*p.t := by nlinarith [p.tp]
  have b : d*p.t ≤ π - p.t := by nlinarith [p.tp,p.period]
  have c := cos_le_cos_of_nonneg_of_le_pi p.tp.le (by linarith [p.tp] : d*p.t ≤ π) a
  have e := cos_le_cos_of_nonneg_of_le_pi (by linarith [p.tp] : 0 ≤ d*p.t)
    (by linarith [p.tp] : π - p.t ≤ π) b
  rw [cos_pi_sub] at e
  have f := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [p.small,pi_pos]) p.tp
  rw [cos_zero] at f
  have eq : p.angle x - p.angle y = d*π - d*p.t := by
    unfold angle d
    rw [Nat.cast_sub xy.le]
    ring
  rw [dot,eq,cos_nat_mul_pi_sub]
  rcases neg_one_pow_eq_or ℝ d with u|u <;> rw [u] <;> constructor <;> linarith

lemma lower (x y : R) : -cos p.t ≤ p.dot x y := by
  by_cases e : x = y
  · subst y; rw [self]; linarith [p.ct]
  exact (p.rangeDot x y e).1

lemma edgeDot (x y : R) (a : Adj x y) : p.dot x y = -cos p.t := by
  wlog e : x+1=y generalizing x y
  · rw [p.sym]; exact this y x (.inl (a.resolve_left e)) (a.resolve_left e)
  subst y
  have : Fact (1 < n) := ⟨by have := p.size; have := p.pos; omega⟩
  rw [p.sym,dot,angle,angle,ZMod.val_add,ZMod.val_one]
  by_cases b : x.val+1 < n
  · rw [Nat.mod_eq_of_lt b]
    push_cast
    convert cos_pi_sub p.t using 2
    ring
  have u : x.val+1=n := by have := x.val_lt; omega
  have v : (x.val:ℝ)=2*h := by exact_mod_cast (show x.val=2*h by have := p.size; omega)
  rw [u,Nat.mod_self,Nat.cast_zero,v]
  have eq : 0*(π-p.t)-2*h*(π-p.t) = π-p.t-h*(2*π) := by linarith [p.half]
  rw [eq,cos_sub_nat_mul_two_pi,cos_pi_sub]

def lat (l : H) := p.t/4 + l.val*p.t
@[simp] lemma lat0 : p.lat 0 = p.t/4 := by simp [lat]
@[simp] lemma latH : p.lat (Fin.last h) = π/2 - p.t/4 := by
  simp only [lat, Fin.val_last]; linarith [p.half]
lemma bounds (l : H) : p.t/4 ≤ p.lat l ∧ p.lat l ≤ π/2-p.t/4 := by
  have a : (l.val:ℝ) ≤ h := by exact_mod_cast (show l.val ≤ h by omega)
  unfold lat
  constructor
  · have := p.tp; exact le_add_of_nonneg_right (by positivity)
  · nlinarith [p.half,p.tp]

lemma cp (l : H) : 0 < cos (p.lat l) :=
  cos_pos_of_mem_Ioo ⟨by linarith [(p.bounds l).1,p.tp,pi_pos],
    by linarith [(p.bounds l).2,p.tp]⟩
lemma sp (l : H) : 0 < sin (p.lat l) :=
  sin_pos_of_pos_of_lt_pi (by linarith [(p.bounds l).1,p.tp])
    (by linarith [(p.bounds l).2,p.tp,pi_pos])
lemma sep (l k : H) (ne : l ≠ k) : cos (p.lat l - p.lat k) ≤ cos p.t := by
  wlog e : k.val < l.val generalizing l k
  · rw [← cos_neg,neg_sub]; exact this k l ne.symm (by omega)
  have u : (k.val:ℝ)+1 ≤ l.val := by exact_mod_cast e
  apply cos_le_cos_of_nonneg_of_le_pi p.tp.le
  · linarith [(p.bounds l).2,(p.bounds k).1,p.tp,pi_pos]
  · unfold lat; nlinarith [p.tp]
lemma latInj (l k : H) (e : cos (p.lat l) = cos (p.lat k)) : l = k := by
  have mem (i : H) : p.lat i ∈ Set.Icc 0 π :=
    ⟨by linarith [(p.bounds i).1,p.tp],by linarith [(p.bounds i).2,p.tp,pi_pos]⟩
  have a := strictAntiOn_cos.injOn (mem l) (mem k) e
  simp only [lat,add_right_inj] at a
  exact Fin.ext (by exact_mod_cast mul_right_cancel₀ p.tp.ne' a)
end Params
end Br34
end

noncomputable section
set_option linter.unusedSectionVars false
namespace Br34
open Real
abbrev E := EuclideanSpace ℝ (Fin 4)

structure Cap {h n : ℕ} (p : Params h n) where
  r : ℝ
  pos : 0 < r
  small : r < 1
  eq : 1 + r^2 + 2*r*cos (p.t/4) = 2 + 2*cos p.t

namespace Params
variable {h n : ℕ} [NeZero n] (p : Params h n)
local notation "R" => ZMod n
local notation "H" => Fin (h+1)

lemma cap : Nonempty (Cap p) := by
  let f := fun r : ℝ => 1 + r^2 + 2*r*cos (p.t/4)
  have a : f 0 < 2 + 2*cos p.t := by unfold f; linarith [p.ct]
  have b : 2 + 2*cos p.t < f 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [p.tp] : 0 ≤ p.t/4)
      (by linarith [p.small,pi_pos] : p.t ≤ π) (by linarith [p.tp])
    unfold f; linarith
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
    (f := f) (by unfold f; fun_prop) ⟨a.le,b.le⟩
  exact ⟨⟨r,hr.1.lt_of_ne (by rintro rfl; linarith),
    hr.2.lt_of_ne (by rintro rfl; linarith), e⟩⟩

def pt (s : ℕ) (a b : ℝ) (x y : R) : E := WithLp.toLp 2
  ![(-1)^s*a*cos (p.angle x), (-1)^s*a*sin (p.angle x),
    (-1)^s*b*cos (p.angle y), (-1)^s*b*sin (p.angle y)]

lemma signSq (s : ℕ) : ((-1:ℝ)^s)^2 = 1 := by
  rcases neg_one_pow_eq_or ℝ s with e|e <;> rw [e] <;> norm_num

lemma block (s t : ℕ) (a c : ℝ) (x z : R) :
    ((-1)^s*a*cos (p.angle x)-(-1)^t*c*cos (p.angle z))^2 +
    ((-1)^s*a*sin (p.angle x)-(-1)^t*c*sin (p.angle z))^2 =
    a^2+c^2-2*((-1)^s*(-1)^t*p.dot x z)*a*c := by
  rw [dot,cos_sub]
  have u (i : ℕ) (b r : ℝ) :
      ((-1:ℝ)^i)^2*b^2*(cos r^2 + sin r^2) = b^2 := by
    rw [signSq,cos_sq_add_sin_sq]; ring
  linear_combination u s a (p.angle x) + u t c (p.angle z)

lemma dst (s t : ℕ) (a b c d : ℝ) (x y z w : R) :
    dist (p.pt s a b x y) (p.pt t c d z w)^2 =
    (a^2+b^2)+(c^2+d^2)-2*((-1)^s*(-1)^t*p.dot x z*(a*c) +
      (-1)^s*(-1)^t*p.dot y w*(b*d)) := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_four]
  simp [pt,Real.dist_eq,sq_abs]
  linear_combination p.block s t a c x z + p.block s t b d y w

lemma radii {s t : ℕ} {a b c d : ℝ} {x y z w : R}
    (e : p.pt s a b x y = p.pt t c d z w) : a^2=c^2 ∧ b^2=d^2 := by
  have r (i : ℕ) (u v : ℝ) (j k : R) :
      (p.pt i u v j k 0)^2 + (p.pt i u v j k 1)^2 = u^2 ∧
      (p.pt i u v j k 2)^2 + (p.pt i u v j k 3)^2 = v^2 := by
    simp [pt,mul_pow,signSq,← mul_add,cos_sq_add_sin_sq]
  have u := r s a b x y
  rw [e] at u
  exact ⟨u.1.symm.trans (r t c d z w).1,u.2.symm.trans (r t c d z w).2⟩

lemma axis {s : ℕ} {a : ℝ} {x z : R} (ha : 0 < a)
    (e : (-1)^s*a*cos (p.angle x) = (-1)^s*a*cos (p.angle z))
    (f : (-1)^s*a*sin (p.angle x) = (-1)^s*a*sin (p.angle z)) : x = z := by
  have m : (-1:ℝ)^s*a ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) ha.ne'
  by_contra ne
  have u := (p.rangeDot x z ne).2
  rw [dot,cos_sub,mul_left_cancel₀ m e,mul_left_cancel₀ m f,← sq,← sq,cos_sq_add_sin_sq] at u
  exact lt_irrefl _ u

def layer (l : H) (y x : R) := p.pt l.val (cos (p.lat l)) (sin (p.lat l)) x y
def bot (r : ℝ) (x : R) := p.pt 1 r 0 x 0
def top (r : ℝ) (y : R) := p.pt (h+1) 0 r 0 y
def embed (r : ℝ) : Label h n → E :=
  Sum.elim (fun t => p.layer t.1 t.2.1 t.2.2) (Sum.elim (p.bot r) (p.top r))

lemma inject (q : Cap p) : Function.Injective (p.embed q.r) := by
  rintro (⟨l,y,x⟩|x|y) (⟨k,w,z⟩|z|w) e
  all_goals simp only [embed,Sum.elim_inl,Sum.elim_inr,layer,bot,top] at e
  all_goals obtain ⟨a,b⟩ := p.radii e
  · have lk := p.latInj l k (by nlinarith [p.cp l,p.cp k])
    subst k
    have xz := p.axis (s := l.val) (x := x) (z := z) (p.cp l)
      (congrArg (fun v : E => v 0) e) (congrArg (fun v : E => v 1) e)
    have yw := p.axis (s := l.val) (x := y) (z := w) (p.sp l)
      (congrArg (fun v : E => v 2) e) (congrArg (fun v : E => v 3) e)
    rw [xz,yw]
  · nlinarith [p.sp l]
  · nlinarith [p.cp l]
  · nlinarith [p.sp k]
  · rw [p.axis (s := 1) (x := x) (z := z) q.pos
      (congrArg (fun v : E => v 0) e) (congrArg (fun v : E => v 1) e)]
  · nlinarith [q.pos]
  · nlinarith [p.cp k]
  · nlinarith [q.pos]
  · rw [p.axis (s := h+1) (x := y) (z := w) q.pos
      (congrArg (fun v : E => v 2) e) (congrArg (fun v : E => v 3) e)]
end Params
end Br34
end

noncomputable section
set_option linter.unusedSectionVars false
namespace Br34.Params
open Real
variable {h n : ℕ} [NeZero n] (p : Params h n)
local notation "R" => ZMod n
local notation "H" => Fin (h+1)

lemma signed (s t : ℕ) (x y : R) :
    -1 ≤ (-1)^s*(-1)^t*p.dot x y := by
  unfold dot
  rcases neg_one_pow_eq_or ℝ s with a|a <;>
    rcases neg_one_pow_eq_or ℝ t with b|b <;> rw [a,b] <;>
    linarith [neg_one_le_cos (p.angle x - p.angle y), cos_le_one (p.angle x - p.angle y)]

lemma opposite (s : ℕ) : (-1:ℝ)^s*(-1)^(s+1) = -1 := by
  rw [pow_succ,← mul_assoc,← sq,signSq,one_mul]

lemma sameLayer (l : H) (y x w z : R) :
    dist (p.layer l y x) (p.layer l w z)^2 =
      2-2*(p.dot x z*cos (p.lat l)^2 + p.dot y w*sin (p.lat l)^2) := by
  rw [layer,layer,dst,cos_sq_add_sin_sq,← sq,signSq]; ring

lemma diagonal (l : H) (y x w z : R) (a : Adj y w) (b : Adj x z) :
    dist (p.layer l y x) (p.layer l w z)^2 = 2+2*cos p.t := by
  rw [sameLayer,p.edgeDot _ _ a,p.edgeDot _ _ b,← mul_add,cos_sq_add_sin_sq]
  ring

lemma vertical (l k : H) (y x : R) (e : l.val+1=k.val) :
    dist (p.layer l y x) (p.layer k y x)^2 = 2+2*cos p.t := by
  have a : p.lat k - p.lat l = p.t := by
    unfold lat; rw [← e,Nat.cast_add,Nat.cast_one]; ring
  have b := congrArg cos a
  rw [cos_sub] at b
  rw [layer,layer,dst,cos_sq_add_sin_sq,cos_sq_add_sin_sq,self,self,← e,opposite]
  linarith

lemma layersBound (l k : H) (y x w z : R) :
    dist (p.layer l y x) (p.layer k w z)^2 ≤ 2+2*cos p.t := by
  by_cases e : l=k
  · subst k
    rw [sameLayer]
    have a := mul_le_mul_of_nonneg_right (p.lower x z) (sq_nonneg (cos (p.lat l)))
    have b := mul_le_mul_of_nonneg_right (p.lower y w) (sq_nonneg (sin (p.lat l)))
    have c := congrArg (fun v => cos p.t * v) (cos_sq_add_sin_sq (p.lat l))
    linarith
  rw [layer,layer,dst,cos_sq_add_sin_sq,cos_sq_add_sin_sq]
  have a := mul_le_mul_of_nonneg_right (p.signed l.val k.val x z)
    (mul_pos (p.cp l) (p.cp k)).le
  have b := mul_le_mul_of_nonneg_right (p.signed l.val k.val y w)
    (mul_pos (p.sp l) (p.sp k)).le
  have c := p.sep l k e
  rw [cos_sub] at c
  linarith

lemma bottomEdge (q : Cap p) (y x : R) :
    dist (p.layer 0 y x) (p.bot q.r x)^2 = 2+2*cos p.t := by
  rw [layer,bot,dst,cos_sq_add_sin_sq,lat0,self,Fin.val_zero]
  linarith [q.eq]

lemma topEdge (q : Cap p) (y x : R) :
    dist (p.layer (Fin.last h) y x) (p.top q.r y)^2 = 2+2*cos p.t := by
  rw [layer,top,dst,cos_sq_add_sin_sq,latH,sin_pi_div_two_sub,self,Fin.val_last,opposite]
  linarith [q.eq]

lemma bottomBound (q : Cap p) (l : H) (y x z : R) :
    dist (p.layer l y x) (p.bot q.r z)^2 ≤ 2+2*cos p.t := by
  rw [layer,bot,dst,cos_sq_add_sin_sq]
  have u := cos_le_cos_of_nonneg_of_le_pi (by linarith [p.tp])
    (by linarith [(p.bounds l).2,pi_pos,p.tp]) (p.bounds l).1
  have a := mul_le_mul_of_nonneg_right (p.signed l.val 1 x z) (mul_pos (p.cp l) q.pos).le
  linarith [q.eq,mul_le_mul_of_nonneg_right u q.pos.le]

lemma topBound (q : Cap p) (l : H) (y x w : R) :
    dist (p.layer l y x) (p.top q.r w)^2 ≤ 2+2*cos p.t := by
  rw [layer,top,dst,cos_sq_add_sin_sq]
  have u : sin (p.lat l) ≤ cos (p.t/4) := by
    rw [← cos_pi_div_two_sub]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith [p.tp])
      (by linarith [(p.bounds l).1,pi_pos,p.tp]) (by linarith [(p.bounds l).2])
  have a := mul_le_mul_of_nonneg_right (p.signed l.val (h+1) y w) (mul_pos (p.sp l) q.pos).le
  linarith [q.eq,mul_le_mul_of_nonneg_right u q.pos.le]

lemma capBound (q : Cap p) (x z : R) :
    2*q.r^2 - 2*p.dot x z*q.r^2 ≤ 2+2*cos p.t := by
  have a : q.r^2 ≤ 1 := by nlinarith [q.pos,q.small]
  nlinarith [mul_le_mul_of_nonneg_right (p.lower x z) (sq_nonneg q.r),
    mul_le_mul_of_nonneg_left a p.ct.le]

lemma bound (q : Cap p) (i j : Label h n) :
    dist (p.embed q.r i) (p.embed q.r j)^2 ≤ 2+2*cos p.t := by
  rcases i with ⟨l,y,x⟩|x|y <;> rcases j with ⟨k,w,z⟩|z|w <;>
    simp only [embed,Sum.elim_inl,Sum.elim_inr]
  · exact p.layersBound _ _ _ _ _ _
  · exact p.bottomBound q _ _ _ _
  · exact p.topBound q _ _ _ _
  · rw [dist_comm]; exact p.bottomBound q _ _ _ _
  · rw [bot,bot,dst,← sq,signSq]; linarith [p.capBound q x z]
  · rw [bot,top,dst]; nlinarith [q.pos,q.small,p.ct]
  · rw [dist_comm]; exact p.topBound q _ _ _ _
  · rw [top,bot,dst]; nlinarith [q.pos,q.small,p.ct]
  · rw [top,top,dst,← sq,signSq]; linarith [p.capBound q y w]
end Br34.Params
end

open Finset Real
namespace Br34

/-- Every deletion budget is defeated by a finite Euclidean four-dimensional
configuration. The monochromatic pair attains the original diameter, so in
particular the diameter remains the same after deletion. -/
theorem brass_three_four (m : ℕ) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 4))) (D : ℝ), 0 < D ∧
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) ∧
      ∀ T : Finset (EuclideanSpace ℝ (Fin 4)), T.card ≤ m →
        ∀ c : {x // x ∈ S ∧ x ∉ T} → Fin 3,
        ∃ x y, dist x.val y.val = D ∧ c x = c y := by
  classical
  let h := m+1
  let n := 2*h+1
  have : NeZero n := ⟨by unfold n; omega⟩
  have np : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let p : Params h n := ⟨rfl, Nat.succ_pos _, π/n, div_pos pi_pos np,
    by field_simp⟩
  obtain ⟨q⟩ := p.cap
  let F := p.embed q.r
  let S := univ.image F
  let D := √(2+2*cos p.t)
  have dp : 0 < D := sqrt_pos.2 (by linarith [p.ct])
  have ds : D^2 = 2+2*cos p.t := sq_sqrt (by linarith [p.ct])
  refine ⟨S,D,dp,?_,?_⟩
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have a : dist (F i) (F j)^2 ≤ 2+2*cos p.t := p.bound q i j
    nlinarith
  intro T ht c
  let s := univ.filter fun i => F i ∈ T
  have hs : s.card ≤ m := by
    have sub : s.image F ⊆ T := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).2
    have le := card_le_card sub
    rw [card_image_of_injective _ (p.inject q)] at le
    exact le.trans ht
  have live (i : Label h n) (hi : i ∉ s) : F i ∈ S ∧ F i ∉ T :=
    ⟨mem_image_of_mem _ (mem_univ _), fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩)⟩
  let f := fun i => if hi : i ∉ s then c ⟨F i,live i hi⟩ else 0
  by_contra bad
  have diff (i j : Label h n) (hi : i ∉ s) (hj : j ∉ s)
      (eq : dist (F i) (F j)^2 = 2+2*cos p.t) : f i ≠ f j := by
    intro e
    simp only [f,dite_eq_left hi,dite_eq_left hj] at e
    refine bad ⟨⟨F i,live i hi⟩,⟨F j,live j hj⟩,?_,e⟩
    change dist (F i) (F j) = D
    nlinarith [dist_nonneg (x := F i) (y := F j)]
  exact layers ⟨h,rfl⟩ s (by unfold h; omega) (by unfold h; omega) f
    (fun l y x w z a b u v => diff _ _ a b (p.diagonal l y x w z u v))
    (fun l k y x e a b => diff _ _ a b (p.vertical l k y x e))
    (fun y x a b => diff _ _ a b (p.bottomEdge q y x))
    (fun y x a b => diff _ _ a b (p.topEdge q y x))
end Br34
