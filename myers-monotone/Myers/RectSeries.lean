module

public import Myers.RectChord
public import Myers.RectRange
public import Myers.RectEval

@[expose] public section

/-! All rational values are cleared by fixed factors before
checking the four tests. A certificate supplies integer thresholds and
a splitting tree. The checker derives every box and the table entries. -/
namespace Myers.Rect

@[simp] theorem unit_mul (x : ℕ) : unit64 (64*x) = x := by unfold unit64; push_cast; ring
theorem unit_num : unit64 64 = 1 := by norm_num [unit64]
theorem unit_product (z x : ℕ) : unit64 (z*x) = unit64 z * x := by
  unfold unit64; push_cast; ring
theorem unit_minus {z : ℕ} (hz : z ≤ 64) (x : ℕ) : unit64 ((64-z)*x) = (1-unit64 z)*x := by
  unfold unit64; rw [Nat.cast_mul,Nat.cast_sub hz]; norm_num; ring
theorem unit_add (x y : ℕ) : unit64 (x+y) = unit64 x + unit64 y := by
  unfold unit64; push_cast; ring
theorem unit_le {z : ℕ} (hz : z ≤ 64) : unit64 z ≤ 1 := by
  unfold unit64; rw [div_le_iff₀ (by norm_num),one_mul]; exact_mod_cast hz

namespace Ker
variable (k : Ker)

def t1 (L R n : ℕ) := Nat.ble (2*n*4096*k.slope (64*L)) (k.point (64*n) (64*R)).1
def t2 (m n x y : ℕ) := Nat.ble
  (n*(4096*m*k.slope (64*x)+2*(k.val (64*m) - (k.point (64*m) (64*y)).1))) (k.val (64*n)*m)
def t3 (L R m n z : ℕ) := Nat.ble z 64 &&
  Nat.ble (k.val (64*(R+2*n))) (k.val ((64-z)*m) +
    (k.point (64*L+z*m) (64*n)).1 + (k.point (z*m) (64*(R+n))).1)

def tan (p : ℕ × ℕ) (y c : ℕ) : ℤ := (p.1 : ℤ) - p.2 * ((y : ℤ)-c)
def corner (z w x₀ x₁ c d e u b : ℕ) : Bool :=
  let a := ((64*u+z*b : ℕ) : ℤ) - x₀
  let L := tan (k.point x₀ c) (64*b) c
  let R := tan (k.point x₁ c) (64*b) c
  let V := tan (k.point (z*b) d) (64*(u+b)) d
  let upper := (k.val e : ℤ) + (64:ℤ) * k.slope e * (((64*(u+2*b) : ℕ) : ℤ) - e)
  decide (upper * w ≤ ((k.val ((64-z)*b) : ℤ)+V)*w + (w-a)*L + a*R)

def t4 (L R m n z : ℕ) :=
  let c := 32*(m+n)
  let d := 32*(L+R+m+n)
  let e := 32*(L+R+2*m+2*n)
  let x₀ := 64*L+z*m
  let x₁ := 64*R+z*n
  let w := max 1 (x₁-x₀)
  let f := k.corner z w x₀ x₁ c d e
  Nat.ble z 64 && f L m && f R m && f L n && f R n
end Ker

namespace Correct
variable {k : Ker} {o : Bool} {s h : ℕ} {U : ℚ → ℚ} {A Z : ℚ → ℚ → ℚ} {l : ℚ → ℚ}
  {σ : ℚ → ℚ → ℚ} {T : ℚ → ℚ} (H : Correct k o s h) (G : Formula o s h U A Z l σ T)
  {L R m n z u b : ℕ}
include H G

theorem t1_ok (hl : L ≤ u) (hr : u ≤ R) (hb : 0 < b) (hn : b ≤ n) (hc : k.t1 L R n) :
    Win U A u b := by
  rw [Ker.t1,Nat.ble_eq] at hc
  have hq := (Nat.cast_le (α := ℚ)).mpr hc
  rw [(H.point_ok G _ _).1] at hq
  simp only [Nat.cast_mul, H.slope_ok G,unit_mul] at hq
  apply test1 G.toProps (L := L) (R := R) (n := n) (by positivity) (by exact_mod_cast hl)
    (by exact_mod_cast hr) (by exact_mod_cast hb) (by exact_mod_cast hn)
  norm_num at hq
  linarith

theorem t2_ok {x : ℕ} (hx : x ≤ u+b) (hr : u ≤ R) (hm : 0 < m) (hb : m ≤ b) (hn : b ≤ n)
    (hc : k.t2 m n x (R+n)) : Win U A u b := by
  have hz : 0 ≤ Z (m : ℚ) ((R+n : ℕ) : ℚ) := by
    have hy : 0 ≤ ((R+n : ℕ) : ℚ) := by positivity
    have h1 := G.A_anti m 0 _ (by positivity) le_rfl hy
    rw [G.A_eq,G.A_eq,G.Z_symm _ 0,G.Z_zero _ (by positivity)] at h1
    linarith
  have hd : (k.point (64*m) (64*(R+n))).1 ≤ k.val (64*m) := by
    suffices ((k.point (64*m) (64*(R+n))).1 : ℚ) ≤ k.val (64*m) by exact_mod_cast this
    rw [(H.point_ok G _ _).1,H.val_ok G,unit_mul,unit_mul,G.A_eq]
    linarith
  rw [Ker.t2,Nat.ble_eq] at hc
  have hq := (Nat.cast_le (α := ℚ)).mpr hc
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hd,H.val_ok G,H.slope_ok G,
    (H.point_ok G _ _).1,unit_mul,G.A_eq] at hq
  apply test2 G.toProps (x := x) (R := R) (m := m) (n := n) (by positivity)
    (by exact_mod_cast hx) (by exact_mod_cast hr) (by exact_mod_cast hm)
    (by exact_mod_cast hb) (by exact_mod_cast hn)
  norm_num at hq
  linarith

theorem t3_ok (hl : L ≤ u) (hr : u ≤ R) (hb : m ≤ b) (hn : b ≤ n) (hc : k.t3 L R m n z) :
    Win U A u b := by
  simp only [Ker.t3,Bool.and_eq_true,Nat.ble_eq] at hc
  have hq := (Nat.cast_le (α := ℚ)).mpr hc.2
  simp only [Nat.cast_add,H.val_ok G,(H.point_ok G _ _).1,unit_add,unit_product,
    unit_minus hc.1,unit_num,one_mul] at hq
  apply test3 G.toProps (L := L) (R := R) (m := m) (n := n) (by positivity) (by exact_mod_cast hl)
    (by exact_mod_cast hr) (by positivity) (by exact_mod_cast hb) (by exact_mod_cast hn)
    (unit_nonneg z) (unit_le hc.1)
  push_cast at hq
  linarith

theorem tan_ok (x y c : ℕ) :
    (Ker.tan (k.point x c) y c : ℚ) =
      4096 * tang A σ (unit64 x) (unit64 c) (unit64 y) := by
  simp only [Ker.tan,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    (H.point_ok G _ _).1,(H.point_ok G _ _).2,tang]
  unfold unit64; ring

omit H G in
theorem interp_scale {a w : ℚ} (hw : 0 < w) (x y : ℚ) :
    mix (a/w) x y * w = (w-a)*x+a*y := by
  unfold mix; field_simp

set_option maxHeartbeats 800000 in
theorem corner_ok {w x₀ x₁ c d e : ℕ} (hw : 0 < w) (hz : z ≤ 64)
    (hc : k.corner z w x₀ x₁ c d e u b) :
    Corner U A l σ (unit64 z) (unit64 w) (unit64 x₀) (unit64 x₁)
      (unit64 c) (unit64 d) (unit64 e) u b := by
  simp only [Ker.corner,decide_eq_true_eq] at hc
  have hq := (Int.cast_le (R := ℚ)).mpr hc
  simp only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat,
    H.val_ok G,H.slope_ok G,H.tan_ok G,unit_product,unit_minus hz,unit_num,one_mul] at hq
  push_cast at hq
  have hw' : 0 < (w : ℚ) := by positivity
  have eq : ((u : ℚ) + unit64 z*b - unit64 x₀) / unit64 w =
      (64*u + (z : ℚ)*b - x₀) / w := by
    unfold unit64
    field_simp
  unfold Corner Cb up
  rw [eq]
  apply le_of_mul_le_mul_right _ hw'
  rw [add_mul,add_mul,add_mul,interp_scale hw']
  unfold unit64 at *
  linear_combination (1/4096)*hq

set_option maxHeartbeats 800000 in
theorem t4_ok (hl : L ≤ u) (hr : u ≤ R) (hb : m ≤ b) (hn : b ≤ n) (hc : k.t4 L R m n z) :
    Win U A u b := by
  simp only [Ker.t4,Bool.and_eq_true,Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨hz,h00⟩,h10⟩,h01⟩,h11⟩ := hc
  let x₀ := 64*L+z*m
  let x₁ := 64*R+z*n
  let w := max 1 (x₁-x₀)
  have hw : 0 < w := by unfold w; omega
  have hw' : unit64 w = unit64 x₁ - unit64 x₀ ∨ unit64 x₁ = unit64 x₀ := by
    have hxx : x₀ ≤ x₁ := add_le_add (Nat.mul_le_mul_left _ (hl.trans hr))
      (Nat.mul_le_mul_left _ (hb.trans hn))
    rcases hxx.eq_or_lt with h | h
    · right; rw [h]
    · left
      unfold w unit64
      rw [max_eq_right (by omega),Nat.cast_sub hxx]
      ring
  have h₀ := H.corner_ok G hw hz h00
  have h₁ := H.corner_ok G hw hz h10
  have h₂ := H.corner_ok G hw hz h01
  have h₃ := H.corner_ok G hw hz h11
  simp only [x₀,x₁,unit_add,unit_product,unit_num,one_mul] at hw' h₀ h₁ h₂ h₃
  apply test4 G.toProps (L:=L) (R:=R) (m:=m) (n:=n)
    (by positivity) (by exact_mod_cast hl) (by exact_mod_cast hr) (by positivity)
    (by exact_mod_cast hb) (by exact_mod_cast hn)
    (unit_nonneg z) (unit_le hz) _ _ _ (show 0 < unit64 w by unfold unit64; positivity)
    hw' h₀ h₁ h₂ h₃ <;> unfold unit64 <;> positivity

end Correct
end Myers.Rect

/-! Threshold tests for the origin and tail. -/
namespace Myers.Rect

def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && allN f n

theorem allN_ok {f : ℕ → Bool} {n : ℕ} (hs : allN f n) (i : ℕ) (hi : i < n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allN,Bool.and_eq_true] at hs
    by_cases h : i = n
    · subst i; exact hs.1
    exact ih hs.2 (by omega)

def Ker.small (k : Ker) (i₀ : ℕ) : Bool :=
  Nat.ble (2*i₀) k.h && allN (fun p =>
    let i := p+1
    let r := k.rAt i
    Nat.ble (2*r) (k.rAt (k.h-i+1)) &&
      Nat.ble (2*r*(if k.o then (k.h+1-2*i)*r+2*k.cAt i else r)) (k.iAt i)) i₀

def Ker.tail (k : Ker) (j : ℕ) : Bool :=
  Nat.ble 1 j && Nat.ble j k.h &&
  Nat.ble (k.qAt (k.h-1)) (delta false k.W k.r k.h) &&
  allN (fun p =>
    let i := j+p
    let q := k.qAt i
    Nat.ble (5*k.rAt (k.h-i)*q + 2*(k.iAt i+k.rAt i*q)) (2*k.iAt (k.h+1))) (k.h-j)

namespace Correct
variable {k : Ker} {o : Bool} {s h : ℕ} (H : Correct k o s h)
include H

theorem small_ok {i₀ : ℕ} (hc : k.small i₀) : Small o s h i₀ := by
  simp only [Ker.small,H.height,H.parity,Bool.and_eq_true,Nat.ble_eq] at hc
  refine ⟨hc.1,?_⟩
  rintro (_|i) hi hi₀
  · omega
  have he := allN_ok hc.2 i (by omega)
  rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at he
  have ha := hc.1
  rw [Ker.rAt,Ker.rAt,Ker.cAt,Ker.iAt,H.r _ (by omega),H.r _ (by omega),H.c _ (by omega),
    H.area _ (by omega)] at he
  exact he

theorem tail_ok {j : ℕ} (hc : k.tail j) : Tail o s h j := by
  simp only [Ker.tail,H.height,Bool.and_eq_true,Nat.ble_eq] at hc
  rcases hc with ⟨⟨⟨hj,hj'⟩,hfirst⟩,hall⟩
  rw [H.q_ok,Q,ite_eq_left (by omega),show h-(h-1)=1 by omega,delta_eq false H.r h le_rfl] at hfirst
  refine ⟨hj,hj',hfirst,?_⟩
  intro i hi hi'
  have he := allN_ok hall (i-j) (by omega)
  rw [Nat.add_sub_of_le hi,Nat.ble_eq,Ker.rAt,Ker.rAt,Ker.iAt,Ker.iAt,H.r _ (by omega),
    H.r _ (by omega),H.q_ok,H.area _ (by omega),H.area _ le_rfl] at he
  exact he
end Correct
end Myers.Rect

/-! Verification of the middle region by structural induction on the tree. -/
namespace Myers.Rect

inductive Tree where
  | e
  | a
  | b
  | c (z : ℕ)
  | d (z : ℕ)
  | u (left right : Tree)
  | v (left right : Tree)

/-- Split lattice boxes only after dropping points which do not need testing.
In particular, a radius of zero makes the box empty even when L = 0. -/
def run (k : Ker) (start : ℕ) (t : Tree) (L₀ R₀ m₀ n₀ : ℕ) : Bool :=
  let L := max L₀ (start - n₀)
  let m := max m₀ (start - R₀)
  let r := k.radius (64*m)
  let R := min R₀ (r-1)
  let n := min n₀ (k.radius (64*L) - 1)
  match t with
  | .e => Nat.ble r L || Nat.blt R L || Nat.blt n m
  | .a => k.t1 L R n
  | .b => k.t2 m n (max start (L+m)) (R+n)
  | .c z => k.t3 L R m n z
  | .d z => k.t4 L R m n z
  | .u left right => run k start left L ((L+R)/2) m n && run k start right ((L+R)/2+1) R m n
  | .v left right => run k start left L R m ((m+n)/2) && run k start right L R ((m+n)/2+1) n

namespace Correct
variable {k : Ker} {o : Bool} {s h : ℕ} {U : ℚ → ℚ} {A Z : ℚ → ℚ → ℚ} {l : ℚ → ℚ}
  {σ : ℚ → ℚ → ℚ} {T : ℚ → ℚ} (H : Correct k o s h) (G : Formula o s h U A Z l σ T)
include H G

theorem lt_rad {x y a : ℕ} (hy : a ≤ y) (hx : (x : ℚ) < T y) : x < k.radius (64*a) := by
  suffices (x : ℚ) < k.radius (64*a) by exact_mod_cast this
  rw [H.radius_ok G,unit_mul]
  exact hx.trans_le (G.T_anti _ _ (by positivity) (by exact_mod_cast hy))

set_option maxHeartbeats 1200000 in
theorem run_ok {start u b : ℕ} (ha : start ≤ u+b) (hu : (u : ℚ) < T b) (hb : (b : ℚ) < T u)
    (t : Tree) (L₀ R₀ m₀ n₀ : ℕ) (hl₀ : L₀ ≤ u) (hr₀ : u ≤ R₀) (hm₀ : 1 ≤ m₀)
    (hb₀ : m₀ ≤ b) (hn₀ : b ≤ n₀) (hc : run k start t L₀ R₀ m₀ n₀) : Win U A u b := by
  induction t generalizing L₀ R₀ m₀ n₀ <;>
    rw [run] at hc <;>
    have hl : max L₀ (start - n₀) ≤ u := by omega
  all_goals
    have hm : m₀ ≤ max m₀ (start-R₀) := le_max_left _ _
    have hmb : max m₀ (start - R₀) ≤ b := by omega
    have h1 := H.lt_rad G hmb hu
    have h2 := H.lt_rad G hl hb
    have hr : u ≤ min R₀ (k.radius (64*max m₀ (start-R₀))-1) := by omega
    have hn : b ≤ min n₀ (k.radius (64*max L₀ (start-n₀))-1) := by omega
    dsimp only at hc
  case e =>
    simp only [Bool.or_eq_true,Nat.ble_eq,Nat.blt_eq] at hc
    omega
  case a => exact H.t1_ok G hl hr (by omega) hn hc
  case b => exact H.t2_ok G (max_le ha (Nat.add_le_add hl hmb)) hr (by omega) hmb hn hc
  case c => exact H.t3_ok G hl hr hmb hn hc
  case d => exact H.t4_ok G hl hr hmb hn hc
  case u left right ih₁ ih₂ =>
    rw [Bool.and_eq_true] at hc
    obtain ⟨ha,hb⟩ := hc
    by_cases he : u ≤ (max L₀ (start-n₀) + min R₀ (k.radius (64*max m₀ (start-R₀))-1))/2
    · exact ih₁ _ _ _ _ hl he (hm₀.trans hm) hmb hn ha
    · exact ih₂ _ _ _ _ (by omega) hr (hm₀.trans hm) hmb hn hb
  case v left right ih₁ ih₂ =>
    rw [Bool.and_eq_true] at hc
    obtain ⟨ha,hb⟩ := hc
    by_cases he : b ≤ (max m₀ (start-R₀) + min n₀ (k.radius (64*max L₀ (start-n₀))-1))/2
    · exact ih₁ _ _ _ _ hl hr (hm₀.trans hm) hmb he ha
    · exact ih₂ _ _ _ _ hl hr (by omega) (by omega) hn hb
end Correct
end Myers.Rect

/-! A single kernel certificate. -/
namespace Myers.Rect

structure Cert where
  W : ℕ
  i₀ : ℕ
  j : ℕ
  tree : Tree

def check (k : Ker) (c : Cert) : Bool :=
  let x := k.rAt (c.j-1)
  k.small c.i₀ && k.tail c.j &&
    run k (k.rAt c.i₀) c.tree 0 (x-1) 1 (x + k.radius (64*x) - 1)

def ok (o : Bool) (s h : ℕ) (c : Cert) : Bool :=
  match mk o s h c.W with
  | none => false
  | some k => check k c

theorem sound {o : Bool} {s h : ℕ} {U : ℚ → ℚ} {A Z : ℚ → ℚ → ℚ} {l : ℚ → ℚ}
    {σ : ℚ → ℚ → ℚ} {T : ℚ → ℚ} (G : Formula o s h U A Z l σ T)
    {c : Cert} (hc : ok o s h c) : Covered o s h U A T := by
  unfold ok at hc
  split at hc
  · contradiction
  rename_i k hk
  have H := mk_ok hk
  simp only [check,Bool.and_eq_true] at hc
  have h₀ := H.small_ok hc.1.1
  have h₁ := H.tail_ok hc.1.2
  refine ⟨_,_,h₀,h₁,?_⟩
  intro u b ha hu hb hb' hx hy
  have hr₀ : k.rAt c.i₀ = R s c.i₀ := H.r _ (by have := h₀.1; omega)
  have hr₁ : k.rAt (c.j-1) = R s (c.j-1) := H.r _ (by have := h₁.2.1; omega)
  have ht := H.radius_ok G (64*k.rAt (c.j-1))
  rw [unit_mul,hr₁] at ht
  rw [← ht] at hb'
  have hb'' : b < R s (c.j-1) + k.radius (64*R s (c.j-1)) := by exact_mod_cast hb'
  have hc' := hc.2
  rw [hr₀,hr₁] at hc'
  exact H.run_ok G ha hx hy _ _ _ _ _ (Nat.zero_le _) (by omega) le_rfl hb (by omega) hc'

end Myers.Rect

/-! Composition of consecutive runs into the full finite parameter range. -/
namespace Myers.Rect

def Valid (o : Bool) (s h : ℕ) : Prop :=
  ∀ {U : ℚ → ℚ} {A Z : ℚ → ℚ → ℚ} {l : ℚ → ℚ} {σ : ℚ → ℚ → ℚ} {T : ℚ → ℚ},
    Formula o s h U A Z l σ T → Covered o s h U A T

def Row (o : Bool) (s a b : ℕ) : Prop := ∀ h, a ≤ h → h < b → Valid o s h

def Rows (o : Bool) (s t : ℕ) : Prop := ∀ r, s ≤ r → r < t → Row o r (lo o r) (hi o r)

def scan (o : Bool) (s b : ℕ) : ℕ → List Cert → Bool
  | a, [] => Nat.ble b a
  | a, c::cs => ok o s a c && scan o s b (a+1) cs

variable {o : Bool} {s t a b c : ℕ}

theorem Row.scan_ok (cs : List Cert) (hs : scan o s b a cs) : Row o s a b := by
  induction cs generalizing a with
  | nil =>
    rw [scan,Nat.ble_eq] at hs
    intro h h₀ h₁
    omega
  | cons x xs ih =>
    rw [scan,Bool.and_eq_true] at hs
    intro h h₀ h₁
    rcases h₀.eq_or_lt with rfl|h₀
    · intro _ _ _ _ _ _ H
      exact sound H hs.1
    exact ih hs.2 _ h₀ h₁

theorem Row.append (h₁ : Row o s a b) (h₂ : Row o s b c) : Row o s a c := by
  intro h hl hr
  rcases lt_or_ge h b with e|e
  · exact h₁ h hl e
  exact h₂ h e hr

theorem Rows.one (hs : Row o s (lo o s) (hi o s)) : Rows o s (s+1) := by
  intro r hr hr'
  obtain rfl : s = r := by omega
  exact hs

theorem Rows.append (h₁ : Rows o a b) (h₂ : Rows o b c) : Rows o a c := by
  intro h hl hr
  rcases lt_or_ge h b with e|e
  · exact h₁ h hl e
  exact h₂ h e hr

theorem Rows.done (hs : Rows o 2 384) (hr : FiniteRange o s t) : Valid o s t := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := window hr
  exact hs _ h₀ h₁ _ h₂ h₃
end Myers.Rect
