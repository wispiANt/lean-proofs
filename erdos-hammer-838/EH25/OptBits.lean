module

public import EH25.OptLog

/-! A rational power test for entropy. Below records an O(1/n) one-sided
error with a constant independent of n. -/

@[expose] public section
namespace EH25.Opt.Log
open Erdos838.Core

abbrev Seq := Nat → Rat
def Below (f g : Seq) := ∃ C : Rat, ∀ n : Nat, 0 < n → (n:Rat)*(f n - g n) ≤ C
def Same (f g : Seq) := Below f g ∧ Below g f

variable {f g h k : Seq}

theorem below (a : ∀ n : Nat, 0 < n → f n ≤ g n) : Below f g := by
  refine ⟨0,fun n hn => ?_⟩
  have := Rat.mul_le_mul_of_nonneg_left (a n hn) (Rat.natCast_nonneg (a:=n))
  grind

theorem Below.trans (a : Below f g) (b : Below g h) : Below f h := by
  obtain ⟨C,u⟩ := a
  obtain ⟨D,v⟩ := b
  refine ⟨C+D,fun n hn => ?_⟩
  specialize u n hn
  specialize v n hn
  grind

theorem Below.add (a : Below f g) (b : Below h k) :
    Below (fun n => f n + h n) (fun n => g n + k n) := by
  obtain ⟨C,u⟩ := a
  obtain ⟨D,v⟩ := b
  refine ⟨C+D,fun n hn => ?_⟩
  specialize u n hn
  specialize v n hn
  grind

theorem Below.scale (a : Below f g) {x : Rat} (hx : 0 ≤ x) :
    Below (fun n => x * f n) (fun n => x * g n) := by
  obtain ⟨C,u⟩ := a
  refine ⟨x*C,fun n hn => ?_⟩
  have := Rat.mul_le_mul_of_nonneg_left (u n hn) hx
  grind

theorem Same.refl (f : Seq) : Same f f :=
  let h : Below f f := below (fun _ _ => Rat.le_refl)
  ⟨h,h⟩

theorem Same.trans (a : Same f g) (b : Same g h) : Same f h :=
  ⟨a.1.trans b.1,b.2.trans a.2⟩

theorem Same.add (a : Same f g) (b : Same h k) :
    Same (fun n => f n + h n) (fun n => g n + k n) :=
  ⟨a.1.add b.1,a.2.add b.2⟩

theorem Same.scale (a : Same f g) (x : Rat) (hx : 0 ≤ x) :
    Same (fun n => x*f n) (fun n => x*g n) :=
  ⟨a.1.scale hx,a.2.scale hx⟩

theorem huge (e C : Rat) (he : 0 < e) (N : Nat) :
    ∃ n : Nat, N ≤ n ∧ 0 < n ∧ C < (n:Rat)*e := by
  let n := (C/e).floor.toNat + N + 1
  refine ⟨n,by unfold n; omega,by unfold n; omega,(Rat.div_lt_iff he).mp ?_⟩
  have hf := Rat.lt_floor_add_one (C/e)
  have hg := Rat.intCast_le_intCast.mpr (show (C/e).floor + 1 ≤ (n:Int) by unfold n; omega)
  rw [Rat.intCast_natCast] at hg
  grind

theorem Below.eventual (a : Below f g) {e : Rat} (he : 0 < e) :
    ∃ N : Nat, ∀ n ≥ N, f n ≤ g n + e := by
  obtain ⟨C,u⟩ := a
  obtain ⟨N,_,hN,hC⟩ := huge e C he 0
  refine ⟨N,fun n hn => ?_⟩
  have t := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hn) (Rat.le_of_lt he)
  have hp : 0 < n := by omega
  specialize u n hp
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr hp)
  grind

theorem Below.limit (a : Below f g) (N : Nat) (d : Rat) (h : ∀ n ≥ N, d ≤ f n - g n) :
    d ≤ 0 := by
  apply Classical.byContradiction
  intro hn
  have hd := Rat.not_le.mp hn
  obtain ⟨C,u⟩ := a
  obtain ⟨n,hN,hp,hC⟩ := huge d C hd N
  have t := Rat.mul_le_mul_of_nonneg_left (h n hN) (Rat.natCast_nonneg (a:=n))
  specialize u n hp
  grind

theorem product_same {x y : Rat} (hx : 0 < x) (hu : x ≤ 1) (hy : 0 < y) (hv : y ≤ 1) :
    Same (series (x*y)) (fun n => series x n + series y n) := by
  have hp := Rat.mul_pos (Rat.mul_pos hx hy) hy
  have he := Rat.div_mul_cancel (a:=2) (Rat.ne_of_gt hp)
  constructor <;> refine ⟨2/(x*y*y),fun n hn => ?_⟩ <;>
    apply Rat.le_of_mul_le_mul_right _ hp <;> rw [he] <;>
    have := product n hn x y hx hu hy hv <;> grind

theorem power_unit (x : Rat) (hx : 0 ≤ x) (hu : x ≤ 1) (p : Nat) : x^p ≤ 1 := by
  induction p with
  | zero => rw [Rat.pow_zero]; exact Rat.le_refl
  | succ p ih =>
    have := Rat.mul_le_mul_of_nonneg_right ih hx
    rw [Rat.pow_succ]
    grind

theorem series_one : series 1 = (fun _ => 0) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [series, Rat.pow_succ, ih, Rat.div_def]
    grind

theorem power_same {x : Rat} (hx : 0 < x) (hu : x ≤ 1) (p : Nat) :
    Same (series (x^p)) (fun n => (p:Rat)*series x n) := by
  induction p with
  | zero =>
    simp only [Rat.pow_zero,series_one,Rat.natCast_ofNat,Rat.zero_mul]
    exact Same.refl _
  | succ p ih =>
    have e := product_same (Rat.pow_pos (n:=p) hx) (power_unit x (Rat.le_of_lt hx) hu p) hx hu
    rw [Rat.pow_succ]
    have t : (fun n => ((p+1 : Nat):Rat)*series x n) =
        (fun n => (p:Rat)*series x n+series x n) := by
      funext n
      rw [Rat.natCast_add,Rat.natCast_ofNat]
      grind
    rw [t]
    exact e.trans (ih.add (Same.refl _))

theorem order {x y : Rat} (hx : 0 ≤ x) (hy : y ≤ 1) (h : x ≤ y) :
    Below (series y) (series x) :=
  below (fun n _ => (series_change x y hx hy h n).1)

theorem power_order {x y : Rat} (hx : 0 < x) (hu : x ≤ 1) (hy : 0 < y) (hv : y ≤ 1)
    {p q : Nat} (h : x^p ≤ y^q) :
    Below (fun n => (q:Rat)*series y n) (fun n => (p:Rat)*series x n) :=
  (power_same hy hv q).2.trans
    ((order (Rat.pow_nonneg (Rat.le_of_lt hx)) (power_unit y (Rat.le_of_lt hy) hv q) h).trans
      (power_same hx hu p).1)

theorem norm_limit (a : Below f g) (N : Nat) (d : Rat)
    (h : ∀ n ≥ N, d*norm n ≤ f n - g n) : d ≤ 0 := by
  apply Classical.byContradiction
  intro hn
  have hd := Rat.not_le.mp hn
  have t := a.limit (N+1) (d/2) (by
    intro n hN
    have e := Rat.mul_le_mul_of_nonneg_left (norm_twice n (by omega)) (Rat.le_of_lt hd)
    have j := h n (by omega)
    have := Rat.div_mul_cancel (a:=d) (b:=2) (by decide)
    grind)
  have := Rat.div_mul_cancel (a:=d) (b:=2) (by decide)
  grind

/-- f represents w log₂(1/x), in units fixed by the half-probability event. -/
structure Reads (x w : Rat) (f : Seq) : Prop where
  lo : 0 < x
  hi : x ≤ 1
  weight : 0 ≤ w
  relation : Same (fun n => w * series x n) (fun n => f n * norm n)

theorem Reads.test {x w : Rat} (a : Reads x w f) (p q N : Nat)
    (l r : Rat) (bounds : ∀ n ≥ N, l ≤ f n ∧ f n ≤ r) :
    (x^p ≤ (1/2 : Rat)^q → (q:Rat)*w ≤ p*r) ∧
    ((1/2 : Rat)^q ≤ x^p → (p:Rat)*l ≤ q*w) := by
  have hp := Rat.natCast_nonneg (a:=p)
  have ha : (0:Rat) < 1/2 := by decide +kernel
  have hb : (1/2:Rat) ≤ 1 := by decide +kernel
  have e := a.relation.scale (p:Rat) hp
  have u : (fun n => (p:Rat)*(w*series x n)) = (fun n => w*(p*series x n)) := by
    funext n
    grind
  rw [u] at e
  constructor
  · intro h
    have v := ((power_order a.lo a.hi ha hb h).scale a.weight).trans e.1
    have t := norm_limit v N ((q:Rat)*w - p*r) (by
      intro n hn
      by_cases hz : n = 0
      · subst n
        simp [norm,series]; decide +kernel
      have l' := Rat.mul_le_mul_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_left (bounds n hn).2 hp) (Rat.le_of_lt (norm_pos n (by omega)))
      change _ ≤ w * (q*norm n) - p * (f n*norm n)
      grind)
    grind
  · intro h
    have v := e.2.trans ((power_order ha hb a.lo a.hi h).scale a.weight)
    have t := norm_limit v N ((p:Rat)*l - q*w) (by
      intro n hn
      by_cases hz : n = 0
      · subst n
        simp [norm,series]; decide +kernel
      have l' := Rat.mul_le_mul_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_left (bounds n hn).1 hp) (Rat.le_of_lt (norm_pos n (by omega)))
      change _ ≤ p * (f n*norm n) - w * (q*norm n)
      grind)
    grind

theorem reads_atom {x : Rat} (hx : 0 < x) (hu : x ≤ 1) :
    Reads x x (fun n => atom n x) := by
  refine ⟨hx,hu,Rat.le_of_lt hx,?_,?_⟩
  · exact below (fun n hn => by rw [atom_mul n hn]; exact Rat.le_refl)
  · exact below (fun n hn => by rw [atom_mul n hn]; exact Rat.le_refl)

/-- Exact power tests for x log₂(1/x), with the same uniform error used by
the grid evaluator. At x = 0 the evaluator is identically zero. -/
theorem binary {x : Rat} (hx : 0 < x) (hu : x ≤ 1) (p q n : Nat) (hn : 0 < n) :
    (x^p ≤ (1/2 : Rat)^q → (q:Rat)*x ≤ p*(atom n x + radius n)) ∧
    ((1/2 : Rat)^q ≤ x^p → (p:Rat)*(atom n x - radius n) ≤ q*x) := by
  apply (reads_atom hx hu).test p q n
  intro m hm
  have := atom_cauchy hn hm x (Rat.le_of_lt hx) hu
  grind

end EH25.Opt.Log
