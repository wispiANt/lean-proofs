module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section
noncomputable section
namespace Valtr

abbrev Pt := ℝ × ℝ

def length2 (x y : ℝ) := Real.sqrt (x^2 + y^2)

def gap (p q : Pt) := length2 (p.1 - q.1) (p.2 - q.2)

/-- Canonical affine equations y = a x + b or x = b. -/
inductive Line where
  | graph (a b : ℝ)
  | vertical (b : ℝ)

def Line.onLine (p : Pt) : Line → Prop
  | .graph a b => p.2 = a * p.1 + b
  | .vertical b => p.1 = b

def Line.distance (p : Pt) : Line → ℝ
  | .graph a b => |p.2 - a * p.1 - b| / length2 1 a
  | .vertical b => |p.1 - b|

def Line.dir : Line → Pt
  | .graph a _ => (1,a)
  | .vertical _ => (0,1)

/-- Principal arcsine of the absolute normalized determinant, in [0, π/2]. -/
def acute (u v : Pt) :=
  Real.arcsin (|u.1*v.2 - v.1*u.2| / (length2 u.1 u.2 * length2 v.1 v.2))

def apart (n : ℕ) (P : Finset Pt) (L M : Line) : Prop :=
  1 / (n : ℝ) ≤ acute L.dir M.dir ∨
  ¬ ∃ p ∈ convexHull ℝ (P : Set Pt),
    L.distance p ≤ 1 / Real.sqrt n ∧ M.distance p ≤ 1 / Real.sqrt n

def dense (D : ℝ) (n : ℕ) (P : Finset Pt) : Prop :=
  P.card = n ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    1 ≤ gap p q ∧ gap p q ≤ D * Real.sqrt n

def family (c : ℝ) (n : ℕ) (P : Finset Pt) (F : Finset Line) : Prop :=
  c * (n : ℝ)^2 ≤ F.card ∧ ∀ L ∈ F, ∀ M ∈ F, L ≠ M → apart n P L M

open Finset

/-- At t = √n these translated coordinates are n times the normalized ones.
The hull then has horizontal range in [0,Dn] and a closed tube has radius one. -/
def X (t x : ℝ) (p : Pt) := t * (p.1 - x)
def Y (t y : ℝ) (p : Pt) := t * (p.2 - y)

def actual (t x y a b : ℝ) := Line.graph a (y - a*x + b/t)

lemma incidence {t x y a b : ℝ} {p : Pt} (ht : 0 < t)
    (h : Y t y p = a * X t x p + b) : (actual t x y a b).onLine p := by
  change p.2 = a*p.1 + (y - a*x + b/t)
  unfold X Y at h
  field_simp
  linarith

lemma dir_bound {a : ℝ} (ha : |a| ≤ 3/2) :
    0 < length2 1 a ∧ length2 1 a ≤ 2 := by
  unfold length2
  exact ⟨by positivity, Real.sqrt_le_iff.mpr ⟨by norm_num, by
    nlinarith [sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2]⟩⟩

/-- Absolute determinant removes the orientation ambiguity, including at the angle cut. -/
lemma angle_bound {t x y a b u v : ℝ} {n : ℕ} (hn : 2 ≤ (n : ℝ))
    (ha : |a| ≤ 3/2) (hu : |u| ≤ 3/2)
    (h : acute (actual t x y a b).dir (actual t x y u v).dir < 1 / n) :
    |a-u| * n ≤ 4 := by
  have hp : 0 < (n : ℝ) := by linarith
  have hi : 1/(n : ℝ) ∈ Set.Ico (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · linarith [Real.two_le_pi, show 0 < 1/(n:ℝ) by positivity]
    · rw [div_lt_iff₀ hp]
      nlinarith [Real.two_le_pi]
  simp only [acute, actual, Line.dir, one_mul, abs_sub_comm u a] at h
  have e := (Real.arcsin_le_iff_le_sin' hi).mp h.le
  obtain ⟨pa,qa⟩ := dir_bound ha
  obtain ⟨pu,qu⟩ := dir_bound hu
  have g := (div_le_div_iff₀ (mul_pos pa pu) hp).mp
    (e.trans (Real.sin_le (by positivity)))
  nlinarith

lemma residual {t x y a b : ℝ} {p : Pt} (ht : 0 < t) (ha : |a| ≤ 3/2)
    (h : (actual t x y a b).distance p ≤ 1/t) :
    |Y t y p - a * X t x p - b| ≤ 2 := by
  obtain ⟨pa,qa⟩ := dir_bound ha
  simp only [actual, Line.distance] at h
  have g := (div_le_div_iff₀ pa ht).mp h
  rw [show Y t y p - a * X t x p - b =
      (p.2 - a*p.1 - (y - a*x + b/t))*t by
        unfold X Y
        field_simp
        ring, abs_mul, abs_of_pos ht]
  linarith

lemma hull_bound {P : Finset Pt} {t x R : ℝ} (box : ∀ p ∈ P, X t x p ∈ Set.Icc 0 R)
    {p : Pt} (hp : p ∈ convexHull ℝ (P : Set Pt)) : X t x p ∈ Set.Icc 0 R := by
  apply convexHull_min (t := {q | X t x q ∈ Set.Icc 0 R}) (fun q hq => box q hq) _ hp
  intro q hq r hr a b ha hb hab
  change X t x (a • q + b • r) ∈ Set.Icc 0 R
  rw [show X t x (a • q + b • r) = a * X t x q + b * X t x r by
    simp only [X, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination t*x*hab]
  exact convex_Icc _ _ hq hr ha hb hab

lemma intercept_bound {t x y a b u v D N : ℝ} {p : Pt}
    (hX : X t x p ∈ Set.Icc 0 (D*N)) (hd : |a-u| * N ≤ 4)
    (h : |Y t y p - a * X t x p - b| ≤ 2)
    (k : |Y t y p - u * X t x p - v| ≤ 2) (hD : 0 ≤ D) :
    |b-v| ≤ 4+4*D := by
  have e : |(a-u)*X t x p| ≤ 4*D := by
    rw [abs_mul, abs_of_nonneg hX.1]
    nlinarith [mul_le_mul_of_nonneg_left hX.2 (abs_nonneg (a-u)),
      mul_le_mul_of_nonneg_right hd hD]
  rw [abs_le] at h k e ⊢
  constructor <;> linarith

lemma actual_injective {t x y a b u v : ℝ} (ht : 0 < t)
    (h : actual t x y a b = actual t x y u v) : a = u ∧ b = v := by
  simp only [actual, Line.graph.injEq] at h
  obtain ⟨rfl,e⟩ := h
  exact ⟨rfl, (div_left_inj₀ ht.ne').mp (add_left_cancel e)⟩

abbrev Slot := ℕ × ℤ

def Fits (N D H A B : ℝ) (s : Slot) (a b : ℝ) : Prop :=
  |a| ≤ 3/2 ∧ |a*N - s.1| ≤ A ∧ |b - s.2*H| ≤ B ∧ B = H+D*A

lemma slot_bounds {N D H A B a b u v : ℝ} {s z : Slot}
    (hs : Fits N D H A B s a b) (hz : Fits N D H A B z u v)
    (hn : 0 ≤ N) (hh : 0 < H)
    (h : |a-u| * N ≤ 4) (k : |b-v| ≤ 4+4*D) :
    |(s.1:ℝ)-z.1| ≤ 2*A+4 ∧ |(s.2:ℝ)-z.2| ≤ (2*B+4+4*D)/H := by
  rw [← abs_of_nonneg hn, ← abs_mul, abs_le] at h
  rw [abs_le, le_div_iff₀ hh, ← abs_of_pos hh, ← abs_mul, abs_le]
  obtain ⟨_,f,g,_⟩ := hs
  obtain ⟨_,i,j,_⟩ := hz
  rw [abs_le] at f g i j k
  constructor
  · constructor <;> linarith
  · constructor <;> linarith


lemma same_mod {i j m : ℤ} (e : i%m = j%m) (h : |(i:ℝ)-j| < m) : i = j := by
  have d : m ∣ i-j := Int.ModEq.dvd (show j ≡ i [ZMOD m] from e.symm)
  have l : |i-j| < m := by exact_mod_cast h
  have g : (i-j).natAbs < m.natAbs := by rw [abs_lt] at l; omega
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d g)

def color (J Q : ℤ) (s : Slot) := ((s.1:ℤ)%J, s.2%Q)

/-- Keep one residue class using a real lower bound to avoid rounding losses. -/
lemma thin (G : Finset Slot) {J Q : ℤ} (hj : 0 < J) (hq : 0 < Q) :
    ∃ S ⊆ G, (G.card:ℝ) / (J*Q:ℝ) ≤ S.card ∧
      ∀ s ∈ S, ∀ z ∈ S, color J Q s = color J Q z := by
  let T := Ico 0 J ×ˢ Ico 0 Q
  have ht : T.Nonempty := ⟨(0,0), by simp [T,hj,hq]⟩
  have hm : ∀ s ∈ G, color J Q s ∈ T := by
    intro s _
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ hj.ne',Int.emod_lt_of_pos _ hj⟩,
      mem_Ico.mpr ⟨Int.emod_nonneg _ hq.ne',Int.emod_lt_of_pos _ hq⟩⟩
  have hc : (T.card : ℝ) = J*Q := by
    simp [T,Int.card_Ico]
    exact_mod_cast congrArg₂ (· * ·) (Int.toNat_of_nonneg hj.le) (Int.toNat_of_nonneg hq.le)
  have hb : T.card • ((G.card:ℝ) / (J*Q:ℝ)) ≤ G.card := by
    rw [nsmul_eq_mul,hc,mul_div_cancel₀ _ (by positivity)]
  obtain ⟨w,_,hw⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hm ht hb
  exact ⟨_,filter_subset _ _,hw,fun _ hs _ hz =>
    (mem_filter.mp hs).2.trans (mem_filter.mp hz).2.symm⟩

/-- Both equality and a close encounter force both indices into the same short
intervals. Congruence then identifies the two slots. -/
lemma separated {n : ℕ} {P : Finset Pt} {x y D H A B a b u v : ℝ} {s z : Slot}
    {J Q : ℤ} (hn : 2 ≤ (n:ℝ)) (hD : 0 ≤ D) (hh : 0 < H)
    (hj : 2*A+4 < J) (hq : (2*B+4+4*D)/H < Q)
    (box : ∀ p ∈ P, X (Real.sqrt n) x p ∈ Set.Icc 0 (D*n))
    (hs : Fits n D H A B s a b) (hz : Fits n D H A B z u v)
    (hc : color J Q s = color J Q z) (hne : s ≠ z) :
    let L := actual (Real.sqrt n) x y a b
    let M := actual (Real.sqrt n) x y u v
    L ≠ M ∧ apart n P L M := by
  have pn : 0 < (n:ℝ) := by linarith
  have ht := Real.sqrt_pos.mpr pn
  have bad (h : |a-u| * n ≤ 4) (k : |b-v| ≤ 4+4*D) : False := by
    obtain ⟨e,f⟩ := slot_bounds hs hz pn.le hh h k
    apply hne
    apply Prod.ext
    · apply Int.ofNat_inj.mp
      apply same_mod (congrArg Prod.fst hc)
      simpa using e.trans_lt hj
    · exact same_mod (congrArg Prod.snd hc) (f.trans_lt hq)
  constructor
  · intro eq
    obtain ⟨rfl,rfl⟩ := actual_injective ht eq
    exact bad (by simp) (by rw [sub_self,abs_zero]; positivity)
  · unfold apart
    refine or_iff_not_imp_left.mpr fun h => ?_
    rintro ⟨p,hp,l,m⟩
    have g := angle_bound hn hs.1 hz.1 (lt_of_not_ge h)
    exact bad g (intercept_bound (hull_bound box hp) g (residual ht hs.1 l)
      (residual ht hz.1 m) hD)

end Valtr
