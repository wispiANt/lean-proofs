module
public import Valtr

@[expose] public section
noncomputable section
namespace Valtr
open Finset

/-- A sweep keeps the original points as keys throughout, including in the hull. -/
structure Sweep where
  n : ℕ
  P : Finset Pt
  D : ℝ
  H : ℝ
  x : ℝ
  y : ℝ
  hn : 2 ≤ (n:ℝ)
  hD : 1 ≤ D
  hh : 1 ≤ H
  big : 2*H ≤ Real.sqrt n
  hd : dense D n P
  bx : ∀ p ∈ P, X (Real.sqrt n) x p ∈ Set.Icc 0 (D*n)
  by' : ∀ p ∈ P, Y (Real.sqrt n) y p ∈ Set.Icc 0 (D*n)

lemma coord (p q : Pt) :
    |p.1-q.1| ≤ gap p q ∧ |p.2-q.2| ≤ gap p q ∧
      gap p q ≤ |p.1-q.1|+|p.2-q.2| := by
  unfold gap length2
  refine ⟨?_,?_,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  · nlinarith [sq_abs (p.1-q.1),sq_abs (p.2-q.2),
      mul_nonneg (abs_nonneg (p.1-q.1)) (abs_nonneg (p.2-q.2))]

lemma make_sweep {D H : ℝ} {n : ℕ} {P : Finset Pt} (hn : 2 ≤ (n:ℝ))
    (hd : dense D n P) (hD : 1 ≤ D) (hh : 1 ≤ H) (big : 2*H ≤ Real.sqrt n) :
    ∃ w : Sweep, w.n = n ∧ w.P = P ∧ w.D = D ∧ w.H = H := by
  have he : P.Nonempty := card_pos.mp (by rw [hd.1]; exact_mod_cast
    (show (0:ℝ) < n by linarith))
  have box (f : Pt → ℝ) (hf : ∀ p q, |f p-f q| ≤ gap p q) :
      ∃ x, ∀ p ∈ P, Real.sqrt n * (f p - x) ∈ Set.Icc 0 (D*n) := by
    obtain ⟨r,hr,hmin⟩ := P.exists_min_image f he
    refine ⟨f r,fun p hp => ⟨mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (hmin p hp)),?_⟩⟩
    by_cases h : p = r
    · subst p
      rw [sub_self,mul_zero]
      exact mul_nonneg (by linarith) (by positivity)
    have g := (le_abs_self _).trans ((hf p r).trans (hd.2 p hp r hr h).2)
    calc
      _ ≤ Real.sqrt n * (D * Real.sqrt n) := mul_le_mul_of_nonneg_left g (by positivity)
      _ = D*n := by rw [mul_left_comm,← sq,Real.sq_sqrt (by positivity)]
  obtain ⟨x,hx⟩ := box Prod.fst (fun p q => (coord p q).1)
  obtain ⟨y,hy⟩ := box Prod.snd (fun p q => (coord p q).2.1)
  exact ⟨⟨n,P,D,H,x,y,hn,hD,hh,big,hd,hx,hy⟩,rfl,rfl,rfl,rfl⟩

/-- An injective integer parameter in an interval of width R counts at most R+1 objects. -/
lemma int_span {α : Type} {S : Finset α} (f : α → ℤ) (inj : Set.InjOn f S)
    {R : ℝ} (hr : 0 ≤ R) (h : ∀ p ∈ S, ∀ q ∈ S, (f p:ℝ)-f q ≤ R) :
    (S.card:ℝ) ≤ 1+R := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · simp; linarith
  obtain ⟨p,hp,a⟩ := S.exists_max_image f ne
  obtain ⟨q,hq,b⟩ := S.exists_min_image f ne
  have c := card_le_card_of_injOn (t := Icc (f q) (f p)) f
    (fun z hz => mem_Icc.mpr ⟨b z hz,a z hz⟩) inj
  rw [Int.card_Icc] at c
  have e : (S.card:ℤ) ≤ f p + 1 - f q := by have := a q hq; omega
  have k : (S.card:ℝ) ≤ f p + 1 - (f q:ℝ) := by exact_mod_cast e
  linarith [h p hp q hq]

namespace Sweep
variable (w : Sweep)
abbrev t := Real.sqrt w.n
lemma tn : w.t^2 = w.n := Real.sq_sqrt (by positivity)
lemma tp : 0 < w.t := by unfold t; linarith [w.big,w.hh]
lemma np : 0 < (w.n:ℝ) := by linarith [w.hn]
lemma Hp : 0 < w.H := by linarith [w.hh]
lemma Dp : 0 < w.D := by linarith [w.hD]
abbrev xx := X w.t w.x
abbrev yy := Y w.t w.y
def slope (j : ℕ) := (j:ℝ)/w.n
def off (p : Pt) (j : ℕ) := w.yy p - w.slope j * w.xx p
def bin (p : Pt) (j : ℕ) := ⌊w.off p j / w.H⌋
def slots := range w.n ×ˢ Icc ⌊-(w.D*w.n)/w.H⌋ ⌊w.D*w.n/w.H⌋
def row (s : Slot) := w.P.filter fun p => w.bin p s.1 = s.2
def hits (S : Finset Slot) (p q : Pt) := S.filter fun s => p ∈ w.row s ∧ q ∈ w.row s

lemma slope_mem {j : ℕ} (hj : j ∈ range w.n) : w.slope j ∈ Set.Icc 0 1 := by
  unfold slope
  exact ⟨by positivity,(div_le_one w.np).mpr (by exact_mod_cast (mem_range.mp hj).le)⟩

lemma slot_mem {p : Pt} (hp : p ∈ w.P) {j : ℕ} (hj : j ∈ range w.n) :
    (j,w.bin p j) ∈ w.slots := by
  obtain ⟨a,b⟩ := w.slope_mem hj
  obtain ⟨c,d⟩ := w.bx p hp
  obtain ⟨e,f⟩ := w.by' p hp
  refine mem_product.mpr ⟨hj,mem_Icc.mpr ⟨Int.floor_mono
    (div_le_div_of_nonneg_right ?_ w.Hp.le),Int.floor_mono
    (div_le_div_of_nonneg_right ?_ w.Hp.le)⟩⟩
  all_goals
    unfold off xx yy t
    nlinarith

lemma slot_count : (w.slots.card:ℝ) ≤ (2*w.D+2)/w.H * (w.n:ℝ)^2 := by
  let r := w.D*w.n/w.H
  have hr : 0 ≤ r := div_nonneg (mul_nonneg w.Dp.le w.np.le) w.Hp.le
  have h : ((Icc ⌊-r⌋ ⌊r⌋).card:ℝ) ≤ 2*r+2 := by
    apply le_trans (int_span (S := Icc ⌊-r⌋ ⌊r⌋) id (Set.injOn_id _)
      (R := 2*r+1) (by positivity) ?_) (by linarith)
    intro i hi j hj
    have a : (i:ℝ) ≤ ⌊r⌋ := by exact_mod_cast (mem_Icc.mp hi).2
    have b : (⌊-r⌋:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
    simp only [id]
    linarith [Int.floor_le r,Int.lt_floor_add_one (-r)]
  have hn : w.H ≤ (w.n:ℝ) := by
    have g : 2*w.H ≤ w.t := w.big
    nlinarith [w.hh,w.tn]
  unfold slots
  rw [card_product,card_range,Nat.cast_mul,neg_div]
  apply le_trans (mul_le_mul_of_nonneg_left h w.np.le)
  unfold r
  have := w.Hp
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hn w.np.le]

lemma bin_err {s : Slot} {p : Pt} (hp : p ∈ w.row s) :
    0 ≤ w.off p s.1 - s.2*w.H ∧ w.off p s.1 - s.2*w.H < w.H := by
  rw [← (mem_filter.mp hp).2]
  unfold bin
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ w.Hp).mp (Int.floor_le _)),by
    linarith [(div_lt_iff₀ w.Hp).mp (Int.lt_floor_add_one (w.off p s.1 / w.H))]⟩

def exactSlope (p q : Pt) := (w.yy p-w.yy q)/(w.xx p-w.xx q)

/-- A collision forces |ΔX| ≥ t·gap/4 before the slope is used. -/
lemma pair {s : Slot} {p q : Pt} (hs : s ∈ w.slots) (hp : p ∈ w.row s)
    (hq : q ∈ w.row s) (ne : p ≠ q) :
    w.xx p-w.xx q ≠ 0 ∧
    |w.exactSlope p q*w.n - s.1| ≤ 4*w.H*w.t / gap p q := by
  have hg := (w.hd.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 ne).1
  have gp : 0 < gap p q := by linarith
  have hi := w.slope_mem (mem_product.mp hs).1
  have e := w.bin_err hp
  have f := w.bin_err hq
  unfold off at e f
  have k : |(w.yy p-w.yy q)-w.slope s.1*(w.xx p-w.xx q)| ≤ w.H := by
    rw [abs_le]; constructor <;> linarith
  have z := abs_sub_abs_le_abs_sub (w.yy p-w.yy q) (w.slope s.1*(w.xx p-w.xx q))
  rw [abs_mul,abs_of_nonneg hi.1] at z
  have g : w.t*gap p q ≤ |w.xx p-w.xx q|+|w.yy p-w.yy q| := by
    rw [show w.xx p-w.xx q = w.t*(p.1-q.1) by unfold xx X; ring,
        show w.yy p-w.yy q = w.t*(p.2-q.2) by unfold yy Y; ring,
        abs_mul,abs_mul,abs_of_pos w.tp,← mul_add]
    exact mul_le_mul_of_nonneg_left (coord p q).2.2 w.tp.le
  have big : 2*w.H ≤ w.t := w.big
  have dx : w.t*gap p q ≤ 4*|w.xx p-w.xx q| := by
    nlinarith [mul_le_mul_of_nonneg_right hi.2 (abs_nonneg (w.xx p-w.xx q)), w.tp]
  have dp : 0 < |w.xx p-w.xx q| := by linarith [mul_pos w.tp gp]
  have dn := abs_pos.mp dp
  refine ⟨dn,?_⟩
  have m : |w.exactSlope p q - w.slope s.1| * |w.xx p-w.xx q| ≤ w.H := by
    rw [← abs_mul,sub_mul,exactSlope,div_mul_cancel₀ _ dn]
    exact k
  rw [show w.exactSlope p q*w.n - s.1 = (w.exactSlope p q - w.slope s.1)*w.n by
    rw [sub_mul,slope,div_mul_cancel₀ _ w.np.ne'], abs_mul,abs_of_pos w.np,le_div_iff₀ gp]
  apply le_of_mul_le_mul_left _ w.tp
  have u := mul_le_mul_of_nonneg_left dx (abs_nonneg (w.exactSlope p q - w.slope s.1))
  rw [← w.tn]
  nlinarith only [mul_le_mul_of_nonneg_right
    (show |w.exactSlope p q - w.slope s.1| * (w.t*gap p q) ≤ 4*w.H by linarith)
    (sq_nonneg w.t)]

lemma hit_count {S : Finset Slot} (sub : S ⊆ w.slots) {p q : Pt} (hp : p ∈ w.P)
    (hq : q ∈ w.P) (ne : p ≠ q) :
    ((w.hits S p q).card:ℝ) ≤ 1 + 8*w.H*w.t * (1/gap p q) := by
  have gp : 0 < gap p q := lt_of_lt_of_le zero_lt_one (w.hd.2 _ hp _ hq ne).1
  have g (s) (hs : s ∈ w.hits S p q) := by
    obtain ⟨a,b,c⟩ := mem_filter.mp hs
    exact abs_le.mp (w.pair (sub a) b c ne).2
  have tp := w.tp
  have hh := w.Hp
  apply int_span (fun s => (s.1:ℤ)) _ (by positivity)
  · intro s hs z hz
    simp only [Int.cast_natCast]
    rw [← mul_div_assoc, mul_one]
    rw [show 8*w.H*w.t/gap p q = 2*(4*w.H*w.t/gap p q) by ring]
    linarith [g s hs,g z hz]
  · intro s hs z hz eq
    have a : s.1 = z.1 := Int.ofNat_inj.mp eq
    apply Prod.ext a
    have f := (mem_filter.mp (mem_filter.mp hs).2.1).2
    have i := (mem_filter.mp (mem_filter.mp hz).2.1).2
    rw [← f,← i,a]

lemma diagonal {p : Pt} (hp : p ∈ w.P) :
    (w.hits w.slots p p).card = w.n := by
  have e : w.hits w.slots p p = (range w.n).image (fun j => (j,w.bin p j)) := by
    ext s
    constructor
    · intro h
      obtain ⟨a,b,_⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨s.1,(mem_product.mp a).1,Prod.ext rfl (mem_filter.mp b).2⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have b : p ∈ w.row (j,w.bin p j) := mem_filter.mpr ⟨hp,rfl⟩
      exact mem_filter.mpr ⟨w.slot_mem hp hj,b,b⟩
  rw [e,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),card_range]

def Good (η : ℝ) (s : Slot) : Prop :=
  ∃ p ∈ w.row s, ∃ q ∈ w.row s, η*w.t ≤ gap p q

/-- Recover the actual graph from one long pair, retaining its original endpoints. -/
lemma witness {η A B : ℝ} (he : 0 < η) (ha : A = 4*w.H/η)
    (hb : B = w.H+w.D*A) (hn : 2*A ≤ w.n) {s : Slot} (hs : s ∈ w.slots)
    (good : w.Good η s) :
    ∃ a b, Fits w.n w.D w.H A B s a b ∧
      ∃ p ∈ w.P, ∃ q ∈ w.P, p ≠ q ∧ (actual w.t w.x w.y a b).onLine p ∧
        (actual w.t w.x w.y a b).onLine q ∧ η*w.t ≤ gap p q := by
  obtain ⟨p,hp,q,hq,g⟩ := good
  have gp := (mul_pos he w.tp).trans_le g
  have ne : p ≠ q := by
    rintro rfl
    simp [gap,length2] at gp
  obtain ⟨dx,err⟩ := w.pair hs hp hq ne
  let a := w.exactSlope p q
  let b := w.yy p - a*w.xx p
  have ha' : 0 < A := by rw [ha]; exact div_pos (mul_pos (by norm_num) w.Hp) he
  have m : |a*w.n - s.1| ≤ A := by
    apply err.trans
    rw [div_le_iff₀ gp]
    apply le_trans _ (mul_le_mul_of_nonneg_left g ha'.le)
    rw [← mul_assoc,ha,div_mul_cancel₀ _ he.ne']
  have hi := (mem_range.mp (mem_product.mp hs).1)
  have j : (s.1:ℝ) < w.n := by exact_mod_cast hi
  have bound : |a| ≤ 3/2 := by
    apply le_of_mul_le_mul_right _ w.np
    rw [← abs_of_pos w.np,← abs_mul,abs_le,abs_of_pos w.np]
    rw [abs_le] at m
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) s.1]
  have px := (mem_filter.mp hp).1
  have x : w.xx p ∈ Set.Icc 0 (w.D*w.n) := w.bx p px
  have am : |(a-w.slope s.1)*w.xx p| ≤ w.D*A := by
    rw [abs_mul,abs_of_nonneg x.1]
    apply le_trans (mul_le_mul_of_nonneg_left x.2 (abs_nonneg _))
    rw [mul_left_comm,← abs_of_pos w.np,← abs_mul,sub_mul,
      slope,div_mul_cancel₀ _ w.np.ne']
    exact mul_le_mul_of_nonneg_left m w.Dp.le
  have be := w.bin_err hp
  unfold off at be
  have mb : |b-s.2*w.H| ≤ B := by
    unfold b
    rw [abs_le] at am ⊢
    constructor <;> linarith
  refine ⟨a,b,⟨bound,m,mb,hb⟩,p,px,q,(mem_filter.mp hq).1,ne,
    incidence w.tp ?_,incidence w.tp ?_,g⟩
  · change w.yy p = a*w.xx p+b
    unfold b
    ring
  · change w.yy q = a*w.xx q+b
    have z : a*(w.xx p-w.xx q) = w.yy p-w.yy q := div_mul_cancel₀ _ dx
    unfold b
    linarith

end Sweep
end Valtr
