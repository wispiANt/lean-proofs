module

public import BlockPositive

@[expose] public section

/-! One pass over the intersection sizes j for a cell. Neighbouring binomial
bounds differ by a simple rational factor, so two rounded powers per
cell give every j. All values are naturals over 2^100, rounded outward. -/
open Set Finset
namespace TwoColours.Cells
open Reduced

namespace Box
variable {r L H j : ℕ} {x : Box} {C : Clock r} {R dh dy m : ℝ → ℝ} {v : ℝ}

noncomputable def probR (x : Box) (L H j : ℕ) : ℝ :=
  x.hi.val^j*(1-x.lo.val)^(L-1-j)*(H-1).choose j
noncomputable def tailR (x : Box) (H j : ℕ) : ℝ :=
  1-∑ i ∈ range (j+1), Binomial.prob H i x.hi.val
noncomputable def massR (x : Box) (L H j : ℕ) (d : ℝ) : ℝ :=
  x.bhi.val*(d*x.probR L H j+((L+1:ℕ):ℝ)/L*x.tailR H j)
noncomputable def tR (x : Box) (L H j : ℕ) : ℝ :=
  x.bhi.val*x.shi.val*(H-1).choose j/(L:ℝ)^j*(1-x.lo.val)^(L-1-j)/x.qlo.val^(j+1)

variable (e : x.Covers C R dh m v) (hL : 1 ≤ L) (hl : L ≤ r-1) (hu : r-1 ≤ H)
    (hj : j < r-1)
include e hu hl hj

lemma probR_ok : Binomial.prob (r-1-1) j (eta C v) ≤ x.probR L H j := by
  have h0 := x.lo.nn.trans e.y.1
  have h1 := sub_nonneg.mpr (e.y.2.trans e.top)
  unfold Binomial.prob probR
  refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ h0 e.y.2 _) ?_ (by positivity)
    (pow_nonneg x.hi.nn _)) (by exact_mod_cast Nat.choose_le_choose j (by omega))
    (by positivity) (mul_nonneg (pow_nonneg x.hi.nn _)
      (pow_nonneg (by linarith [e.y.1]) _))
  exact (pow_le_pow_of_le_one h1 (sub_le_self _ h0) (show L-1-j ≤ r-1-1-j by omega)).trans
    (pow_le_pow_left₀ h1 (sub_le_sub_left e.y.1 _) _)

lemma lateR_ok :
    ratio C v / C.h v * (R v * eta C v) * Binomial.prob (r-1-1) j (eta C v) ≤
      x.late.val*x.probR L H j :=
  mul_le_mul e.f (probR_ok e hl hu hj)
    (Binomial.nn _ _ ⟨x.lo.nn.trans e.y.1,e.y.2.trans e.top⟩) x.late.nn

include hL

lemma massR_ok {a d : ℝ} (ha : a ≤ d) (hd : 0 ≤ d) :
    scaleB C m 1 v * (a * Binomial.prob (r-1-1) j (eta C v) +
      (r:ℝ)/(↑(r-1:ℕ):ℝ)*Binomial.tail (r-1) j (eta C v)) ≤ x.massR L H j d := by
  have hy := e.y.2.trans e.top
  have hy0 := x.lo.nn.trans e.y.1
  have hn := x.blo.nn.trans e.scale.1
  have hq : (r:ℝ)/(↑(r-1:ℕ):ℝ) ≤ ((L+1:ℕ):ℝ)/L := by
    rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < r-1 by omega))
      (by exact_mod_cast (show 0 < L by omega)),Nat.cast_add,Nat.cast_one,
      Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]
    have h : (L:ℝ) ≤ (r:ℝ)-1 := by exact_mod_cast (show (L:ℤ) ≤ r-1 by omega)
    nlinarith
  have hp := probR_ok e hl hu hj
  have hp0 := Binomial.nn (r-1-1) j (show eta C v ∈ Icc (0:ℝ) 1 from ⟨hy0,hy⟩)
  have ht : Binomial.tail (r-1) j (eta C v) ≤ x.tailR H j :=
    Binomial.tail_block hj hu hy0 e.y.2 e.top
  have ht0 := Six.tail_nn hj (show eta C v ∈ Icc (0:ℝ) 1 from ⟨hy0,hy⟩)
  unfold massR
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul ha hp hp0 hd)
    (mul_le_mul hq ht ht0 (by positivity))) hn) ?_
  exact mul_le_mul_of_nonneg_right e.scale.2 (add_nonneg (mul_nonneg hd (hp0.trans hp))
    (mul_nonneg (by positivity) (ht0.trans ht)))

lemma diagR_ok : singleM C m j v ≤ x.massR L H j (1-x.lo.val) :=
  massR_ok e hL hl hu hj (sub_le_sub_left e.y.1 _)
    (by linarith [e.y.1.trans (e.y.2.trans e.top)])

lemma offR_ok {d : ℝ} (hd : 1-x.lo.val-x.slo.val ≤ d) (h0 : 0 ≤ d) :
    singleD C dh m j v ≤ x.massR L H j d := by
  have hq := e.pos.trans_le e.q.1
  have hn : 0 < (↑(r-1:ℕ):ℝ) := by exact_mod_cast (show 0 < r-1 by omega)
  apply le_trans _ (massR_ok e hL hl hu hj (a := 1-eta C v-dh v)
    (by linarith [e.y.1,e.slope.1]) h0)
  apply le_of_eq
  unfold singleD singleM singleW singleT Binomial.prob
  rw [show r-1-j-1 = r-1-1-j by omega,mul_pow (↑(r-1:ℕ):ℝ)]
  field_simp
  ring

lemma tR_ok : singleT C dh m j v ≤ x.tR L H j := by
  have hq := e.pos
  have hs := x.slo.nn.trans e.slope.1
  have hb := x.blo.nn.trans e.scale.1
  have := x.shi.nn
  have := x.bhi.nn
  have hh := sub_nonneg.mpr (e.y.2.trans e.top)
  have hy := x.lo.nn.trans e.y.1
  have hl0 : 0 ≤ 1-x.lo.val := by linarith [e.y.1]
  have hn : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hz := (pow_le_pow_of_le_one hh (sub_le_self _ hy)
    (show L-1-j ≤ r-1-j-1 by omega)).trans
    (pow_le_pow_left₀ hh (sub_le_sub_left e.y.1 _) _)
  have hch := Nat.choose_le_choose j (show r-1-1 ≤ H-1 by omega)
  simp only [singleT,tR]
  gcongr <;> first | exact e.q.1 | exact e.scale.2 | exact e.slope.2

end Box

namespace Walk

/-- 2^100 -/
def S : ℕ := 1267650600228229401496703205376
lemma S_pos : (0:ℝ) < S := by norm_num [S]

def up (x p q : ℕ) : ℕ := Nat.succ (Nat.div (Nat.mul x p) q)
def dn (x p q : ℕ) : ℕ := Nat.div (Nat.mul x p) q

lemma up_ok {x p q : ℕ} {z : ℝ} (hq : 0 < q) (h : z ≤ x) : z*(p/q) ≤ up x p q := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h1 : ((x*p:ℕ):ℝ) ≤ (up x p q*q:ℕ) := by
    have h := Nat.lt_div_mul_add (a := x*p) hq
    exact_mod_cast (show x*p ≤ (x*p/q+1)*q by rw [add_mul,one_mul]; exact h.le)
  push_cast at h1
  rw [mul_div_assoc',div_le_iff₀ hq']
  exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans h1

lemma dn_ok {x p q : ℕ} {z : ℝ} (h : (x:ℝ) ≤ z) : (dn x p q:ℝ) ≤ z*(p/q) := by
  refine (Nat.cast_div_le (α := ℝ)).trans ?_
  change ((x*p:ℕ):ℝ)/q ≤ _
  rw [Nat.cast_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

def fix (x : Fr) : ℕ := up S x.num x.den
lemma fix_ok (x : Fr) : S*x.val ≤ fix x := up_ok x.pos le_rfl

/-- Constants of one cell. (ap,aq), (bp,bq), (cp,cq), (dp,dq) are the ratios of
consecutive terms, apart from the common factors which depend on j. -/
structure Con where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ap : ℕ
  aq : ℕ
  bp : ℕ
  bq : ℕ
  cp : ℕ
  cq : ℕ
  dp : ℕ
  dq : ℕ
  y : ℕ
  z : ℕ
  t : ℕ

def con (x : Box) (L H : ℕ) : Con :=
  let l := Nat.sub x.lo.den x.lo.num
  let h := Nat.sub x.hi.den x.hi.num
  let p := (Fr.powFloor ⟨x.lo.den,Nat.succ (Nat.pred l),Nat.succ_pos _⟩ (Nat.sub L 1) S).num
  let b := Nat.succ (Nat.div (Nat.mul S S) p)
  let sb := fix x.bhi
  { a := (Fr.powFloor ⟨h,x.hi.den,x.hi.pos⟩ H S).num
    b := b
    c := up b (Nat.mul (Nat.mul x.bhi.num x.shi.num) x.qlo.den)
      (Nat.mul (Nat.mul x.bhi.den x.shi.den) x.qlo.num)
    d := fix x.qhi
    ap := x.hi.num
    aq := h
    bp := Nat.mul x.hi.num x.lo.den
    bq := Nat.mul x.hi.den l
    cp := Nat.mul x.lo.den x.qlo.den
    cq := Nat.mul L (Nat.mul l x.qlo.num)
    dp := Nat.mul x.qhi.num (Nat.mul H x.hi.num)
    dq := Nat.mul x.qhi.den x.hi.den
    y := up sb l x.lo.den
    z := up sb (Nat.succ L) L
    t := fix x.late }

/-- Side conditions which the ratios need. -/
def good (x : Box) (L : ℕ) : Bool :=
  Nat.ble (Nat.succ x.hi.num) x.hi.den && (Nat.ble (Nat.succ x.lo.num) x.lo.den &&
  Nat.ble 1 (Fr.powFloor ⟨x.lo.den,Nat.succ (Nat.pred (Nat.sub x.lo.den x.lo.num)),Nat.succ_pos _⟩
    (Nat.sub L 1) S).num)

variable {x : Box} {L H j : ℕ}

/-- The state at j encloses the real quantities. A sum of the lower masses
before j is kept in s. -/
structure Inv (x : Box) (L H j a s b c : ℕ) : Prop where
  a : (a:ℝ) ≤ S*Binomial.prob H j x.hi.val
  s : (s:ℝ) ≤ S*∑ i ∈ range j, Binomial.prob H i x.hi.val
  b : S*x.probR L H j ≤ b
  c : S*x.tR L H j ≤ c

lemma good_iff (ok : good x L = true) : x.hi.num < x.hi.den ∧ x.lo.num < x.lo.den ∧
    0 < (Fr.powFloor ⟨x.lo.den,Nat.succ (Nat.pred (Nat.sub x.lo.den x.lo.num)),Nat.succ_pos _⟩
      (Nat.sub L 1) S).num := by
  simp only [good,Bool.and_eq_true,Nat.ble_eq] at ok
  exact ok

private lemma one_sub {y : Fr} (h : y.num < y.den) :
    ((Nat.sub y.den y.num:ℕ):ℝ) = y.den*(1-y.val) ∧ 0 < 1-y.val := by
  have hd := y.den_pos
  have h' : (y.num:ℝ) < y.den := by exact_mod_cast h
  constructor
  · rw [Nat.sub_eq,Nat.cast_sub h.le,Fr.val]
    field_simp
  · rw [Fr.val,sub_pos,div_lt_one hd]
    exact h'

lemma start (ok : good x L = true) (hq : 0 < x.qlo.val) :
    Inv x L H 0 (con x L H).a 0 (con x L H).b (con x L H).c := by
  obtain ⟨hh,hl,hp⟩ := good_iff ok
  obtain ⟨eh,ph⟩ := one_sub hh
  obtain ⟨el,pl⟩ := one_sub hl
  have hS := S_pos
  have hden (y : Fr) (n : ℕ) : ((y.powFloor n S).den:ℝ) = S := by
    have : (y.powFloor n S).den = 2^(Nat.log2 S) := rfl
    rw [this,show Nat.log2 S = 100 by decide +kernel]
    norm_num [S]
  have hb : S*x.probR L H 0 ≤ (con x L H).b := by
    have h := Fr.powFloor_le ⟨x.lo.den,Nat.succ (Nat.pred (Nat.sub x.lo.den x.lo.num)),
      Nat.succ_pos _⟩ (Nat.sub L 1) S
    set p := Fr.powFloor ⟨x.lo.den,Nat.succ (Nat.pred (Nat.sub x.lo.den x.lo.num)),
      Nat.succ_pos _⟩ (Nat.sub L 1) S with hpdef
    have hpv : p.val = p.num/S := by rw [Fr.val,hden]
    have hp' : (0:ℝ) < p.num := by exact_mod_cast hp
    have hn : 0 < Nat.sub x.lo.den x.lo.num := Nat.sub_pos_of_lt hl
    have he : (⟨x.lo.den,Nat.succ (Nat.pred (Nat.sub x.lo.den x.lo.num)),
        Nat.succ_pos _⟩ : Fr).val = (1-x.lo.val)⁻¹ := by
      have hd := x.lo.den_pos
      rw [Fr.val]
      dsimp only
      rw [Nat.succ_pred_eq_of_pos hn,el]
      field_simp
    rw [he,hpv,inv_pow] at h
    have h1 := up_ok (p := S) hp (le_refl (S:ℝ))
    change S*x.probR L H 0 ≤ (up S S p.num:ℕ)
    refine le_trans ?_ h1
    have h2 : 0 < (1-x.lo.val)^(L-1) := pow_pos pl _
    simp only [Box.probR,pow_zero,one_mul,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
    refine mul_le_mul_of_nonneg_left ?_ hS.le
    rw [le_div_iff₀ hp']
    rw [div_le_iff₀ hS,inv_mul_eq_div,show Nat.sub L 1 = L-1 from rfl,le_div_iff₀ h2] at h
    linarith
  refine ⟨?_,by simp,hb,?_⟩
  · have h := Fr.powFloor_le ⟨Nat.sub x.hi.den x.hi.num,x.hi.den,x.hi.pos⟩ H S
    have he : (⟨Nat.sub x.hi.den x.hi.num,x.hi.den,x.hi.pos⟩ : Fr).val = 1-x.hi.val := by
      have hd := x.hi.den_pos
      rw [Fr.val]
      dsimp only
      rw [eh]
      field_simp
    rw [he,Fr.val,hden,div_le_iff₀ hS,mul_comm] at h
    refine h.trans (le_of_eq ?_)
    simp [Binomial.prob]
  · have hqn : 0 < x.qlo.num := by
      by_contra h0
      simp [Fr.val,Nat.eq_zero_of_not_pos h0] at hq
    have h := up_ok (p := x.bhi.num*x.shi.num*x.qlo.den) (q := x.bhi.den*x.shi.den*x.qlo.num)
      (Nat.mul_pos (Nat.mul_pos x.bhi.pos x.shi.pos) hqn) hb
    refine le_trans (le_of_eq ?_) h
    have h1 := x.bhi.den_pos
    have h2 := x.shi.den_pos
    have h3 := x.qlo.den_pos
    have h4 : (0:ℝ) < x.qlo.num := by exact_mod_cast hqn
    simp only [Box.tR,Box.probR,Fr.val,pow_zero,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,
      Nat.cast_mul,mul_one,one_mul,div_one,zero_add,pow_one]
    field_simp

private lemma choose_step (N j : ℕ) :
    ((N.choose (j+1):ℕ):ℝ) = N.choose j*((N-j:ℕ):ℝ)/((j+1:ℕ):ℝ) := by
  have h := Nat.choose_succ_right_eq N j
  have h' : (((N.choose (j+1)*(j+1):ℕ)):ℝ) = (N.choose j*(N-j):ℕ) := by exact_mod_cast h
  push_cast at h' ⊢
  rw [eq_div_iff (by positivity)]
  exact h'

lemma step (ok : good x L = true) (hq : 0 < x.qlo.val) (hj : j < L-1) (hH : j < H)
    {a s b c : ℕ} (h : Inv x L H j a s b c) :
    Inv x L H (j+1) (dn a (Nat.mul (H-j) (con x L H).ap) (Nat.mul (j+1) (con x L H).aq))
      (Nat.add s a)
      (up b (Nat.mul (H-1-j) (con x L H).bp) (Nat.mul (j+1) (con x L H).bq))
      (up c (Nat.mul (H-1-j) (con x L H).cp) (Nat.mul (j+1) (con x L H).cq)) := by
  obtain ⟨hh,hl,-⟩ := good_iff ok
  obtain ⟨eh,ph⟩ := one_sub hh
  obtain ⟨el,pl⟩ := one_sub hl
  have hqn : 0 < x.qlo.num := by
    by_contra h0
    simp [Fr.val,Nat.eq_zero_of_not_pos h0] at hq
  have hln : 0 < Nat.sub x.lo.den x.lo.num := Nat.sub_pos_of_lt hl
  have hd := x.hi.den_pos
  have hd' := x.lo.den_pos
  have hd2 := x.qlo.den_pos
  have hq2 : (0:ℝ) < x.qlo.num := by exact_mod_cast hqn
  have hLr : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have ev (y : Fr) : (y.num:ℝ) = y.den*y.val := by
    have := y.den_pos
    rw [Fr.val]; field_simp
  have epow : (1-x.lo.val)^(L-1-j) = (1-x.lo.val)^(L-1-(j+1))*(1-x.lo.val) := by
    rw [← pow_succ]; congr 1; omega
  refine ⟨?_,?_,?_,?_⟩
  · refine (dn_ok h.a).trans (le_of_eq ?_)
    change _*(((H-j)*x.hi.num:ℕ)/((j+1)*Nat.sub x.hi.den x.hi.num:ℕ):ℝ) = _
    rw [Nat.cast_mul,Nat.cast_mul (j+1),eh,ev x.hi]
    unfold Binomial.prob
    rw [choose_step,show H-j = H-(j+1)+1 by omega,pow_succ (1-x.hi.val),pow_succ]
    field_simp
  · rw [show Nat.add s a = s+a from rfl,sum_range_succ,mul_add,Nat.cast_add]
    exact add_le_add h.s h.a
  · refine le_trans (le_of_eq ?_) (up_ok (Nat.mul_pos (Nat.succ_pos j)
      (Nat.mul_pos x.hi.pos hln)) h.b)
    change _ = _*(((H-1-j)*(x.hi.num*x.lo.den):ℕ)/((j+1)*(x.hi.den*Nat.sub x.lo.den x.lo.num):ℕ):ℝ)
    simp only [Nat.cast_mul]
    rw [el,ev x.hi]
    unfold Box.probR
    rw [choose_step,epow,pow_succ]
    field_simp
  · refine le_trans (le_of_eq ?_) (up_ok (Nat.mul_pos (Nat.succ_pos j)
      (Nat.mul_pos (show 0 < L by omega) (Nat.mul_pos hln hqn))) h.c)
    change _ = _*(((H-1-j)*(x.lo.den*x.qlo.den):ℕ)/
      ((j+1)*(L*(Nat.sub x.lo.den x.lo.num*x.qlo.num)):ℕ):ℝ)
    simp only [Nat.cast_mul]
    rw [el,ev x.qlo]
    unfold Box.tR
    rw [choose_step,epow,pow_succ,pow_succ]
    field_simp

/-- The state at one index, for the tests which need only that index. -/
structure State where
  a : ℕ
  s : ℕ
  b : ℕ
  c : ℕ

def state (k : Con) (H : ℕ) : ℕ → State
  | 0 => ⟨k.a,0,k.b,k.c⟩
  | j+1 => (fun p => ⟨dn p.a (Nat.mul (Nat.sub H j) k.ap) (Nat.mul (Nat.succ j) k.aq),
      Nat.add p.s p.a,
      up p.b (Nat.mul (Nat.sub (Nat.sub H 1) j) k.bp) (Nat.mul (Nat.succ j) k.bq),
      up p.c (Nat.mul (Nat.sub (Nat.sub H 1) j) k.cp) (Nat.mul (Nat.succ j) k.cq)⟩) (state k H j)

lemma state_ok (ok : good x L = true) (hq : 0 < x.qlo.val) (hLH : L ≤ H) (j : ℕ) (hj : j < L) :
    Inv x L H j (state (con x L H) H j).a (state (con x L H) H j).s (state (con x L H) H j).b
      (state (con x L H) H j).c := by
  induction j with
  | zero => exact start ok hq
  | succ j ih => exact step ok hq (by omega) (by omega) (ih (by omega))

/-! ### Tests along j -/

/-- Floor of 2^200 x. -/
def goal (x : Fr) : ℕ := Nat.div (Nat.shiftLeft x.num 200) x.den

lemma goal_ok (x : Fr) : (goal x:ℝ) ≤ S*S*x.val := by
  refine (Nat.cast_div_le (α := ℝ)).trans (le_of_eq ?_)
  rw [show Nat.shiftLeft x.num 200 = x.num*(S*S) by
    rw [Nat.shiftLeft_eq',Nat.shiftLeft_eq]; norm_num [S],Fr.val]
  push_cast
  ring

/-- The numbers for j which do not depend on the cell. The factor m
switches the late price on. -/
structure Row where
  u : ℕ
  h : ℕ
  v : ℕ
  m : ℕ
  A : ℕ
  D : ℕ

def row (A D : ℕ → Fr) (t H j : ℕ) : Row :=
  ⟨Nat.sub (Nat.sub H 1) j,Nat.sub H j,Nat.succ j,cond (Nat.ble t j) 1 0,goal (A j),goal (D j)⟩

def rows (A D : ℕ → Fr) (t H : ℕ) : ℕ → ℕ → List Row
  | 0, _ => []
  | n+1, j => row A D t H j :: rows A D t H n (Nat.succ j)

def walk (k : Con) : List Row → List ℕ → (a s b c : ℕ) → Bool
  | [], _, _, _, _, _ => true
  | _::_, [], _, _, _, _ => false
  | r::rs, q::qs, a, s, b, c =>
    Nat.ble (Nat.mul k.t b) r.D &&
    (Nat.ble (Nat.add (Nat.add (Nat.mul k.y b) (Nat.mul k.z (Nat.sub S (Nat.add s a))))
      (Nat.mul r.m (Nat.mul q c))) r.A &&
    walk k rs qs (dn a (Nat.mul r.h k.ap) (Nat.mul r.v k.aq)) (Nat.add s a)
      (up b (Nat.mul r.u k.bp) (Nat.mul r.v k.bq)) (up c (Nat.mul r.u k.cp) (Nat.mul r.v k.cq)))

/-- W lies below the list from index j on. -/
def Below (W : ℕ → ℝ) : ℕ → List ℕ → Prop
  | _, [] => True
  | j, q::qs => S*W j ≤ q ∧ Below W (j+1) qs

lemma low_ok (x : Box) {L j s : ℕ} (H : ℕ) (hL : 0 < L) {b : ℕ}
    (hb : S*x.probR L H j ≤ b)
    (hs : (s:ℝ) ≤ S*∑ i ∈ range (j+1), Binomial.prob H i x.hi.val)
    {d : Fr} {y : ℕ} (hy : S*(x.bhi.val*d.val) ≤ y) :
    S*S*x.massR L H j d.val ≤ y*b+(con x L H).z*((S-s:ℕ):ℝ) := by
  have hS := S_pos
  have h1 : S*x.tailR H j ≤ ((S-s:ℕ):ℝ) := by
    have h : (S:ℝ) ≤ ((S-s:ℕ):ℝ)+s := by exact_mod_cast (show S ≤ S-s+s by omega)
    unfold Box.tailR
    linarith
  have h2 : S*(x.bhi.val*(((L+1:ℕ):ℝ)/L)) ≤ (con x L H).z := by
    rw [← mul_assoc]
    exact up_ok hL (fix_ok x.bhi)
  have h3 := mul_le_mul_of_nonneg_left hb (mul_nonneg hS.le (mul_nonneg x.bhi.nn d.nn))
  have h4 := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ S*(x.bhi.val*(((L+1:ℕ):ℝ)/L)) from
      mul_nonneg hS.le (mul_nonneg x.bhi.nn (by positivity)))
  have h5 := mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg b)
  have h6 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (S-s))
  unfold Box.massR
  linarith

variable {A D : ℕ → Fr}

lemma y_ok (x : Box) (L H : ℕ) (hl : x.lo.num < x.lo.den) :
    S*(x.bhi.val*((Fr.nat 1).sub x.lo).val) ≤ (con x L H).y := by
  obtain ⟨el,pl⟩ := one_sub hl
  have hd := x.lo.den_pos
  have h := up_ok (p := Nat.sub x.lo.den x.lo.num) x.lo.pos (fix_ok x.bhi)
  refine le_trans (le_of_eq ?_) h
  rw [el,Fr.vsub,Fr.vnat,Nat.cast_one,max_eq_right pl.le]
  field_simp

lemma sub_val (x : Fr) (hl : x.num < x.den) : ((Fr.nat 1).sub x).val = 1-x.val := by
  rw [Fr.vsub,Fr.vnat,Nat.cast_one,max_eq_right (one_sub hl).2.le]

theorem walk_ok (ok : good x L = true) (hq : 0 < x.qlo.val) (hLH : L ≤ H) {t : ℕ} (n : ℕ) :
    ∀ {j a s b c : ℕ} {qs : List ℕ}, j+n ≤ L → Inv x L H j a s b c →
    walk (con x L H) (rows A D t H n j) qs a s b c = true →
    ∀ i, j ≤ i → i < j+n → ∃ q : ℕ, (∀ W, Below W j qs → S*W i ≤ q) ∧
      x.late.val*x.probR L H i ≤ (D i).val ∧
      x.massR L H i (1-x.lo.val) + (if t ≤ i then (1:ℝ) else 0)*(q/S*x.tR L H i) ≤ (A i).val := by
  induction n with
  | zero => intro j a s b c qs _ _ _ i h1 h2; omega
  | succ n ih =>
    intro j a s b c qs hj inv run i h1 h2
    cases qs with
    | nil => simp [rows,walk] at run
    | cons q qs =>
      simp only [rows,walk,Bool.and_eq_true,Nat.ble_eq] at run
      obtain ⟨hd,ha,rest⟩ := run
      have hS := S_pos
      have hl := (good_iff ok).2.1
      rcases h1.eq_or_lt with he|he
      · subst he
        refine ⟨q,fun W h => h.1,?_,?_⟩
        · have h1 := mul_le_mul (fix_ok x.late) inv.b
            (mul_nonneg hS.le (by
              have := (one_sub hl).2.le
              have := x.hi.nn
              unfold Box.probR
              positivity)) (Nat.cast_nonneg _)
          have h2 : ((fix x.late*b:ℕ):ℝ) ≤ goal (D j) := by exact_mod_cast hd
          have h3 := goal_ok (D j)
          push_cast at h2
          have h4 : S*S*(x.late.val*x.probR L H j) ≤ S*S*(D j).val := by linarith
          exact le_of_mul_le_mul_left h4 (by positivity)
        · have h1 := low_ok x H (by omega : 0 < L) inv.b (s := s+a) (by
            rw [Nat.cast_add,sum_range_succ,mul_add]
            exact add_le_add inv.s inv.a) (y_ok x L H hl)
          rw [sub_val x.lo hl] at h1
          have h2 : (((con x L H).y*b+(con x L H).z*(S-(s+a))+
              cond (Nat.ble t j) 1 0*(q*c):ℕ):ℝ) ≤ goal (A j) := by exact_mod_cast ha
          have h3 := goal_ok (A j)
          have h4 := mul_le_mul_of_nonneg_left inv.c (Nat.cast_nonneg q)
          have h5 : S*S*(q/S*x.tR L H j) = q*(S*x.tR L H j) := by field_simp
          push_cast at h2
          refine le_of_mul_le_mul_left ?_ (mul_pos hS hS)
          rw [mul_add]
          by_cases ht : t ≤ j
          · rw [ite_eq_left ht,one_mul,h5]
            rw [Nat.ble_eq_true_of_le ht] at h2
            simp only [Bool.cond_true,Nat.cast_one,one_mul] at h2
            linarith
          · rw [ite_eq_right ht,zero_mul,mul_zero,add_zero]
            have : (0:ℝ) ≤ ((cond (Nat.ble t j) 1 0:ℕ):ℝ)*(q*c) := by positivity
            linarith
      · obtain ⟨q',hw,h⟩ := ih (by omega) (step ok hq (by omega) (by omega) inv) rest i he (by omega)
        exact ⟨q',fun W h => hw W h.2,h⟩

/-! ### Late prices from all later cells -/

def raise (f p q : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | s::ss, d => (let v := Nat.succ (Nat.shiftRight (Nat.mul f d) 100)
      cond (Nat.ble v s) s v) :: raise f p q ss (up d p q)

lemma raise_old {W : ℕ → ℝ} {f p q : ℕ} {ss : List ℕ} : ∀ {j d : ℕ}, Below W j ss →
    Below W j (raise f p q ss d) := by
  induction ss with
  | nil => exact fun _ => trivial
  | cons s ss ih =>
    intro j d h
    refine ⟨h.1.trans ?_,ih h.2⟩
    dsimp only
    cases he : Nat.ble (Nat.succ (Nat.shiftRight (Nat.mul f d) 100)) s with
    | true => exact le_rfl
    | false =>
      have h' : ¬ _ ≤ _ := fun h => by rw [Nat.ble_eq_true_of_le h] at he; exact Bool.noConfusion he
      exact_mod_cast (not_le.mp h').le

lemma d_step (x : Box) (L H j : ℕ) {d : ℕ} (h : S*(x.w H j).val ≤ d) :
    S*(x.w H (j+1)).val ≤ up d (con x L H).dp (con x L H).dq := by
  refine le_trans (le_of_eq ?_) (up_ok (Nat.mul_pos x.qhi.pos x.hi.pos) h)
  change _ = _*((x.qhi.num*(H*x.hi.num):ℕ)/(x.qhi.den*x.hi.den:ℕ):ℝ)
  have h1 := x.qhi.den_pos
  have h2 := x.hi.den_pos
  simp only [Box.w,Fr.vmul,Fr.vpow,Fr.vnat,Nat.cast_mul]
  rw [pow_succ,pow_succ (_*_)]
  simp only [Fr.val]
  field_simp

lemma raise_new (x : Box) (L H : ℕ) (f : Fr) {ss : List ℕ} : ∀ {j d : ℕ}, S*(x.w H j).val ≤ d →
    Below (fun i => f.val*(x.w H i).val) j
      (raise (fix f) (con x L H).dp (con x L H).dq ss d) := by
  induction ss with
  | nil => exact fun _ => trivial
  | cons s ss ih =>
    intro j d h
    refine ⟨?_,ih (d_step x L H j h)⟩
    have hS := S_pos
    have h1 : S*(f.val*(x.w H j).val) ≤ (Nat.succ (Nat.shiftRight (Nat.mul (fix f) d) 100):ℕ) := by
      have h2 := mul_le_mul (fix_ok f) h (mul_nonneg hS.le (Fr.nn _)) (Nat.cast_nonneg _)
      have h3 : Nat.shiftRight (Nat.mul (fix f) d) 100 = fix f*d/S := by
        change (fix f*d) >>> 100 = _
        rw [Nat.shiftRight_eq_div_pow]; norm_num [S]
      have h4 : (fix f*d) ≤ (fix f*d/S+1)*S := by
        have := Nat.lt_div_mul_add (a := fix f*d) (b := S) (by norm_num [S])
        rw [add_mul,one_mul]; exact this.le
      have h5 : ((fix f:ℝ)*d) ≤ ((fix f*d/S+1:ℕ):ℝ)*S := by exact_mod_cast h4
      rw [h3]
      refine le_of_mul_le_mul_right ?_ hS
      linarith
    refine h1.trans ?_
    dsimp only
    cases he : Nat.ble (Nat.succ (Nat.shiftRight (Nat.mul (fix f) d) 100)) s with
    | true => exact_mod_cast Nat.le_of_ble_eq_true he
    | false => exact le_rfl

/-! ### All cells, from the right -/

variable {N : ℕ}

def more (x : Box) (f : Fr) (L H : ℕ) (qs : List ℕ) : List ℕ :=
  (fun k => raise (fix f) k.dp k.dq qs (up k.d k.dp k.dq)) (con x L H)

/-- The test of one cell. The first conjunct on the late cost treats the
index 1, whose price can be stretched. -/
def one (b : Band) (L H : ℕ) (r0 : Row) (D1 : Fr) (rs : List Row) (qs : List ℕ) : Bool :=
  Nat.ble 1 b.box.qlo.num && (good b.box L && (fun k =>
    (fun b1 => ((Fr.mul ⟨Nat.mul k.t b1,Nat.mul S S,by decide⟩
        (Band.multiplier H 2 S (b.shift 2))).le D1 &&
      walk k rs qs (dn k.a (Nat.mul r0.h k.ap) (Nat.mul r0.v k.aq)) (Nat.add 0 k.a) b1
        (up k.c (Nat.mul r0.u k.cp) (Nat.mul r0.v k.cq))))
    (up k.b (Nat.mul r0.u k.bp) (Nat.mul r0.v k.bq))) (con b.box L H))

def scan (tab : Fin (N+1) → Band) (L H : ℕ) (r0 : Row) (D1 : Fr) (rs rz : List Row) :
    (k : ℕ) → k < N+1 → List ℕ → Bool
  | 0, h, qs => one (tab ⟨0,h⟩) L H r0 D1 rz (more (tab ⟨0,h⟩).box (tab ⟨0,h⟩).fee L H qs)
  | k+1, h, qs => (fun qs => one (tab ⟨k+1,h⟩) L H r0 D1 rs qs &&
      scan tab L H r0 D1 rs rz k (Nat.lt_of_succ_lt h) qs)
        (more (tab ⟨k+1,h⟩).box (tab ⟨k+1,h⟩).fee L H qs)

def zeros : ℕ → List ℕ
  | 0 => []
  | n+1 => 0 :: zeros n

/-- Bounds at one cell for index i. The number q covers all later prices. -/
structure Fact (tab : Fin (N+1) → Band) (L H t : ℕ) (A D : ℕ → Fr) (k : Fin (N+1)) (i : ℕ) : Prop where
  late : (tab k).box.late.val*(tab k).box.probR L H i ≤ (D i).val
  late1 : i = 1 → (tab k).box.late.val*(tab k).box.probR L H 1*
    (Band.multiplier H 2 S ((tab k).shift 2)).val ≤ (D 1).val
  early : ∃ q : ℝ, 0 ≤ q ∧ (∀ k' ≥ k, (tab k').fee.val*((tab k').box.w H i).val ≤ q) ∧
    (tab k).box.massR L H i (1-(tab k).box.lo.val) +
      (if t ≤ i then (1:ℝ) else 0)*(q*(tab k).box.tR L H i) ≤ (A i).val

lemma one_ok {tab : Fin (N+1) → Band} {k : Fin (N+1)}
    {t n : ℕ} (hn : n+1 ≤ L) (hL : 1 < L) (hLH : L ≤ H) {qs : List ℕ}
    (hw : ∀ k' ≥ k, Below (fun i => (tab k').fee.val*((tab k').box.w H i).val) 1 qs)
    (ok : one (tab k) L H (row A D t H 0) (D 1) (rows A D t H n 1) qs = true) :
    ∀ i, 1 ≤ i → i < n+1 → Fact tab L H t A D k i := by
  simp only [one,Bool.and_eq_true,Fr.vle,Fr.vmul,Nat.ble_eq] at ok
  obtain ⟨h0,hg,h1,h2⟩ := ok
  have hq : 0 < (tab k).box.qlo.val :=
    div_pos (by exact_mod_cast h0) (tab k).box.qlo.den_pos
  have inv := step hg hq (by omega : 0 < L-1) (by omega : 0 < H) (start (H := H) hg hq)
  have hS := S_pos
  intro i hi hin
  obtain ⟨q,ha,hb,hc⟩ := walk_ok hg hq hLH n (by omega) inv h2 i hi (by omega)
  refine ⟨hb,?_,q/S,by positivity,fun k' hk => ?_,hc⟩
  · intro _
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Fr.nn _)) h1
    have hh := mul_le_mul (fix_ok (tab k).box.late) inv.b (mul_nonneg hS.le (by
      have := (one_sub (good_iff hg).2.1).2.le
      have := (tab k).box.hi.nn
      unfold Box.probR
      positivity)) (Nat.cast_nonneg _)
    simp only [Fr.val]
    change _ ≤ (((con (tab k).box L H).t*_:ℕ):ℝ)/(S*S:ℕ)
    rw [le_div_iff₀ (by exact_mod_cast (by decide : 0 < S*S)),Nat.cast_mul,Nat.cast_mul]
    refine le_trans (le_of_eq ?_) hh
    simp only [Fr.val]
    ring
  · rw [le_div_iff₀ hS,mul_comm]
    exact ha _ (hw k' hk)

lemma scan_ok {tab : Fin (N+1) → Band}
    {n : ℕ} (hn : n+1 ≤ L) (hL : 1 < L) (hLH : L ≤ H) :
    ∀ (k : ℕ) (hk : k < N+1) (qs : List ℕ),
    (∀ k' : Fin (N+1), k < k'.val → Below (fun i => (tab k').fee.val*((tab k').box.w H i).val) 1 qs) →
    scan tab L H (row A D 3 H 0) (D 1) (rows A D 3 H n 1) (rows A D 0 H n 1) k hk qs = true →
    ∀ k' : Fin (N+1), k'.val ≤ k → ∀ i, 1 ≤ i → i < n+1 →
      Fact tab L H (if k'.val = 0 then 0 else 3) A D k' i := by
  have next (k : Fin (N+1)) (qs : List ℕ)
      (h : ∀ k' : Fin (N+1), k.val < k'.val →
        Below (fun i => (tab k').fee.val*((tab k').box.w H i).val) 1 qs) :
      ∀ k' ≥ k, Below (fun i => (tab k').fee.val*((tab k').box.w H i).val) 1
        (more (tab k).box (tab k).fee L H qs) := by
    intro k' hk'
    rcases hk'.eq_or_lt with he|he
    · subst he
      refine raise_new _ L H _ (d_step _ L H 0 ?_)
      refine le_trans (le_of_eq ?_) (fix_ok (tab k).box.qhi)
      simp [Box.w]
    · exact raise_old (h k' he)
  intro k
  induction k with
  | zero =>
    intro hk qs h ok k' hk'
    have he : k' = ⟨0,hk⟩ := Fin.ext (by simpa using hk')
    subst he
    exact one_ok (t := 0) hn hL hLH (next _ qs h) ok
  | succ k ih =>
    intro hk qs h ok k' hk'
    simp only [scan,Bool.and_eq_true] at ok
    have hb := next ⟨k+1,hk⟩ qs h
    rcases Nat.le_succ_iff.mp hk' with he|he
    · exact ih _ _ (fun k'' hk'' => hb k'' (Fin.mk_le_of_le_val hk'')) ok.2 k' he
    · have he' : k' = ⟨k+1,hk⟩ := Fin.ext he
      subst he'
      rw [ite_eq_right (Nat.succ_ne_zero k)]
      exact one_ok hn hL hLH hb ok.1

/-- All indices from 1 to n at all cells. -/
def check (tab : Fin (N+1) → Band) (L H n : ℕ) (A D : ℕ → Fr) : Bool :=
  Nat.ble (Nat.succ n) L && (Nat.ble 2 L && (Nat.ble L H &&
    scan tab L H (row A D 3 H 0) (D 1) (rows A D 3 H n 1) (rows A D 0 H n 1) N (Nat.lt_succ_self N) (zeros n)))

theorem check_ok {tab : Fin (N+1) → Band} {n : ℕ}
    (ok : check tab L H n A D = true) (k : Fin (N+1)) (i : ℕ) (hi : 1 ≤ i) (hn : i ≤ n) :
    Fact tab L H (if k.val = 0 then 0 else 3) A D k i := by
  simp only [check,Bool.and_eq_true,Nat.ble_eq] at ok
  exact scan_ok ok.1 ok.2.1 ok.2.2.1 N _ _ (fun k' h => by omega) ok.2.2.2 k (by omega) i hi (by omega)

end Walk
end TwoColours.Cells
