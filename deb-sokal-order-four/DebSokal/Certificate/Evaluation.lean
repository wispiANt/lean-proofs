module

public import DebSokal.OrderFour.Lift

/-!
# Evaluating a signed form on coefficient vectors

Interpret each tuple as a determinant in a given frame. Sorting, combining equal terms and
deleting repetitions preserve its value. Multilinearity identifies the degree expansion
through degree three with the determinant of the corresponding vector sums.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Three (Vec S A o)

set_option maxHeartbeats 1500000

abbrev Frame := ℕ → Vec

def wedge (X : Frame) (w : W) : Quad :=
  det (X w.1) (X w.2.1) (X w.2.2.1) (X w.2.2.2)
def eval (X : Frame) : Form → Quad
  | [] => 0
  | t::l => (t.2 : ℝ) • wedge X t.1 + eval X l

variable (X : Frame)
lemma eval_append (f g : Form) : eval X (f ++ g) = eval X f + eval X g := by
  induction f with
  | nil => simp [eval]
  | cons t f ih => rw [List.cons_append,eval,ih,eval,add_assoc]

lemma eval_ins (t : Term) (f : Form) :
    eval X (ins t f) = (t.2 : ℝ) • wedge X t.1 + eval X f := by
  induction f with
  | nil => rfl
  | cons u f ih =>
    rw [ins]
    split
    · rfl
    split
    next h =>
      rw [eval,← add_assoc,h,← add_smul,← Int.cast_add]
      split
      next e => rw [e,Int.cast_zero,zero_smul,zero_add]
      rfl
    rw [eval,ih,eval,add_left_comm]

lemma eval_norm (f : Form) : eval X (norm f) = eval X f := by
  induction f with
  | nil => rfl
  | cons t l ih =>
    change eval X (ins t (norm l)) = _
    rw [eval_ins,ih,eval]

lemma altEval (f : Form) : Alt (eval X f) := by
  induction f with
  | nil => intro i j k; simp [eval]
  | cons t l ih =>
    rw [eval]; exact altAdd (altSmul (altDet _ _ _ _) _) ih

lemma eval_sort (a b c d : ℕ) (w : ℤ) :
    eval X (sort4 a b c d w) = (w : ℝ) • det (X a) (X b) (X c) (X d) := by
  let s0 := fun a b c d : ℕ => fun w : ℤ =>
    if (a == b || b == c || c == d) then ([] : Form) else [((a,b,c,d),w)]
  have h0 (a b c d : ℕ) (w : ℤ) :
      eval X (s0 a b c d w) = (w : ℝ) • det (X a) (X b) (X c) (X d) := by
    unfold s0
    split
    next h =>
      simp only [Bool.or_eq_true,beq_iff_eq] at h
      rcases h with (rfl|rfl)|rfl <;> simp only [eval,deq0,deq1,deq2,smul_zero]
    simp only [eval,wedge,add_zero]

  let s1 := fun a b c d : ℕ => fun w : ℤ =>
    let (b,c,w) := if b<c then (b,c,w) else (c,b,-w)
    s0 a b c d w
  have h1 (a b c d : ℕ) (w : ℤ) :
      eval X (s1 a b c d w) = (w : ℝ) • det (X a) (X b) (X c) (X d) := by
    unfold s1
    by_cases z : b<c
    · rw [ite_eq_left z]; exact h0 _ _ _ _ _
    rw [ite_eq_right z]
    simp only [h0,dswap12 (X a) (X b) (X c) (X d),Int.cast_neg,neg_smul,smul_neg,neg_neg]
  let s2 := fun a b c d : ℕ => fun w : ℤ =>
    let (b,d,w) := if b<d then (b,d,w) else (d,b,-w)
    s1 a b c d w
  have h2 (a b c d : ℕ) (w : ℤ) :
      eval X (s2 a b c d w) = (w : ℝ) • det (X a) (X b) (X c) (X d) := by
    unfold s2
    by_cases z : b<d
    · rw [ite_eq_left z]; exact h1 _ _ _ _ _
    rw [ite_eq_right z]
    simp only [h1,dswap13 (X a) (X b) (X c) (X d),Int.cast_neg,neg_smul,smul_neg,neg_neg]
  let s3 := fun a b c d : ℕ => fun w : ℤ =>
    let (a,c,w) := if a<c then (a,c,w) else (c,a,-w)
    s2 a b c d w
  have h3 (a b c d : ℕ) (w : ℤ) :
      eval X (s3 a b c d w) = (w : ℝ) • det (X a) (X b) (X c) (X d) := by
    unfold s3
    by_cases z : a<c
    · rw [ite_eq_left z]; exact h2 _ _ _ _ _
    rw [ite_eq_right z]
    simp only [h2,dswap02 (X a) (X b) (X c) (X d),Int.cast_neg,neg_smul,smul_neg,neg_neg]
  let s4 := fun a b c d : ℕ => fun w : ℤ =>
    let (c,d,w) := if c<d then (c,d,w) else (d,c,-w)
    s3 a b c d w
  have h4 (a b c d : ℕ) (w : ℤ) :
      eval X (s4 a b c d w) = (w : ℝ) • det (X a) (X b) (X c) (X d) := by
    unfold s4
    by_cases z : c<d
    · rw [ite_eq_left z]; exact h3 _ _ _ _ _
    rw [ite_eq_right z]
    simp only [h3,dswap23 (X a) (X b) (X c) (X d),Int.cast_neg,neg_smul,smul_neg,neg_neg]
  let s5 := fun a b c d : ℕ => fun w : ℤ =>
    let (a,b,w) := if a<b then (a,b,w) else (b,a,-w)
    s4 a b c d w
  have h5 (a b c d : ℕ) (w : ℤ) :
      eval X (s5 a b c d w) = (w : ℝ) • det (X a) (X b) (X c) (X d) := by
    unfold s5
    by_cases z : a<b
    · rw [ite_eq_left z]; exact h4 _ _ _ _ _
    rw [ite_eq_right z]
    simp only [h4,dswap01 (X a) (X b) (X c) (X d),Int.cast_neg,neg_smul,smul_neg,neg_neg]
  exact h5 a b c d w

def combo (a : ℝ) (B : ℕ → Quad) : Quad :=
  B 0 + a • B 1 + a^2 • B 2 + a^3 • B 3

def mix (X : Frame) (a : ℝ) (F : ℕ → Form) := combo a (fun g => eval X (F g))

lemma mix_nil (a : ℝ) : mix X a (fun _ => []) = 0 := by simp [mix,combo,eval]

lemma mix_append (a : ℝ) (f g : ℕ → Form) :
    mix X a (fun i => f i ++ g i) = mix X a f + mix X a g := by
  simp only [mix,combo,eval_append,smul_add]
  ac_rfl

def unitV (X : Frame) (a : ℝ) (i : ℕ × ℕ) := a^i.1 • X i.2
def pool (X : Frame) (a : ℝ) (C : Choices) : Vec := (C.map (unitV X a)).sum

lemma mix_one (a : ℝ) (w : ℤ) (i j k l : ℕ × ℕ)
    (h : i.1+j.1+k.1+l.1 ≤ 3) :
    mix X a (fun g => if i.1+j.1+k.1+l.1 = g then sort4 i.2 j.2 k.2 l.2 w else []) =
      (w:ℝ) • det (unitV X a i) (unitV X a j) (unitV X a k) (unitV X a l) := by
  simp only [unitV,dmul0,dmul1,dmul2,dmul3,← mul_smul,← pow_add]
  rw [mul_comm (w:ℝ),show l.1+(k.1+(j.1+i.1))=i.1+j.1+k.1+l.1 by omega]
  rcases (show i.1+j.1+k.1+l.1 = 0 ∨ i.1+j.1+k.1+l.1 = 1 ∨
      i.1+j.1+k.1+l.1 = 2 ∨ i.1+j.1+k.1+l.1 = 3 by omega) with e|e|e|e <;>
    simp [mix,combo,e,eval_sort,eval,mul_smul]

def Cap (C : Choices) (n : ℕ) := ∀ i ∈ C, i.1 ≤ n

lemma dist0 (a : ℝ) (w : ℤ) (g h t : Vec) (u : Choices) (F : ℕ × ℕ → ℕ → Form)
    (hF : ∀ i ∈ u, mix X a (F i) = (w:ℝ) • det (unitV X a i) g h t) :
    mix X a (fun g => u.flatMap (fun i => F i g)) =
      (w:ℝ) • det (pool X a u) g h t := by
  induction u with
  | nil => simp [mix_nil,pool,dzero0]
  | cons i u ih =>
    simp only [List.flatMap_cons,mix_append,hF i List.mem_cons_self,
      ih (fun j hj => hF j (List.mem_cons_of_mem _ hj)),pool,List.map_cons,
      List.sum_cons,dadd0,smul_add]
lemma dist1 (a : ℝ) (w : ℤ) (f h t : Vec) (u : Choices) (F : ℕ × ℕ → ℕ → Form)
    (hF : ∀ i ∈ u, mix X a (F i) = (w:ℝ) • det f (unitV X a i) h t) :
    mix X a (fun g => u.flatMap (fun i => F i g)) =
      (w:ℝ) • det f (pool X a u) h t := by
  induction u with
  | nil => simp [mix_nil,pool,dzero1]
  | cons i u ih =>
    simp only [List.flatMap_cons,mix_append,hF i List.mem_cons_self,
      ih (fun j hj => hF j (List.mem_cons_of_mem _ hj)),pool,List.map_cons,
      List.sum_cons,dadd1,smul_add]
lemma dist2 (a : ℝ) (w : ℤ) (f g t : Vec) (u : Choices) (F : ℕ × ℕ → ℕ → Form)
    (hF : ∀ i ∈ u, mix X a (F i) = (w:ℝ) • det f g (unitV X a i) t) :
    mix X a (fun g => u.flatMap (fun i => F i g)) =
      (w:ℝ) • det f g (pool X a u) t := by
  induction u with
  | nil => simp [mix_nil,pool,dzero2]
  | cons i u ih =>
    simp only [List.flatMap_cons,mix_append,hF i List.mem_cons_self,
      ih (fun j hj => hF j (List.mem_cons_of_mem _ hj)),pool,List.map_cons,
      List.sum_cons,dadd2,smul_add]
lemma dist3 (a : ℝ) (w : ℤ) (f g h : Vec) (u : Choices) (F : ℕ × ℕ → ℕ → Form)
    (hF : ∀ i ∈ u, mix X a (F i) = (w:ℝ) • det f g h (unitV X a i)) :
    mix X a (fun g => u.flatMap (fun i => F i g)) =
      (w:ℝ) • det f g h (pool X a u) := by
  induction u with
  | nil => simp [mix_nil,pool,dzero3]
  | cons i u ih =>
    simp only [List.flatMap_cons,mix_append,hF i List.mem_cons_self,
      ih (fun j hj => hF j (List.mem_cons_of_mem _ hj)),pool,List.map_cons,
      List.sum_cons,dadd3,smul_add]

lemma eval_raw (a : ℝ) (w : ℤ) (u v y z : Choices) {p q r s : ℕ}
    (hu : Cap u p) (hv : Cap v q) (hy : Cap y r) (hz : Cap z s)
    (hs : p+q+r+s ≤ 3) :
    mix X a (fun g => raw g w u v y z) =
      (w:ℝ) • det (pool X a u) (pool X a v) (pool X a y) (pool X a z) := by
  unfold raw
  apply dist0
  intro i hi
  apply dist1
  intro j hj
  apply dist2
  intro k hk
  apply dist3
  intro l hl
  exact mix_one _ _ _ _ _ _ _ (le_trans (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (hu _ hi) (hv _ hj)) (hy _ hk)) (hz _ hl)) hs)

end DebSokal.Four
