module

public import DebSokal.Certificate.Correction
public import DebSokal.Certificate.Action
public import DebSokal.Certificate.Families

/-!
# Strict positivity of the common constant term

At the empty list only shifted unit vectors survive. The checked residual gives a strictly
positive determinant on columns zero through three, and the remaining signed correction
contributes a sum of squares after iteration. The transition identities carry this
decomposition to every positive root list.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Three (Vec S A o)
set_option maxHeartbeats 2500000

def point (x : ℤ) : Vec := fun i => if i=x then 1 else 0

lemma frame_empty {n : ℕ} (hn : n%4 = 0) : frame [] n = point (n/4:ℕ) := by
  funext i
  simp [frame,point,hn,G,o,sub_eq_zero]

lemma frame_dead {n : ℕ} (hn : n%4 ≠ 0) : frame [] n = 0 := by
  funext i
  cases h : n%4 with
  | zero => contradiction
  | succ _ => simp [frame,h,G]

lemma wedge_dead {w : W} (hw : ¬live w = true) : wedge (frame []) w = 0 := by
  unfold wedge
  by_cases a : w.1%4=0
  · by_cases b : w.2.1%4=0
    · by_cases c : w.2.2.1%4=0
      · have d : w.2.2.2%4 ≠ 0 := by simpa [live,a,b,c] using hw
        rw [frame_dead d,dzero3]
      rw [frame_dead c,dzero2]
    rw [frame_dead b,dzero1]
  rw [frame_dead a,dzero0]

lemma only_live (f : Form) :
    eval (frame []) (f.filter (fun t => live t.1)) = eval (frame []) f := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    rw [List.filter_cons]
    split
    · rw [eval,ih,eval]
    next h => rw [ih,eval,wedge_dead h,smul_zero,zero_add]

lemma point2 {a b i j : ℤ} (hab : a<b) (hij : i<j) :
    0 ≤ point a i * point b j - point a j * point b i := by
  by_cases h : j = a
  · simp [point,h,hab.ne,show i ≠ b by omega]
  simp [point,h]
  split_ifs <;> norm_num

lemma point3 {a b c i j k : ℤ} (hab : a<b) (hbc : b<c) (hij : i<j) (hjk : j<k) :
    0 ≤ Three.det (point a) (point b) (point c) i j k := by
  rcases lt_trichotomy i a with z|rfl|z
  · simp [Three.det,point,z.ne,show i ≠ b by omega,show i ≠ c by omega]
  · simpa [Three.det,point,hij.ne',show k ≠ i by omega] using point2 hbc hjk
  simp [Three.det,point,z.ne',show j ≠ a by omega,show k ≠ a by omega]

lemma point4 {a b c d : ℤ} (hab : a<b) (hbc : b<c) (hcd : c<d) :
    Good (det (point a) (point b) (point c) (point d)) := by
  apply ordered (altDet _ _ _ _)
  intro i j k l hij hjk hkl
  rcases lt_trichotomy i a with z|rfl|z
  · simp [det,Three.det,point,z.ne,show i ≠ b by omega,show i ≠ c by omega,show i ≠ d by omega]
  · simpa [det,point,hij.ne',show k ≠ i by omega,show l ≠ i by omega] using
      point3 hbc hcd hjk hkl
  simp [det,point,z.ne',show j ≠ a by omega,show k ≠ a by omega,show l ≠ a by omega]

lemma good_start {f : Form} (h : f.all admissible = true) : Positive (eval (frame []) f) := by
  induction f with
  | nil => exact .zero
  | cons t f ih =>
    obtain ⟨⟨a,b,c,d⟩,w⟩ := t
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨ht,hf⟩ := h
    simp only [admissible,live,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,ab,bc,cd,hw⟩ := ht
    rw [eval]
    apply Positive.add _ (ih hf)
    apply Positive.mul _ (show (0:ℝ) ≤ w by exact_mod_cast hw)
    refine ⟨.atom _ _ _ _,?_⟩
    simp only [wedge,frame_empty ha,frame_empty hb,frame_empty hc,frame_empty hd]
    apply point4 <;> omega

lemma eval_times (X : Frame) (w : ℤ) (f : Form) :
    eval X (times w f) = (w:ℝ) • eval X f := by
  induction f with
  | nil => simp [times,eval]
  | cons t f ih =>
    change eval X ((t.1,w*t.2)::times w f) = _
    rw [eval,ih,eval,smul_add,Int.cast_mul,mul_smul]

def fund : Family := fun i j k l => eval (frame []) (correction i j k l)
def reserve : Family := fun i j k l => eval (frame []) (residual i j k l)
def stage (l : List ℝ) : Family := fun a b c d => eval (frame l) (table a b c d)

lemma initial : stage [] = reserve + Q fund := by
  funext i j k l
  simp only [stage,reserve,fund,residual,eval_norm,eval_append,only_live,eval_times,
    Q,m1,m2,m3,Pi.add_apply,Pi.sub_apply,show k-1-1=k-2 by omega]
  funext p q r s
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_neg,Int.cast_mul,
    Int.cast_natCast]
  ring

lemma fund_pos : Pos fund := fun i j k l => good_start (corners i j k l).1
lemma reserve_pos : Pos reserve := fun i j k l => good_start (corners i j k l).2

lemma reserve_strict : Strong 0 (reserve 0 0 0 0) := by
  intro i j k l a b c d e
  rw [show i = 0 by omega,show j = 1 by omega,show k = 2 by omega,show l = 3 by omega]
  rw [reserve,show residual 0 0 0 0 = [((0,4,8,12),1)] by decide +kernel]
  norm_num [eval,wedge,det,Three.det,frame,G,o]

lemma stage_step (l : List ℝ) (a : ℝ) : stage (a::l) = adv a (stage l) := by
  funext i j k m
  obtain ⟨⟨e0,e1⟩,e2,e3⟩ := transitions i j k m
  simp only [stage,advance,combo,adv,e0,e1,e2,e3]

lemma iter_append (l r : List ℝ) (H : Family) :
    iter (l ++ r) H = iter r (iter l H) := by
  induction l generalizing H with
  | nil => rfl
  | cons a l ih => rw [List.cons_append,iter,iter,ih]

lemma stage_eq (l : List ℝ) : stage l = iter l.reverse (stage []) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [stage_step,ih,List.reverse_cons,iter_append,iter,iter]

theorem certified (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) :
    Strong l.length (eval (frame l) st) := by
  have hr : ∀ a ∈ l.reverse, 0 < a := by simpa only [List.mem_reverse] using hl
  have hs := reserve_pos.strict l.reverse hr 0 reserve_strict
  rw [List.length_reverse,zero_add] at hs
  have ht := square_sum fund_pos l.reverse hr
  change Strong l.length (stage l 0 0 0 0)
  rw [stage_eq,initial,iter_add]
  intro i j k m p q r s t
  exact add_pos_of_pos_of_nonneg (hs _ _ _ _ p q r s t)
    (ht.good _ _ _ _ q.le r.le s.le)

end DebSokal.Four
