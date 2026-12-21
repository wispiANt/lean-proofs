module

public import DebSokal.Certificate.Evaluation

/-!
# The meaning of the four formal actions

Divide a vector index by four to obtain the shift, and take its remainder for the index of
`G`. Inserting a root parameter `a` gives the common lift plus `1 + a` times a cubic in
`a`. Its four coefficients are the evaluations of the formal actions.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Three (Vec S A o)
set_option maxHeartbeats 2000000

def frame (l : List ℝ) : Frame := fun i k => G l (i%4) (k - (i/4:ℕ))

lemma cap_cell (i : ℕ) : Cap (cell i) 1 := by simp [Cap,cell]
lemma cap_del (i : ℕ) : Cap (del i) 0 := by unfold del; split <;> simp [Cap]
lemma cap_full (i : ℕ) : Cap (full i) 1 := by unfold full; split <;> simp [Cap,cell]

lemma pool_cell (l : List ℝ) (a : ℝ) (i : ℕ) :
    pool (frame l) a (cell i) = A a (frame l i) := by
  funext k
  simp only [pool,cell,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    unitV,Pi.add_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,pow_zero,pow_one,
    frame,A,Nat.add_mod_right,Nat.add_div_right _ (by decide : 0<4),Nat.cast_succ]
  rw [show k-(((i/4:ℕ):ℤ)+1) = k-1-(i/4:ℕ) by omega]
  ring

lemma frame_cons (l : List ℝ) (a : ℝ) (i : ℕ) :
    frame (a::l) i =
      A a (frame l i) + (1+a) • pool (frame l) a (del i) := by
  funext k
  cases h : i%4 with
  | zero =>
    simp [del,pool,frame,A,h,G,sub_right_comm k (1:ℤ)]
  | succ j =>
    simp only [del,h,Nat.succ_ne_zero,ite_false,pool,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,unitV,pow_zero,one_smul,frame,G,A,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,show (i-1)%4=j by omega,
      show (i-1)/4=i/4 by omega]
    rw [sub_right_comm]

lemma pool_full (l : List ℝ) (a : ℝ) (i : ℕ) :
    pool (frame l) a (full i) = frame (a::l) i := by
  rw [frame_cons,← pool_cell]
  unfold full del
  split
  · simp [pool]
  simp only [pool,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
    unitV,pow_zero,pow_one,one_smul,add_zero,add_smul]
  ac_rfl

lemma peel (a : ℝ) (b c d e u v w x : Vec) :
    det (b+a • u) (c+a • v) (d+a • w) (e+a • x) =
      det b c d e + a • (det u (c+a • v) (d+a • w) (e+a • x) +
        det b v (d+a • w) (e+a • x) + det b c w (e+a • x) + det b c d x) := by
  rw [dadd0,dmul0,dadd1 b,dmul1 b,dadd2 b c,dmul2 b c,dadd3 b c d,dmul3 b c d]
  simp only [smul_add]
  funext i j k l
  simp only [Pi.add_apply]
  ring

lemma eval_act (l : List ℝ) (a : ℝ) (t : Term) :
    (t.2:ℝ) • wedge (frame (a::l)) t.1 =
      lift a ((t.2:ℝ) • wedge (frame l) t.1) +
      (1+a) • mix (frame l) a (fun g => act g t) := by
  obtain ⟨⟨i,j,k,m⟩,w⟩ := t
  simp only [act,mix_append,
    eval_raw _ _ _ _ _ _ _ (cap_del _) (cap_full _) (cap_full _) (cap_full _) (by decide),
    eval_raw _ _ _ _ _ _ _ (cap_cell _) (cap_del _) (cap_full _) (cap_full _) (by decide),
    eval_raw _ _ _ _ _ _ _ (cap_cell _) (cap_cell _) (cap_del _) (cap_full _) (by decide),
    eval_raw _ _ _ _ _ _ _ (cap_cell _) (cap_cell _) (cap_cell _) (cap_del _) (by decide),
    pool_full,pool_cell,wedge,lift_mul]
  rw [← lift_det]
  simp only [frame_cons,peel,smul_add,smul_comm (w:ℝ) (1+a)]

lemma advance (l : List ℝ) (a : ℝ) (f : Form) :
    eval (frame (a::l)) f = lift a (eval (frame l) f) +
      (1+a) • combo a (fun g => eval (frame l) (actOn g f)) := by
  simp only [actOn,eval_norm]
  change _ = _ + (1+a) • mix (frame l) a (fun g => f.flatMap (act g))
  induction f with
  | nil => simp [eval,lift_zero,mix_nil]
  | cons t f ih =>
    simp only [eval,List.flatMap_cons,mix_append,ih,eval_act,lift_add,smul_add]
    ac_rfl

end DebSokal.Four
