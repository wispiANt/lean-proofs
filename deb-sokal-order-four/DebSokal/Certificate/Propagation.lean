module

public import DebSokal.Certificate.Positivity
public import DebSokal.Certificate.States

/-!
# Why finite certificates suffice for arbitrary root lists

For a table of bounded support, the transition checks identify evaluation on any root list
with iteration from the empty list. Decompose the initial evaluation into a residual and a
square correction. A separate finite check supplies the signs for both pieces.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
def run (F : States) (l : List ℝ) : Family := fun i j k m => eval (frame l) (F i j k m)

lemma follow {F : States} (hF : Short F) (h : simplex (okStep F) = true)
    (l : List ℝ) : run F l = iter l.reverse (run F []) := by
  have step (l : List ℝ) (a : ℝ) : run F (a::l) = adv a (run F l) := by
    funext i j k m
    by_cases hs : i+j+k+m < 7
    · have e := at_simplex h hs
      simp only [okStep,Bool.and_eq_true,beq_iff_eq] at e
      obtain ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩ := e
      simp only [run,advance,combo,adv,e0,e1,e2,e3]
    simp only [run,adv,hF (by omega : 7 ≤ i+j+k+m),hF (by omega : 7 ≤ i+1+j+k+m),
      hF (by omega : 7 ≤ i+(j+1)+k+m),hF (by omega : 7 ≤ i+j+(k+1)+m),
      hF (by omega : 7 ≤ i+j+k+(m+1)),eval,lift_zero,smul_zero,add_zero]
  induction l with
  | nil => rfl
  | cons a l ih => rw [step,ih,List.reverse_cons,iter_append,iter,iter]

def combined (F H : States) : States := fun i j k l => F i j k l ++ times 8 (H i j k l)

lemma combine_run (F H : States) (l : List ℝ) :
    run (combined F H) l = run F l + (8:ℝ) • run H l := by
  funext i j k m
  simp [combined,run,eval_append,eval_times]

def Propagates (F : States) := ∀ l : List ℝ, run F l = iter l.reverse (run F [])

lemma combine_prop {F H : States} (f : Propagates F) (h : Propagates H) :
    Propagates (combined F H) := by
  intro l
  rw [combine_run,combine_run _ _ [],iter_add,iter_mul,f l,h l]

def rest (F P : States) (i j k l : ℕ) : Form :=
  norm ((F i j k l).filter (fun t => live t.1) ++
    times (-((j:ℤ)*l)) (P i (j-1) k (l-1)) ++
    times ((k:ℤ)*(↑(k-1:ℕ))) (P i j (k-2) l))

def accepted (F P : States) (i j k l : ℕ) : Bool :=
  (P i j k l).all admissible && (rest F P i j k l).all admissible

def Tiny (P : States) := ∀ {i j k l}, 4 ≤ i+j+k+l → P i j k l = []

lemma decompose (F P : States) :
    run F [] = run (rest F P) [] + Q (run P []) := by
  funext i j k l
  simp only [run,rest,eval_norm,eval_append,only_live,eval_times,
    Q,m1,m2,m3,Pi.add_apply,Pi.sub_apply,show k-1-1=k-2 by omega]
  funext p q r s
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_neg,Int.cast_mul,
    Int.cast_natCast]
  ring

lemma certify {F P : States} (hF : Short F) (hP : Tiny P)
    (ha : simplex (accepted F P) = true) : Pos (run (rest F P) []) ∧ Pos (run P []) := by
  have h (i j k l) : (P i j k l).all admissible = true ∧ (rest F P i j k l).all admissible = true := by
    by_cases hs : i+j+k+l < 7
    · have u := at_simplex ha hs; rwa [accepted,Bool.and_eq_true] at u
    rw [hP (by omega : 4 ≤ i+j+k+l),rest,hF (by omega : 7 ≤ i+j+k+l),
      hP (by omega : 4 ≤ i+(j-1)+k+(l-1)),hP (by omega : 4 ≤ i+j+(k-2)+l)]
    exact ⟨rfl,rfl⟩
  exact ⟨fun i j k l => good_start (h i j k l).2,fun i j k l => good_start (h i j k l).1⟩

end DebSokal.Four
