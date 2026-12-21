module

public import DebSokal.Reversed.Quadratic.Mark

/-!
# A nonnegative residual for the mixed coefficient

Add two copies of the square correction and one cubic mark of that correction to three
times the mixed term D11. The resulting initial family passes a finite coefficient check.
Above the checked range its forms vanish.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four.Charge
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def emptyStates : States := fun _ _ _ _ => []
def shadow : States := rest emptyStates pay2

def delta : States := fun i j k l =>
  norm (times 3 ((tab11 i j k l).filter (fun t => live t.1)) ++
    times (-2) (shadow i j k l) ++ times (-(l:ℤ)) (shadow i j k (l-1)))

lemma pass_delta : simplex (fun i j k l => (delta i j k l).all admissible) = true := by
  decide +kernel

lemma shadow_empty {i j k l : ℕ} (h : 6 ≤ i+j+k+l) : shadow i j k l = [] := by
  rw [shadow,rest,tiny2 (by omega : 4 ≤ i+(j-1)+k+(l-1)),tiny2 (by omega : 4 ≤ i+j+(k-2)+l)]
  rfl

lemma delta_pos : Pos (run delta []) := by
  intro i j k l
  apply good_start
  by_cases hs : i+j+k+l<7
  · exact at_simplex pass_delta hs
  rw [delta,short11 (by omega : 7 ≤ i+j+k+l),shadow_empty (by omega : 6 ≤ i+j+k+l),
    shadow_empty (by omega : 6 ≤ i+j+k+(l-1))]
  rfl

lemma value_shadow : run shadow [] = -Q (run pay2 []) := by
  have h := decompose emptyStates pay2
  have e : run emptyStates [] = 0 := by rfl
  rw [e] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma value_delta :
    run delta [] = (3:ℝ) • run tab11 [] + (2:ℝ) • Q (run pay2 []) + m3 (Q (run pay2 [])) := by
  have e (i j k l : ℕ) : eval (frame []) (shadow i j k l) =
      -(Q (run pay2 []) i j k l) :=
    congrFun (congrFun (congrFun (congrFun value_shadow i) j) k) l
  funext i j k l
  change eval (frame []) (delta i j k l) = _
  rw [delta,eval_norm,eval_append,eval_append,eval_times,eval_times,eval_times,only_live,e,e]
  simp only [Pi.add_apply,Pi.smul_apply,m3,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast,
    neg_smul,smul_neg,neg_neg]
  rfl

end DebSokal.Four.Charge
