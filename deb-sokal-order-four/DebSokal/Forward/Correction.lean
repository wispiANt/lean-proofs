module

public import DebSokal.Forward.Square

/-!
# A certificate with two square corrections

Split the empty-list evaluation into a residual and the two square corrections. Check each
of the three underlying forms on the finite simplex. With the transition checks and
support bounds this proves the coefficient inequality on every positive root list.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four.Fwd

def remnant (F P R : States) (i j k l : ℕ) : Form :=
  norm (rest F P i j k l ++
    times (-((i:ℤ)*k)) (R (i-1) j (k-1) l) ++
    times ((j:ℤ)*(↑(j-1:ℕ))) (R i (j-2) k l))

def pass (F P R : States) (i j k l : ℕ) : Bool :=
  (P i j k l).all admissible && (R i j k l).all admissible &&
  (remnant F P R i j k l).all admissible

lemma split_up (F P R : States) :
    run F [] = (run (remnant F P R) [] + Q (run R [])) + Four.Q (run P []) := by
  rw [decompose F P]
  congr 1
  funext i j k l
  simp only [run,remnant,eval_norm,eval_append,eval_times,
    Q,m0,m1,m2,Pi.add_apply,Pi.sub_apply,show j-1-1=j-2 by omega]
  funext p q r s
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_neg,Int.cast_mul,
    Int.cast_natCast]
  ring

lemma proves {F P R : States} (hF : Short F) (hP : Tiny P) (hR : Tiny R)
    (ha : simplex (pass F P R) = true) (hs : simplex (okStep F) = true)
    (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Good (run F l 0 0 0 0) := by
  have h (i j k m) : ((P i j k m).all admissible = true ∧ (R i j k m).all admissible = true) ∧
      (remnant F P R i j k m).all admissible = true := by
    by_cases t : i+j+k+m < 7
    · have u := at_simplex ha t; simpa only [pass,Bool.and_eq_true] using u
    rw [hP (by omega : 4 ≤ i+j+k+m),hR (by omega : 4 ≤ i+j+k+m),
      remnant,rest,hF (by omega : 7 ≤ i+j+k+m),
      hP (by omega : 4 ≤ i+(j-1)+k+(m-1)),hP (by omega : 4 ≤ i+j+(k-2)+m),
      hR (by omega : 4 ≤ i-1+j+(k-1)+m),hR (by omega : 4 ≤ i+(j-2)+k+m)]
    exact ⟨⟨rfl,rfl⟩,rfl⟩
  have p : Pos (run P []) := fun i j k m => good_start (h i j k m).1.1
  have q : Pos (run R []) := fun i j k m => good_start (h i j k m).1.2
  have t : Pos (run (remnant F P R) []) := fun i j k m => good_start (h i j k m).2
  have hr : ∀ a ∈ l.reverse, 0 < a := by simpa only [List.mem_reverse] using hl
  rw [follow hF hs l,split_up F P R,iter_add,iter_add]
  exact (((t.iterating _ hr 0 0 0 0).add (square_sum q _ hr)).add (Four.square_sum p _ hr)).good

end DebSokal.Four.Fwd
