module

public import DebSokal.Reversed.Linear.Mark
public import DebSokal.Reversed.Corrections

/-!
# The two exceptional states of the linear bound

At (0, 1, 0, 1) and (0, 1, 0, 2), set aside two copies each of the point determinants on
columns 0123 and 0124. Check the remaining offset terms and the increment terms augmented
by the marked contribution on columns 1234.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four.MarkTen

def takeAt (i j k l : ℕ) : Prop := i = 0 ∧ j = 1 ∧ k = 0 ∧ (l = 1 ∨ l = 2)
instance (i j k l : ℕ) : Decidable (takeAt i j k l) := by unfold takeAt; infer_instance

def reserve (i j k l : ℕ) : Form :=
  if takeAt i j k l then [((0,4,8,12),2),((0,4,8,16),2)] else []

def cost (i j k l : ℕ) : Form :=
  if takeAt i j k l then [((4,8,12,16),2)] else []

def spare (i j k l : ℕ) : Form :=
  norm (rest tab10 pay1 i j k l ++ times (-1) (reserve i j k l))

def covered (i j k l : ℕ) : Form :=
  norm ((tab01 i j k l).filter (fun t => live t.1) ++ times (i:ℤ) (cost (i-1) j k l))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
lemma tests : simplex (fun i j k l =>
    (spare i j k l).all admissible && (covered i j k l).all admissible) = true := by
  decide +kernel

lemma checks (i j k l : ℕ) :
    (spare i j k l).all admissible = true ∧ (covered i j k l).all admissible = true := by
  by_cases h : i+j+k+l < 7
  · have u := at_simplex tests h; rwa [Bool.and_eq_true] at u
  have hr : ¬takeAt i j k l := by unfold takeAt; omega
  have hc : ¬takeAt (i-1) j k l := by unfold takeAt; omega
  rw [spare,reserve,ite_eq_right hr,rest,short10 (by omega : 7 ≤ i+j+k+l),
    tiny1 (by omega : 4 ≤ i+(j-1)+k+(l-1)),tiny1 (by omega : 4 ≤ i+j+(k-2)+l),
    covered,cost,ite_eq_right hc,short01 (by omega : 7 ≤ i+j+k+l)]
  exact ⟨rfl,rfl⟩

lemma spare_pos : Pos (run (rest tab10 pay1) [] - run reserve []) := by
  intro i j k l
  have h := good_start (checks i j k l).1
  simpa only [spare,eval_norm,eval_append,eval_times,Int.cast_neg,Int.cast_one,
    neg_one_smul,run,Pi.sub_apply,sub_eq_add_neg] using h

lemma covered_pos : Pos (run tab01 [] + m0 (run cost [])) := by
  intro i j k l
  have h := good_start (checks i j k l).2
  simpa only [covered,eval_norm,eval_append,eval_times,Int.cast_natCast,
    only_live,run,Pi.add_apply,m0] using h

end DebSokal.Four.MarkTen
