module

public import Recht.Basic
public import Recht.Words

@[expose] public section

open Matrix Zhang Finset
open scoped MatrixOrder ComplexOrder
namespace Recht.Four
noncomputable section
open Recht.Four.Tree
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable (X : Letter → Mat d K)

def word (w : Word) := (w.map X).prod
def ev (p : Poly) := (p.map fun (w,z) => (z : ℝ) • word X w).sum

def readTree : Tree → Mat d K
  | tip => 0
  | node z a b c d => (z : ℝ) • 1 + X 0 * readTree a + X 1 * readTree b +
      X 2 * readTree c + X 3 * readTree d

lemma read_put (w : Word) (z : Int) (T : Tree) :
    readTree X (put w z T) = (z : ℝ) • word X w + readTree X T := by
  induction w generalizing T with
  | nil =>
    cases T <;> simp [put,readTree,word,add_smul]
    abel
  | cons i w ih =>
    fin_cases i <;> cases T <;>
      simp [put,readTree,ih,word,mul_add,mul_smul_comm] <;> abel

lemma read_blank (T : Tree) (h : blank T = true) : readTree X T = 0 := by
  induction T with
  | tip => rfl
  | node v a b c d ha hb hc hd =>
    simp only [blank,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl,ea⟩,eb⟩,ec⟩,ed⟩ := h
    simp [readTree,ha ea,hb eb,hc ec,hd ed]

lemma checked (p : Poly) (h : blank (collect p) = true) : ev X p = 0 := by
  rw [← read_blank X _ h]
  clear h
  induction p with
  | nil => simp [ev,collect,readTree]
  | cons a p ih =>
    -- The residual tree may be nonzero.
    rcases a with ⟨w,z⟩
    simp only [collect,List.foldr_cons,read_put,ev,List.map_cons,List.sum_cons] at *
    rw [ih]

lemma ev_append (p q : Poly) : ev X (p ++ q) = ev X p + ev X q := by
  simp [ev]

lemma ev_flat {n : ℕ} (f : Fin n → Poly) :
    ev X ((List.finRange n).flatMap f) = ∑ i, ev X (f i) := by
  rw [Fin.sum_univ_def]
  generalize List.finRange n = l
  induction l <;> simp_all [ev_append,ev]

lemma ev_map {α : Type*} (l : List α) (f : α → Word × Int) :
    ev X (l.map f) = (l.map fun a => ((f a).2 : ℝ) • word X (f a).1).sum := by
  simp [ev,Function.comp_def]

lemma ev_middle (a b : Word) (c : Int) (p : Poly) :
    ev X (p.map fun (w,z) => (a ++ w ++ b,c*z)) =
      (c : ℝ) • (word X a * ev X p * word X b) := by
  induction p with
  | nil => simp [ev]
  | cons q p ih =>
    rcases q with ⟨w,z⟩
    simp only [List.map_cons,ev,List.sum_cons] at *
    rw [ih]
    simp only [word,List.map_append,List.prod_append,Int.cast_mul,mul_add,add_mul,
      mul_smul_comm,smul_mul_assoc,smul_add,smul_smul]

lemma word_rev (h : ∀ i, (X i)ᴴ = X i) (w : Word) :
    word X w.reverse = (word X w)ᴴ := by
  induction w with
  | nil => simp [word]
  | cons i w ih =>
    simp only [word,List.reverse_cons,List.map_append,List.map_cons,List.prod_append,
      List.prod_cons,List.map_nil,List.prod_nil,conjTranspose_mul,h,mul_one] at *
    rw [ih]

def quad (m : Ix → Ix → ℝ) (W : Ix → Mat d K) (Y : Mat d K) :=
  ∑ a, ∑ b, m a b • ((W a)ᴴ * Y * W b)

lemma ev_gram (h : ∀ i, (X i)ᴴ = X i) (M : Table) (i : Letter) (p : Poly) :
    ev X (gram M i p) =
      quad (fun a b => (entry M a b : ℝ)) (fun a => word X (basis i a)) (ev X p) := by
  simp only [gram,ev_flat,ev_middle,word_rev X h,quad]

lemma ev_expand (w : Word) (z : Int) :
    ev X (expand w z) = (z : ℝ) • word (fun i => 1 + X i) w := by
  induction w with
  | nil => simp [expand,ev,word]
  | cons i w ih =>
    have h (p : Poly) : ev X (p.map fun (v,x) => (i::v,x)) = X i * ev X p := by
      simpa [word] using ev_middle X [i] [] 1 p
    rw [expand,ev_append,h,ih]
    simp [word,add_mul,smul_add,mul_smul_comm]

lemma ev_distinct (z : Int) : ev X (distinct z) =
    (z : ℝ) • F₄ (fun i => 1 + X i) := by
  simp only [distinct,indices,ev_flat,F₄,smul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  split <;> simp [ev_expand,word,mul_assoc,show ev X [] = 0 by simp [ev]]
