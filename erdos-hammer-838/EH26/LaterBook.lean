module

public import EH26.LaterPacket

/-! Finite enumeration of possible records. In each old tree only
a bounded number of the records can have positive weight. -/

@[expose] public section
noncomputable section
namespace EH26.Later
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process Laws
open scoped Classical
variable {X : Type}

open Geo.Words.Game.Render (unique distinct)

abbrev Record (X : Type) := X × List X
def entries (r : Record X) : List X := r.1 :: r.2

def seqs (xs : List X) : Nat → List (List X)
  | 0 => [[]]
  | n+1 => [] :: grid xs (seqs xs n) List.cons

def all (xs : List X) (B : Nat) := grid xs (seqs xs B) Prod.mk
def budget (B : Nat) := (all (List.range B) B).length
def book (xs : List X) (B : Nat) (Q : Record X → Prop) :=
  (unique (all xs B)).filter fun r => decide (Q r)

variable {xs ys : List X} {B : Nat} {r : Record X} {Q : Record X → Prop}

theorem listed (len : (entries r).length ≤ B) (sub : entries r ⊆ xs) :
    r ∈ all xs B := by
  have a (ys : List X) (n : Nat) (h : ys.length ≤ n) (b : ys ⊆ xs) : ys ∈ seqs xs n := by
    induction n generalizing ys with
    | zero => rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)]; exact List.mem_cons_self
    | succ n ih =>
      cases ys with
      | nil => exact List.mem_cons_self
      | cons y ys =>
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,b List.mem_cons_self,
          List.mem_map.mpr ⟨ys,ih ys (Nat.le_of_succ_le_succ h)
            (fun _ m => b (List.mem_cons_of_mem _ m)),rfl⟩⟩)
  exact List.mem_flatMap.mpr ⟨_,sub List.mem_cons_self,List.mem_map.mpr
    ⟨r.2,a _ _ (Nat.le_trans (Nat.le_succ _) len) (fun _ h => sub (List.mem_cons_of_mem _ h)),rfl⟩⟩

theorem limit (m : xs.length ≤ B) : (all xs B).length ≤ budget B := by
  have b (n : Nat) : (seqs xs n).length ≤ (seqs (List.range B) n).length := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      simp only [seqs,List.length_cons,grid_len,List.length_range]
      exact Nat.succ_le_succ (Nat.mul_le_mul m ih)
  simp only [budget,all,grid_len,List.length_range]
  exact Nat.mul_le_mul m (b B)

theorem member (len : (entries r).length ≤ B) (sub : entries r ⊆ xs) (q : Q r) :
    r ∈ book xs B Q :=
  List.mem_filter.mpr ⟨((distinct _).2 _).mpr (listed len sub),decide_eq_true q⟩

theorem valid (m : r ∈ book xs B Q) : Q r := of_decide_eq_true (List.mem_filter.mp m).2

theorem one_le {Y : Type} {ys : List Y} {y : Y} (a : y ∈ ys) {f : Y → Rat}
    (p : ∀ z, 0 ≤ f z) : f y ≤ total ys f := by
  induction ys with
  | nil => contradiction
  | cons z ys ih =>
    rw [total]
    rcases List.mem_cons.mp a with rfl|a
    · have := total_nonneg ys f (fun _ _ => p _); grind
    have := p z
    have := ih a
    grind

theorem bounded {f : Record X → Rat} {v : Rat} (p : 0 ≤ v)
    (small : ys.length ≤ B)
    (length : ∀ r, Q r → (entries r).length ≤ B)
    (ok : ∀ r, Q r → entries r ⊆ ys → f r ≤ v)
    (zero : ∀ r, ¬ entries r ⊆ ys → f r = 0) :
    total (book xs B Q) f ≤ (budget B:Rat)*v := by
  let g (r : Record X) := decide (entries r ⊆ ys)
  have fix (rs : List (Record X)) : total rs f = total (rs.filter g) f := by
    induction rs with
    | nil => rfl
    | cons z rs ih =>
      by_cases h : entries z ⊆ ys
      · simp [total,g,h]; exact congrArg (f z + ·) ih
      · simp [total,g,h,zero z h,Rat.zero_add]; exact ih
  let rs := (book xs B Q).filter g
  have sub : rs ⊆ all ys B := by
    intro z hz
    obtain ⟨e,t⟩ := List.mem_filter.mp hz
    exact listed (length z (valid e)) (of_decide_eq_true t)
  have n : rs.Nodup := (((distinct _).1.filter _).filter _)
  have r := total_le rs f (fun _ => v) (fun z hz =>
    ok _ (valid (List.mem_filter.mp hz).1) (of_decide_eq_true (List.mem_filter.mp hz).2))
  rw [total_const] at r
  rw [fix]
  exact Rat.le_trans r (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (Nat.le_trans (Geo.cover n sub) (limit small))) p)

end EH26.Later
