module

public import Myers.SamplingGrouped
public import Myers.SamplingFast

@[expose] public section

open Finset
namespace Myers.Sampling.Grouped

abbrev Layout := Draw (Fin 6) → Draw (Fin 6)

theorem read_encode (v : Draw (Fin 6)) : read (encode v) = v := by
  funext i
  apply Fin.ext
  change ((encode v >>> (3*i.val)) % 8) % 6 = (v i).val
  simp only [Nat.shiftRight_eq_div_pow, encode]
  fin_cases i <;> norm_num <;> omega

def merge : ℕ → List ℕ → List ℕ → List ℕ
  | 0, a, b => a ++ b
  | _+1, [], b => b
  | _+1, a, [] => a
  | n+1, a::l, b::r => if Nat.ble a b then a :: merge n l (b::r)
      else b :: merge n (a::l) r

theorem merge_perm (n : ℕ) (a b : List ℕ) : List.Perm (merge n a b) (a++b) := by
  induction n generalizing a b with
  | zero => simp [merge]
  | succ n ih =>
    cases a with
    | nil => simp [merge]
    | cons x a =>
      cases b with
      | nil => simp [merge]
      | cons y b =>
        rw [merge]
        split
        · exact List.Perm.cons _ (ih _ _)
        · exact (List.Perm.cons _ (ih _ _)).trans List.perm_middle.symm

def sort : ℕ → List ℕ → List ℕ
  | 0, l => l
  | n+1, l =>
    let k := l.length / 2
    merge l.length (sort n (l.take k)) (sort n (l.drop k))

theorem sort_perm (n : ℕ) (l : List ℕ) : List.Perm (sort n l) l := by
  induction n generalizing l with
  | zero => simp [sort]
  | succ n ih =>
    rw [sort]
    refine (merge_perm _ _ _).trans ?_
    refine ((ih _).append (ih _)).trans ?_
    rw [List.take_append_drop]

def groups (b : Book) (s : Layout) : List ℕ :=
  sort 10 (b.words.map fun w => encode (s (read w.1)))

def expands (b : Book) (s : Layout) (m : ℕ) (L : List ℕ) : Bool :=
  groups b s == L.flatMap (List.replicate m)

theorem listSum {α : Type*} (L : List α) (f : α → ℤ) :
    L.foldr (fun i acc => f i + acc) 0 = (L.map f).sum := by
  induction L <;> simp_all

theorem flatSum (L : List ℕ) (m : ℕ) (g : ℕ → ℤ) :
    ((L.flatMap (List.replicate m)).map g).sum = m * (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a l h =>
    rw [List.flatMap_cons, List.map_append,List.sum_append, h, List.map_replicate,
        List.sum_replicate, nsmul_eq_mul,List.map_cons,List.sum_cons,mul_add]

def weighted (m : ℕ) (L : List ℕ) (f : Draw (Fin 6) → ℤ) : ℤ :=
  m * L.foldr (fun i acc => f (read i) + acc) 0

theorem regroup {b : Book} {s : Layout} {m : ℕ} {L : List ℕ} (h : expands b s m L)
    (f : Draw (Fin 6) → ℤ) :
    weighted m L f = ∑ p : Perm, f (s p) := by
  let g := fun i => f (read i)
  have hp : List.Perm (L.flatMap (List.replicate m))
      (b.words.map fun w => encode (s (read w.1))) := by
    rw [← (show groups b s = L.flatMap (List.replicate m) from eq_of_beq h)]
    exact sort_perm _ _
  have he := (hp.map g).sum_eq
  rw [flatSum, List.map_map] at he
  simp only [g,Function.comp_def,read_encode] at he
  unfold weighted
  rw [listSum L g]
  exact he.trans (b.sum_eq _ _ (fun _ => rfl)).symm

end Myers.Sampling.Grouped
