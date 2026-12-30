module

public import Spanning.Internal
public import Spanning.Dual

@[expose] public section
namespace Spanning
variable {n k : Nat} {T : Digraph n} {M : List (Fin n × Fin n)}

/-- Sum the upper bounds across the pairs, recording the equality case
without subtracting from k. -/
private theorem pair_saturation (a b : Fin n → Nat)
    (limit : ∀ e ∈ M, a e.1 + b e.2 < k) :
    ((M.map Prod.fst).map a).sum + ((M.map Prod.snd).map b).sum + M.length ≤ k * M.length ∧
    (((M.map Prod.fst).map a).sum + ((M.map Prod.snd).map b).sum + M.length = k * M.length →
      ∀ e ∈ M, a e.1 + b e.2 + 1 = k) := by
  induction M with
  | nil => simp
  | cons i L ih =>
    obtain ⟨le,sat⟩ := ih (fun e he => limit e (List.mem_cons_of_mem _ he))
    have head := limit i (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    refine ⟨by omega,?_⟩
    intro eq e he
    rcases List.mem_cons.mp he with rfl|h
    · omega
    · exact sat (by omega) e h

/-- The two induced tournaments account for all k(k−1) available units.
Hence each matched pair attains its bound and both local estimates are exact. -/
theorem matched_sum (t : Tournament T) (len : M.length = k)
    (nx : (M.map Prod.fst).Nodup) (ny : (M.map Prod.snd).Nodup)
    (p q : Fin n → Nat)
    (low : ∀ e ∈ M, entries (rev T) (M.map Prod.fst) e.1 ≤ p e.1 ∧
      entries T (M.map Prod.snd) e.2 ≤ q e.2)
    (upper : ∀ e ∈ M, p e.1 + q e.2 < k) :
    ∀ e ∈ M, p e.1 + q e.2 = k-1 ∧ entries (rev T) (M.map Prod.fst) e.1 = p e.1 ∧
      entries T (M.map Prod.snd) e.2 = q e.2 := by
  let a := entries (rev T) (M.map Prod.fst)
  let b := entries T (M.map Prod.snd)
  have limit (e) (he : e ∈ M) : a e.1 + b e.2 < k :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (low e he).1 (low e he).2) (upper e he)
  have sx := internal_count (rev_tournament t) nx
  have sy := internal_count t ny
  simp only [List.length_map,len] at sx sy
  have total : ((M.map Prod.fst).map a).sum + ((M.map Prod.snd).map b).sum +
      M.length = k * M.length := by
    rw [len]
    unfold a b
    omega
  intro e he
  have eq := (pair_saturation a b limit).2 total e he
  unfold a b at eq
  have := upper e he
  obtain ⟨first,second⟩ := low e he
  omega

end Spanning
