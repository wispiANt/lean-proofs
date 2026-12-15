module

public import LPY.Defs

@[expose] public section

/-!
# Cut balance

Every cycle enters a vertex set as often as it leaves it, so the same holds for any family of
cycles, counted arc by arc.
-/

namespace LPY

section Cut
variable {α : Type} (s : α → Bool)

def enters (e : α × α) : Bool := !s e.1 && s e.2
def exits (e : α × α) : Bool := s e.1 && !s e.2

private theorem accounting (es : List (α × α)) :
    es.countP (enters s) + (es.map Prod.fst).countP s =
    es.countP (exits s) + (es.map Prod.snd).countP s := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases h : s e.1 <;> cases h' : s e.2 <;>
      simp only [List.map_cons, List.countP_cons, enters, exits, h, h',
        Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, ite_false, ite_true] <;> omega
end Cut

variable {n : ℕ}

theorem cut_balance {G : Digraph n} (s : Fin n → Bool) (cs : List (Cycle G)) :
    (arcs cs).countP (enters s) = (arcs cs).countP (exits s) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨v, vs, ht, hh⟩ := c.cyclic
    have h := accounting s c.edges
    rw [ht, hh, List.countP_cons, List.countP_append, List.countP_cons,
        List.countP_nil, Nat.zero_add] at h
    change (c.edges ++ arcs cs).countP _ = (c.edges ++ arcs cs).countP _
    rw [List.countP_append, List.countP_append, ih, Nat.add_right_cancel h]

theorem valid_arc {G : Digraph n} (cs : List (Cycle G)) {e : Fin n × Fin n}
    (he : e ∈ arcs cs) : G.arc e.1 e.2 = true := by
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp he
  exact c.valid e hc

end LPY
