module

public import Myers.SamplingChecker

@[expose] public section

namespace Myers.Sampling

def lt6 (f : Fin 6 → Fin 6) : Rel (Fin 6) := fun i j => Nat.blt (f i).val (f j).val

def runFast (b : Book) (c : Row) (p : Fin 6 → Fin 6) : ℤ :=
  b.words.foldr (fun w z => value c (lt6 (read w.1)) (lt6 (p ∘ read w.1)) + z) 0

theorem lt6_eq (f : Fin 6 → Fin 6) : lt6 f = compareAt f := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp [lt6, compareAt, Nat.blt_eq]

theorem runFast_eq (b : Book) (c : Row) (p : Fin 6 → Fin 6) :
    runFast b c p = run b c p := by
  unfold runFast run
  simp only [lt6_eq]
  induction b.words with
  | nil => rfl
  | cons a l ih => simp [List.foldr, ih, raw]

end Myers.Sampling
