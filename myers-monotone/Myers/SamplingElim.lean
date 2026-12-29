module

public import Myers.Psd

@[expose] public section

/-! Split the 72-dimensional Schur calculation at a checked intermediate
matrix. A zero pivot still has to pass the entire zero-row check. -/
namespace Myers.Psd

def advance : ℕ → ℤ → List (List ℤ) → Option (ℤ × List (List ℤ))
  | 0, prev, rs => some (prev,rs)
  | n+1, prev, (p :: x) :: rs =>
    if 0 < p then match elim p prev x rs with
      | some rs' => advance n p rs'
      | none => none
    else if p = 0 && x.all (· = 0) && x.length = rs.length then advance n prev rs else none
  | _, _, _ => none

theorem advance_sound {prev p : ℤ} {rs rs' : List (List ℤ)}
    {n k : ℕ} (h : advance n prev rs = some (p,rs'))
    (ht : psd k p rs' = true) : psd (k+n) prev rs = true := by
  induction n generalizing prev rs with
  | zero =>
    simp only [advance,Option.some.injEq,Prod.mk.injEq] at h
    rw [h.1,h.2]
    exact ht
  | succ n ih =>
    match rs with
    | [] => simp [advance] at h
    | [] :: _ => simp [advance] at h
    | (a::x) :: t =>
      simp only [advance] at h
      split_ifs at h with ha hb
      · cases he : elim a prev x t with
        | none => simp [he] at h
        | some b =>
          simp only [he] at h
          rw [Nat.add_succ,psd,ite_eq_left ha,he]
          exact ih h
      · rw [Nat.add_succ,psd,ite_eq_right ha, hb, Bool.true_and]
        exact ih h

end Myers.Psd
