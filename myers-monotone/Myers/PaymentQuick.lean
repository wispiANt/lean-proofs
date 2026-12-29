module

public import Myers.WordJoin

@[expose] public section

/-! Boolean evaluation of the terminal scoring recurrence. -/
namespace Myers.Payment
noncomputable section

def comparable (v w : Profile) : Bool :=
  Nat.ble v.a w.a && Nat.ble v.b w.b && Nat.ble v.r w.r && Nat.ble v.s w.s &&
  (!Nat.beq v.a w.a || Nat.beq v.r w.r) && (!Nat.beq v.b w.b || Nat.beq v.s w.s)

theorem comparable_iff (v w : Profile) : comparable v w = true ↔ Compatible v w := by
  simp [comparable, Compatible, Bool.eq_false_iff, imp_iff_not_or, and_assoc]

def consider (f : ℕ → ℕ) (u : Profile → ℕ) (v : Profile) (e : Entry) (t : ℕ) : ℕ :=
  bif comparable v e.1 then
    let x := Nat.sub (Nat.add e.2 (f e.1.m)) (u e.1)
    bif Nat.ble t x then x else t
  else t

def quickNet (f : ℕ → ℕ) (u : Profile → ℕ) (v : Profile) (opts : Table) : ℕ :=
  @List.rec _ (fun _ => ℕ) (baseline f u v) (fun e _ t => consider f u v e t) opts

theorem net_eq (f : ℕ → ℕ) (u : Profile → ℕ) (v : Profile) (opts : Table) :
    net f u v opts = quickNet f u v opts := by
  induction opts with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨w,z⟩ := e
    rw [net, ih]
    change _ = consider f u v (w,z) (quickNet f u v es)
    cases h : comparable v w with
    | false =>
      rw [ite_eq_right (by simp [← comparable_iff, h])]
      simp [consider, h]
    | true =>
      rw [ite_eq_left ((comparable_iff _ _).mp h)]
      simp only [consider, h, Bool.cond_true]
      change _ = bif Nat.ble (quickNet f u v es) (z + f w.m - u w) then z + f w.m - u w else quickNet f u v es
      cases h' : Nat.ble (quickNet f u v es) (z + f w.m - u w) with
      | true => exact max_eq_right (by simpa using h')
      | false => exact max_eq_left (by simp [Bool.eq_false_iff] at h'; exact h'.le)

def quickScores (h : ℕ) (opts : Table) (l : List ℕ) : ℕ :=
  @List.rec _ (fun _ => ℕ) 0 (fun x a t =>
    Nat.add (quickNet (Word.credit h (h+2)) (unit (h+2) x a) (profile x a) opts) t) l

theorem scores_eq (h : ℕ) (opts : Table) (l : List ℕ) : scores h opts l = quickScores h opts l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [scores, net_eq, ih]
    rfl

theorem terminal_eq (h : ℕ) : terminal h = fun q =>
    excludes ((h+2).choose 2) (table h) q.reverse &&
      Nat.ble (quickScores h (table h) q.reverse) (Word.target h (h+2)) := by
  funext q
  apply Bool.eq_iff_iff.mpr
  simp [terminal, scores_eq]

end
end Myers.Payment
