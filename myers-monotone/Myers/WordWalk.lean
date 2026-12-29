module

public import Myers.WordPacked

@[expose] public section

/-! Specialize the insertion recursion to primitive natural operations. -/
namespace Myers.Word.Packed
noncomputable section

def raised (x : ℕ) (q : List ℕ) :=
  @List.rec _ (fun _ => List ℕ) [] (fun y _ t =>
    (bif Nat.ble x y then Nat.succ y else y)::t) q

theorem raised_eq (x : ℕ) (q : List ℕ) : q.map (raise x) = raised x q := by
  induction q with
  | nil => rfl
  | cons y q ih =>
    rw [List.map_cons, ih]
    change _ = (bif Nat.ble x y then Nat.succ y else y)::raised x q
    cases h : Nat.ble x y with
    | true => simp at h; simp [raise,h]
    | false => simp [Bool.eq_false_iff] at h; simp [raise,h.not_ge]

def walk (live : ℕ → Check) (finish : Check) (ss : Slots) (d : ℕ) :
    List ℕ → ℕ → List ℕ → Bool :=
  @Nat.rec (fun _ => List ℕ → ℕ → List ℕ → Bool)
    (fun q _ _ => !live 0 q || finish q)
    (fun n step q start extra =>
      !live (Nat.succ n) q || (finish q && ss.all fun s =>
        Nat.blt s.1 start || each (fun x =>
          step ((raised x q).insertIdx (Nat.add s.1 extra.length) x) s.1 (s.2::extra))
          (Nat.succ (Nat.sub (upto s.2 extra) (below s.2 extra))) (Nat.add s.2 (below s.2 extra)))) d

theorem visit_eq (live : ℕ → Check) (finish : Check) (ss : Slots) (d : ℕ) :
    visit live finish ss d = walk live finish ss d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext q i a
    have he (x y : ℕ) : decide (x < y) = Nat.blt x y := by
      apply Bool.eq_iff_iff.mpr
      simp
    simp only [visit, ih, raised_eq, he]
    rfl

end
end Myers.Word.Packed
