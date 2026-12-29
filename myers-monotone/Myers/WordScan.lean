module

public import Myers.WordPacked

@[expose] public section

/-! Compute each prefix's two neighbour counts once, then share them
among all gap scans. No assumptions on the input list are needed. -/
namespace Myers.Word.Packed
noncomputable section

abbrev Marks := List (ℕ × ℕ × ℕ)

def marks (pre q : List ℕ) : Marks :=
  @List.rec _ (fun _ => List ℕ → Marks) (fun _ => [])
    (fun y _ t l => (y,l.countP (fun z => Nat.blt z y),l.countP (Nat.blt y))::t (y::l)) q pre

def markedScan (lo hi r i m : ℕ) (ys : Marks) : Slots :=
  @List.rec _ (fun _ => ℕ → ℕ → Slots) (fun _ _ => [])
    (fun y _ t j v =>
      let u := Nat.add v (bif Nat.blt y.1 r then y.2.1 else y.2.2)
      let rest := t (Nat.succ j) u
      bif Nat.blt lo u && Nat.ble u hi then (Nat.succ j,r)::rest else rest) ys i m

private theorem blt_iff (x y : ℕ) : Nat.blt x y = decide (x < y) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem scan_eq (lo hi r : ℕ) (pre : List ℕ) (i m : ℕ) (q : List ℕ) :
    scan lo hi r pre i m q = markedScan lo hi r i m (marks pre q) := by
  induction q generalizing pre i m with
  | nil => rfl
  | cons y q ih =>
    let v := Nat.add m (bif Nat.blt y r then pre.countP (fun z => Nat.blt z y)
      else pre.countP (Nat.blt y))
    change _ = bif Nat.blt lo v && Nat.ble v hi then
      (i+1,r)::markedScan lo hi r (i+1) v (marks (y::pre) q)
      else markedScan lo hi r (i+1) v (marks (y::pre) q)
    have hh : v = m + contribution r y pre := by
      have he : Nat.blt y = fun z => decide (y < z) := funext (blt_iff y)
      simp only [v, he, blt_iff, contribution, Bool.cond_decide]
      rfl
    simp only [hh, scan, ih]
    cases he : Nat.blt lo (m + contribution r y pre) && Nat.ble (m + contribution r y pre) hi with
    | true =>
      simp at he
      simp [he]
    | false =>
      have he' : ¬(lo < m + contribution r y pre ∧ m + contribution r y pre ≤ hi) := by
        intro hh; apply Bool.eq_false_iff.mp he; simp [hh]
      simp [he']

theorem positions_eq (t : ℕ) (p : List ℕ) :
    positions t p = (List.range (p.length+1)).flatMap fun r =>
      markedScan (t.choose 2) ((t+1).choose 2) r 0 0 (marks [] p) := by
  simp only [positions, slots, scan_eq]

end
end Myers.Word.Packed
