module

public import Myers.WordDigits
public import Myers.WordBranches

@[expose] public section

/-! All 32 possible endpoint ranks in one natural number.
The update is valid even for repeated letters. A fallback gives equality
on unrestricted inputs, avoiding range conditions in search proofs. -/
namespace Myers.Word.Packed
open Digits
noncomputable section

structure State where
  lower : ℕ
  upper : ℕ
  ends : ℕ
  peak : ℕ
  score : ℕ

def advance (f : ℕ → ℕ) (x : ℕ) (s : State) : State :=
  let a := read s.lower x
  let b := read s.upper x
  let v := read s.ends x
  let l := mask (Nat.succ x)
  let h := Nat.sub (mask 32) l
  ⟨Nat.add s.lower h, Nat.add s.upper (mask x),
    Nat.add s.ends (Nat.add (Nat.mul a h) (Nat.mul b l)),
    bif Nat.blt s.peak v then v else s.peak, Nat.add s.score (f v)⟩

def compute (f : ℕ → ℕ) (l : List ℕ) : State :=
  @List.rec _ (fun _ => State) ⟨0,0,0,0,0⟩ (fun x _ s => advance f x s) l

def expected (f : ℕ → ℕ) (l : List ℕ) : State :=
  ⟨pack 32 (fun x => l.countP (· < x)), pack 32 (fun x => l.countP (x < ·)),
    pack 32 (fun x => triples x l), (stats f l).1, (stats f l).2⟩

theorem triples_bound (x : ℕ) (l : List ℕ) : triples x l ≤ l.length.choose 2 := by
  induction l with
  | nil => simp [triples]
  | cons y l ih =>
    rw [triples, List.length_cons, Nat.choose_succ_succ l.length 1, Nat.choose_one_right,
      Nat.add_comm l.length]
    refine Nat.add_le_add ih ?_
    unfold contribution
    split <;> exact List.countP_le_length

private theorem lower_step (x : ℕ) (hx : x < 32) (l : List ℕ) :
    pack 32 (fun y => (x::l).countP (· < y)) =
    pack 32 (fun y => l.countP (· < y)) + (mask 32 - mask (x+1)) := by
  rw [← high 32 (x+1) hx, ← Digits.add]
  congr 1
  funext y
  simp [List.countP_cons]

private theorem upper_step (x : ℕ) (hx : x < 32) (l : List ℕ) :
    pack 32 (fun y => (x::l).countP (y < ·)) =
    pack 32 (fun y => l.countP (y < ·)) + mask x := by
  rw [← low 32 x hx.le, ← Digits.add]
  congr 1
  funext y
  simp [List.countP_cons]

private theorem ends_step (x : ℕ) (hx : x < 32) (l : List ℕ) :
    pack 32 (fun y => triples y (x::l)) =
    pack 32 (fun y => triples y l) +
      (l.countP (· < x) * (mask 32 - mask (x+1)) + l.countP (x < ·) * mask (x+1)) := by
  rw [← high 32 (x+1) hx, ← low 32 (x+1) hx, ← scale, ← scale, ← Digits.add, ← Digits.add]
  congr 1
  funext y
  by_cases h : x < y
  · simp [triples, contribution, h, show ¬y < x+1 by omega]
  · simp [triples, contribution, h, show y < x+1 by omega]

theorem compute_correct (f : ℕ → ℕ) (l : List ℕ) (hn : l.length < 32)
    (hl : ∀ x ∈ l, x < 32) : compute f l = expected f l := by
  induction l with
  | nil =>
    change State.mk 0 0 0 0 0 = _
    simp [expected, stats, triples, Digits.zero]
  | cons x l ih =>
    have hx := hl x List.mem_cons_self
    rw [List.length_cons] at hn
    change advance f x (compute f l) = _
    rw [ih (by omega) (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
    have hc : ∀ p : ℕ → Bool, l.countP p < 1024 :=
      fun p => lt_of_le_of_lt List.countP_le_length (by omega)
    have ht : ∀ y, triples y l < 1024 := fun y =>
      lt_of_le_of_lt ((triples_bound y l).trans
        (Nat.choose_le_choose 2 (show l.length ≤ 31 by omega))) (by decide)
    have hm : (bif Nat.blt (stats f l).1 (triples x l) then triples x l else (stats f l).1) =
        max (stats f l).1 (triples x l) := by
      cases h : Nat.blt (stats f l).1 (triples x l) with
      | false =>
        simp [Bool.eq_false_iff] at h
        exact (max_eq_left h).symm
      | true =>
        simp at h
        exact (max_eq_right h.le).symm
    simp only [advance, expected, stats, lower_step x hx, upper_step x hx, ends_step x hx,
      lookup 32 (fun y => l.countP (· < y)) x hx (fun _ => hc _),
      lookup 32 (fun y => l.countP (y < ·)) x hx (fun _ => hc _),
      lookup 32 (fun y => triples y l) x hx ht, hm]
    rfl

def safe (f : ℕ → ℕ) (l : List ℕ) : ℕ × ℕ :=
  bif Nat.blt l.length 32 && l.all (fun x => Nat.blt x 32) then
    let s := compute f l
    (s.peak, s.score)
  else stats f l

theorem safe_eq (f : ℕ → ℕ) (l : List ℕ) : safe f l = stats f l := by
  unfold safe
  cases h : Nat.blt l.length 32 && l.all (fun x => Nat.blt x 32) with
  | false => rfl
  | true =>
    simp at h
    rw [compute_correct f l h.1 h.2]
    rfl

def quickLive (f : ℕ → ℕ) (hi target budget gain left : ℕ) (q : List ℕ) : Bool :=
  let s := safe f q.reverse
  Nat.ble s.1 hi && Nat.blt (Nat.sub target s.2) (Nat.add budget (Nat.mul left gain))

def quickFinish (f : ℕ → ℕ) (target budget : ℕ) (K : Check) (q : List ℕ) : Bool :=
  Nat.ble budget (Nat.sub target (safe f q.reverse).2) || K q

theorem live_eq (f : ℕ → ℕ) (hi target budget gain : ℕ) :
    live f hi target budget gain = quickLive f hi target budget gain := by
  funext left q
  apply Bool.eq_iff_iff.mpr
  simp [live, quickLive, safe_eq]

theorem finish_eq (f : ℕ → ℕ) (target budget : ℕ) (K : Check) :
    finish f target budget K = quickFinish f target budget K := by
  funext q
  apply Bool.eq_iff_iff.mpr
  simp [finish, quickFinish, safe_eq]

end
end Myers.Word.Packed

namespace Myers.Word.Packed
noncomputable section

theorem first_eq (h B t : ℕ) (K : Check) (p : List ℕ) :
    firstInsertion h B t K p = fun s =>
      visit (quickLive (credit h (t+1)) ((t+1).choose 2) (target h (t+1)) B
          (weight h (t+1) * (t-1)))
        (quickFinish (credit h (t+1)) (target h (t+1)) B K)
        (positions t p) (maxSize h (t+1) - p.length - 1)
        ((p.map (raise s.2)).insertIdx s.1 s.2) s.1 [s.2] := by
  funext s
  rw [firstInsertion, endCheck, live_eq, finish_eq]

theorem level_eq (h t N B : ℕ) (K : Check) :
    level h t N B K = fun p =>
      visit (quickLive (credit h (t+1)) ((t+1).choose 2) (target h (t+1)) B
          (weight h (t+1) * (t-1)))
        (quickFinish (credit h (t+1)) (target h (t+1)) B K)
        (positions t p) (N - p.length) p 0 [] := by
  funext p
  rw [level, check, live_eq, finish_eq]; rfl

theorem listed_eq (ps : List (List ℕ)) : listed ps = fun p => ps.contains p := by
  funext p
  exact (List.contains_eq_mem p ps).symm

end
end Myers.Word.Packed
