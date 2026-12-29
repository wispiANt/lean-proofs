module

public import Myers.WordPacked

@[expose] public section

/-! Read the word in forward order, checking the packing preconditions
while updating the state. The slow branch keeps unrestricted semantics. -/
namespace Myers.Word.Packed
noncomputable section

def drive (f : ℕ → ℕ) (alt : ℕ × ℕ) (q : List ℕ) : ℕ → State → ℕ × ℕ :=
  @List.rec _ (fun _ => ℕ → State → ℕ × ℕ)
    (fun _ s => (s.peak,s.score))
    (fun x _ cont i s => bif Nat.blt i 31 && Nat.blt x 32 then
      cont (Nat.succ i) (advance f x s) else alt) q

theorem drive_eq (f : ℕ → ℕ) (q a : List ℕ) (ha : a.length < 32)
    (hb : ∀ x ∈ a, x < 32) :
    drive f (stats f (q.reverse ++ a)) q a.length (compute f a) =
      stats f (q.reverse ++ a) := by
  induction q generalizing a with
  | nil =>
    rw [compute_correct _ _ ha hb]
    rfl
  | cons x q ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    let alt := stats f (q.reverse ++ x::a)
    change (bif Nat.blt a.length 31 && Nat.blt x 32 then
      drive f alt q (x::a).length (compute f (x::a)) else alt) = alt
    cases h : Nat.blt a.length 31 && Nat.blt x 32 with
    | false => rfl
    | true =>
      simp at h
      apply ih
      · rw [List.length_cons]; omega
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hm
        · exact h.2
        · exact hb y hm

def front (f : ℕ → ℕ) (q : List ℕ) :=
  drive f (stats f q.reverse) q 0 ⟨0,0,0,0,0⟩

theorem front_eq (f : ℕ → ℕ) (q : List ℕ) : front f q = stats f q.reverse := by
  have h := drive_eq f q [] (by simp) (by simp)
  rw [List.append_nil] at h
  exact h

theorem live_front (f : ℕ → ℕ) (hi target budget gain : ℕ) :
    quickLive f hi target budget gain = fun left q =>
      let s := front f q
      Nat.ble s.1 hi && Nat.blt (Nat.sub target s.2) (Nat.add budget (Nat.mul left gain)) := by
  funext left q
  simp only [quickLive, safe_eq, front_eq]

theorem finish_front (f : ℕ → ℕ) (target budget : ℕ) (K : Check) :
    quickFinish f target budget K = fun q =>
      Nat.ble budget (Nat.sub target (front f q).2) || K q := by
  funext q
  simp only [quickFinish, safe_eq, front_eq]

end
end Myers.Word.Packed
