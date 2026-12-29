module

public import Mathlib

@[expose] public section

/-! Kernel check that an integer matrix is positive semidefinite (fraction-free elimination), with its
soundness proof. A symmetric matrix is given by the rows of its upper triangle. -/
namespace Myers.Psd
/-- one new row; `none` if a division is not exact -/
def rowOp (p prev a : Int) : List Int → List Int → Option (List Int)
  | b :: bs, x :: xs =>
    let t := p * b - a * x
    let z := t / prev
    if z * prev = t then (rowOp p prev a bs xs).map (z :: ·) else none
  | [], [] => some []
  | _, _ => none
def elim (p prev : Int) : List Int → List (List Int) → Option (List (List Int))
  | x :: xs, r :: rs => do let r' ← rowOp p prev x r (x :: xs); let rs' ← elim p prev xs rs; return r' :: rs'
  | [], [] => some []
  | _, _ => none
def psd : Nat → Int → List (List Int) → Bool
  | _, _, [] => true
  | n + 1, prev, (p :: x) :: rs =>
    if 0 < p then match elim p prev x rs with | some rs' => psd n p rs' | none => false
    else p = 0 && x.all (· = 0) && x.length = rs.length && psd n prev rs
  | _, _, _ => false

def dot : List Int → List ℝ → ℝ
  | a :: l, v :: m => a * v + dot l m
  | _, _ => 0
/-- the quadratic form -/
def qf : List (List Int) → List ℝ → ℝ
  | (p :: x) :: rs, v :: vs => p * v ^ 2 + 2 * v * dot x vs + qf rs vs
  | _, _ => 0

theorem rowOp_dot {p prev a : Int} : ∀ {b x z : List Int} (vs : List ℝ), rowOp p prev a b x = some z →
    (prev : ℝ) * dot z vs = p * dot b vs - a * dot x vs := by
  intro b
  induction b with
  | nil => intro x z vs h; cases x <;> simp [rowOp] at h; subst h; simp [dot]
  | cons b bs ih =>
    intro x z vs h
    cases x with
    | nil => simp [rowOp] at h
    | cons x xs =>
      simp only [rowOp] at h
      split_ifs at h with hz
      obtain ⟨z', hz', rfl⟩ := Option.map_eq_some_iff.1 h
      cases vs with
      | nil => simp [dot]
      | cons v vs =>
        have h1 := ih vs hz'
        have h2 : (((p * b - a * x) / prev : Int) : ℝ) * prev = p * b - a * x := by exact_mod_cast hz
        simp only [dot]; linear_combination v * h2 + h1

theorem elim_qf {p prev : Int} : ∀ {rs : List (List Int)} {x : List Int} {rs'} (vs : List ℝ), elim p prev x rs = some rs' →
    (prev : ℝ) * qf rs' vs = p * qf rs vs - dot x vs ^ 2 := by
  intro rs
  induction rs with
  | nil => intro x rs' vs h; cases x <;> simp [elim] at h; subst h; simp [qf, dot]
  | cons r rs ih =>
    intro x rs' vs h
    cases x with
    | nil => simp [elim] at h
    | cons x xs =>
      simp only [elim, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨r', hr, q, hq, rfl⟩ := h
      cases r with
      | nil => simp [rowOp] at hr
      | cons b bs =>
        cases vs with
        | nil => simp [qf, dot]
        | cons v vs =>
          have h1 := ih vs hq
          simp only [rowOp] at hr
          split_ifs at hr with hz
          obtain ⟨z', hz', rfl⟩ := Option.map_eq_some_iff.1 hr
          have h2 : (((p * b - x * x) / prev : Int) : ℝ) * prev = p * b - x * x := by exact_mod_cast hz
          have h3 := rowOp_dot vs hz'
          simp only [qf, dot]; linear_combination v ^ 2 * h2 + 2 * v * h3 + h1

theorem dot_zero : ∀ (x : List Int) (vs : List ℝ), x.all (· = 0) → dot x vs = 0
  | [], _, _ => by simp [dot]
  | _ :: _, [], _ => by simp [dot]
  | a :: x, v :: vs, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [dot, h.1, dot_zero x vs h.2]

theorem psd_sound : ∀ (n : Nat) (prev : Int) (rs : List (List Int)), 0 < prev → psd n prev rs = true →
    ∀ vs : List ℝ, 0 ≤ qf rs vs := by
  intro n
  induction n with
  | zero => intro prev rs _ h vs; cases rs <;> simp [psd, qf] at h ⊢
  | succ n ih =>
    intro prev rs hp h vs
    match rs, vs with
    | [], _ => simp [qf]
    | [] :: _, _ => simp [psd] at h
    | (p :: x) :: rs, [] => simp [qf]
    | (p :: x) :: rs, v :: vs =>
      simp only [psd] at h
      split_ifs at h with h0
      · cases he : elim p prev x rs with
        | none => simp [he] at h
        | some rs' =>
          rw [he] at h
          have h1 := ih p rs' h0 h vs
          have h2 := elim_qf vs he
          have hp' : (0:ℝ) < p := by exact_mod_cast h0
          have h3 : (0:ℝ) ≤ prev * qf rs' vs := mul_nonneg (by exact_mod_cast hp.le) h1
          have : (p:ℝ) * qf ((p :: x) :: rs) (v :: vs) = (p * v + dot x vs) ^ 2 + prev * qf rs' vs := by
            simp only [qf]; rw [h2]; ring
          have h4 : 0 ≤ (p:ℝ) * qf ((p :: x) :: rs) (v :: vs) := by rw [this]; positivity
          exact nonneg_of_mul_nonneg_right h4 hp'
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [qf, h.1.1.1, dot_zero x vs h.1.1.2]
        simpa using ih prev rs hp h.2 vs
end Myers.Psd
