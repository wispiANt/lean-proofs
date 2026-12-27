module

public import UI3.Slot

@[expose] public section

open Matrix Zhang Recht.Two
open scoped MatrixOrder ComplexOrder

namespace UI4.Small.LDL
abbrev Row := List ℤ
abbrev Table := List Row

/-- Bareiss elimination on an upper triangle with a checked quotient. -/
def update (p q b : ℤ) : Row → Row → Option Row
  | [], [] => some []
  | t::ts, a::as =>
    let y := p*a - b*t
    let c := y / q
    if c*q = y then (update p q b ts as).map (c :: ·) else none
  | _, _ => none

def step (p q : ℤ) : Row → Table → Option Table
  | [], [] => some []
  | t::ts, a::as => do
    let r ← update p q t (t::ts) a
    let rows ← step p q ts as
    return r :: rows
  | _, _ => none

def positive : ℕ → ℤ → Table → Bool
  | 0, _, g => g.isEmpty
  | k+1, q, (p::ts)::as =>
    decide (0 < p) && (match step p q ts as with
      | some gs => positive k p gs
      | none => false)
  | _, _, _ => false

noncomputable section
variable {m : Type*} [Fintype m] [DecidableEq m]
local notation "M" => Mat m ℂ

def pair (x y : M) := tr (xᴴ*y)

omit [DecidableEq m] in
lemma pair_comm (x y : M) : pair x y = pair y x := by
  have h : tr ((xᴴ*y)ᴴ) = tr (xᴴ*y) := by rw [tr,tr,trace_conjTranspose]; simp
  simpa [pair] using h.symm

lemma pair_add (x y z : M) : pair (x+y) z = pair x z + pair y z := by
  simp [pair,Matrix.add_mul,tr_add]

lemma pair_smul (a : ℝ) (x y : M) : pair (a • x) y = a * pair x y := by
  simp [pair,tr_smul]

def mix : Row → List M → M
  | t::ts, x::xs => (t:ℝ) • x + mix ts xs
  | _, _ => 0

def energy : Table → List M → ℝ
  | (p::t)::g, x::xs =>
    p * pair x x + 2 * pair (mix t xs) x + energy g xs
  | _, _ => 0

omit [Fintype m] [DecidableEq m] in
lemma update_mix {p q b : ℤ} {u a r : Row}
    (h : update p q b u a = some r) (xs : List M) :
    (q:ℝ) • mix r xs = (p:ℝ) • mix a xs - (b:ℝ) • mix u xs := by
  induction u generalizing a r xs with
  | nil => cases a <;> simp [update] at h; subst r; cases xs <;> simp [mix]
  | cons t ts ih =>
    cases a with
    | nil => simp [update] at h
    | cons v vs =>
      simp only [update] at h
      split at h
      · rename_i e
        cases w : update p q b ts vs <;> simp [w] at h
        subst r
        have g : (q:ℝ) * ((↑((p*v-b*t)/q) : ℝ)) = (p:ℝ)*v - (b:ℝ)*t := by
          rw [mul_comm]; exact_mod_cast e
        cases xs with
        | nil => simp [mix]
        | cons x xs =>
          simp only [mix,smul_add,ih w,smul_smul,g,sub_smul]
          abel
      · contradiction

lemma step_energy {p q : ℤ} {u : Row} {a r : Table} (h : step p q u a = some r)
    (xs : List M) (len : xs.length = u.length) :
    (q:ℝ) * energy r xs = (p:ℝ) * energy a xs - pair (mix u xs) (mix u xs) := by
  induction u generalizing xs a r with
  | nil =>
    cases a <;> simp [step] at h
    subst r; simp at len; subst xs
    simp [energy,mix,pair,tr]
  | cons t ts ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      cases a with
      | nil => simp [step] at h
      | cons row rows =>
        cases row with
        | nil => simp [step,update] at h
        | cons v vs =>
          simp only [step,update] at h
          split at h
          · rename_i e
            cases w : update p q t ts vs <;> simp [w] at h
            cases s : step p q ts rows <;> simp [s] at h
            subst r
            have ew := update_mix w xs
            have es := ih s xs (by simpa using len)
            have em : (q:ℝ) * ((↑((p*v-t*t)/q) : ℝ)) = (p:ℝ)*v - (t:ℝ)*t := by
              rw [mul_comm]; exact_mod_cast e
            have j := congrArg (fun z => pair z x) ew
            have sub (y z : M) : pair (y-z) x = pair y x - pair z x := by
              simp [pair,Matrix.sub_mul,tr_sub]
            simp only [pair_smul,sub] at j
            have k (z : M) : pair z ((t:ℝ) • x + mix ts xs) =
                (t:ℝ) * pair x z + pair (mix ts xs) z := by
              rw [pair_comm,pair_add,pair_smul]
            simp only [energy,mix,k]
            rw [pair_comm x (mix ts xs)]
            linear_combination (pair x x) * em + 2 * j + es
          · simp at h

lemma step_length {p q : ℤ} {u : Row} {a r : Table} (h : step p q u a = some r) :
    u.length = a.length ∧ r.length = a.length := by
  induction u generalizing a r with
  | nil => cases a <;> simp [step] at h; subst r; simp
  | cons t ts ih =>
    cases a with
    | nil => simp [step] at h
    | cons v vs =>
      cases e : update p q t (t::ts) v <;> simp [step,e] at h
      cases s : step p q ts vs <;> simp [s] at h
      subst r
      simp [ih s]

lemma positive_length {q k g} (hg : positive k q g = true) : g.length = k := by
  induction k generalizing q g with
  | zero => simp [positive] at hg; simp [hg]
  | succ k ih =>
    cases g with
    | nil => simp [positive] at hg
    | cons r g =>
      cases r with
      | nil => simp [positive] at hg
      | cons p t =>
        cases s : step p q t g <;> simp [positive,s] at hg
        simp [← (step_length s).2,ih hg.2]

omit [Fintype m] [DecidableEq m] in
lemma mix_zero (t : Row) {xs : List M} (e : ∀ x ∈ xs, x = 0) : mix t xs = 0 := by
  induction t generalizing xs with
  | nil => simp [mix]
  | cons a t ih =>
    cases xs with
    | nil => simp [mix]
    | cons x xs =>
      rw [mix,ih (fun y hy => e y (List.mem_cons_of_mem _ hy)),e x (by simp),smul_zero,add_zero]

/-- Strict positivity of the quadratic form, including the nullspace conclusion. -/
theorem strict {q : ℤ} {g : Table} {xs : List M} (hq : 0 < q)
    (h : positive xs.length q g = true) :
    0 ≤ energy g xs ∧ (energy g xs = 0 → ∀ x ∈ xs, x = 0) := by
  induction xs generalizing q g with
  | nil => cases g <;> simp [positive] at h; simp [energy]
  | cons x xs ih =>
    cases g with
    | nil => simp [positive] at h
    | cons row g =>
      cases row with
      | nil => simp [positive] at h
      | cons p t =>
        cases s : step p q t g with
        | none => simp [positive,s] at h
        | some r =>
          simp [positive,s] at h
          have hp := h.1
          have hp' : (0:ℝ) < p := by exact_mod_cast hp
          have hq' : (0:ℝ) < q := by exact_mod_cast hq
          have ht := ih hp h.2
          have sz := step_length s
          have a := step_energy s xs (by rw [sz.1,← sz.2,positive_length h.2])
          let z := (p:ℝ) • x + mix t xs
          have ez : (p:ℝ) * energy ((p::t)::g) (x::xs) =
              pair z z + q * energy r xs := by
            have f (y : M) : pair y z = (p:ℝ) * pair x y + pair (mix t xs) y := by
              rw [pair_comm]; unfold z; rw [pair_add,pair_smul]
            rw [f,f x,f (mix t xs),energy,pair_comm x (mix t xs),a]
            ring
          have nn : 0 ≤ pair z z := gram_nn z
          have nr := mul_nonneg hq'.le ht.1
          refine ⟨nonneg_of_mul_nonneg_right (ez.symm ▸ add_nonneg nn nr) hp',?_⟩
          intro e
          rw [e,mul_zero] at ez
          have d := (add_eq_zero_iff_of_nonneg nn nr).mp ez.symm
          have u := ht.2 ((mul_eq_zero.mp d.2).resolve_left hq'.ne')
          have v : z = 0 := gram_zero d.1
          unfold z at v
          rw [mix_zero t u,add_zero] at v
          have w := (smul_eq_zero.mp v).resolve_left hp'.ne'
          simpa only [List.forall_mem_cons] using And.intro w u

end
end UI4.Small.LDL
