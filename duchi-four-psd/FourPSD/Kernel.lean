module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

@[expose] public section

namespace Four.Cert

abbrev Tri := List (List ℤ)

def nextRow (d p a : ℤ) (r s : List ℤ) :=
  r.zipWith (fun b c => (p*c-a*b)/d) s

def exactRow (d p a : ℤ) : List ℤ → List ℤ → Bool
  | [], [] => true
  | b::r, c::s => decide ((p*c-a*b)%d = 0) && exactRow d p a r s
  | _, _ => false

def nextTri (d p : ℤ) : List ℤ → Tri → Tri
  | a::r, s::ss => nextRow d p a (a::r) s :: nextTri d p r ss
  | _, _ => []

def exactTri (d p : ℤ) : List ℤ → Tri → Bool
  | [], [] => true
  | a::r, s::ss => exactRow d p a (a::r) s && exactTri d p r ss
  | _, _ => false

def check : ℕ → ℤ → Tri → Bool
  | 0, _, [] => true
  | n+1, d, (p::r)::ss =>
    decide (0 < p) && exactTri d p r ss && check n p (nextTri d p r ss)
  | _, _, _ => false

noncomputable section
variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)

def lin : List ℤ → List E → E
  | a::r, x::xs => (a : ℝ) • x + lin r xs
  | _, _ => 0

def val : Tri → List E → ℝ
  | (a::r)::ss, x::xs => (a : ℝ) * B x x + 2 * B x (lin r xs) + val ss xs
  | _, _ => 0

lemma lin_next (d p a : ℤ) (r s : List ℤ) (xs : List E)
    (he : exactRow d p a r s) :
    (d : ℝ) • lin (nextRow d p a r s) xs =
    (p : ℝ) • lin s xs - (a : ℝ) • lin r xs := by
  induction r generalizing s xs with
  | nil => cases s <;> simp_all [exactRow, nextRow, lin]
  | cons b r ih =>
    cases s with
    | nil => simp [exactRow] at he
    | cons c s =>
      simp only [exactRow, Bool.and_eq_true, decide_eq_true_eq] at he
      cases xs with
      | nil => simp [lin]
      | cons x xs =>
        have h : (d : ℝ) * (((p*c-a*b)/d : ℤ) : ℝ) = (p : ℝ)*c-a*b := by
          exact_mod_cast Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero he.1)
        simp only [nextRow, List.zipWith_cons_cons, lin, smul_add, smul_smul, h]
        rw [show (d : ℝ) • lin (List.zipWith (fun b c => (p*c-a*b)/d) r s) xs = _
          from ih s xs he.2]
        module

lemma val_next (sym : ∀ x y, B x y = B y x) (d p : ℤ) (r : List ℤ)
    (ss : Tri) (xs : List E) (he : exactTri d p r ss) (len : xs.length = r.length) :
    (d : ℝ) * val B (nextTri d p r ss) xs =
    (p : ℝ) * val B ss xs - B (lin r xs) (lin r xs) := by
  induction r generalizing ss xs with
  | nil =>
    cases ss <;> cases xs <;> simp_all [exactTri, nextTri, lin, val]
  | cons a r ih =>
    cases ss with
    | nil => simp [exactTri] at he
    | cons s ss =>
      simp only [exactTri, Bool.and_eq_true] at he
      cases xs with
      | nil => simp at len
      | cons x xs =>
        cases s with
        | nil => simp [exactRow] at he
        | cons c s =>
          simp only [exactRow, Bool.and_eq_true, decide_eq_true_eq] at he
          have h : (d : ℝ) * (((p*c-a*a)/d : ℤ) : ℝ) = (p : ℝ)*c-a*a := by
            exact_mod_cast Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero he.1.1)
          have hr := congrArg (B x) (lin_next d p a r s xs he.1.2)
          simp only [map_smul, map_sub, smul_eq_mul] at hr
          have ht := ih ss xs he.2 (by simpa using len)
          change (d : ℝ) * val B ((((p*c-a*a)/d)::nextRow d p a r s)::nextTri d p r ss) (x::xs) = _
          simp only [val, lin, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_eq_mul, sym (lin r xs) x]
          linear_combination (B x x) * h + 2 * hr + ht

theorem sound (sym : ∀ x y, B x y = B y x) (pos : ∀ x, 0 ≤ B x x)
    (n : ℕ) (d : ℤ) (m : Tri) (xs : List E)
    (hd : 0 < d) (hc : check n d m) (len : xs.length = n) :
    0 ≤ val B m xs := by
  induction n generalizing d m xs with
  | zero =>
    cases xs <;> simp_all [val]
  | succ n ih =>
    cases m with
    | nil => simp [check] at hc
    | cons row ss =>
      cases row with
      | nil => simp [check] at hc
      | cons p r =>
        simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
        cases xs with
        | nil => simp at len
        | cons x xs =>
          have hp : (0 : ℝ) < p := by exact_mod_cast hc.1.1
          have hlen : xs.length = n := by simpa using len
          have aux : ∀ (k : ℕ) (u : ℤ) (t : Tri), check k u t → t.length = k := by
            intro k
            induction k with
            | zero => intro u t; cases t <;> simp [check]
            | succ k hk =>
              intro u t h
              cases t with
              | nil => simp [check] at h
              | cons l ls =>
                cases l with
                | nil => simp [check] at h
                | cons b bs =>
                  simp only [check, Bool.and_eq_true] at h
                  have he : ∀ (v : List ℤ) (w : Tri), exactTri u b v w →
                      (nextTri u b v w).length = w.length := by
                    intro v
                    induction v with
                    | nil => intro w; cases w <;> simp [exactTri, nextTri]
                    | cons a v hv =>
                      intro w; cases w <;> simp [exactTri, nextTri]
                      exact fun _ e => hv _ e
                  simpa [he bs ls h.1.2] using congrArg Nat.succ (hk b _ h.2)
          have er : ∀ (v : List ℤ) (w : Tri), exactTri d p v w →
              (nextTri d p v w).length = v.length := by
            intro v
            induction v with
            | nil => intro w; cases w <;> simp [exactTri, nextTri]
            | cons a v hv =>
              intro w; cases w <;> simp [exactTri, nextTri]
              exact fun _ e => hv _ e
          have hv := val_next B sym d p r ss xs hc.1.2
            (hlen.trans ((aux n p _ hc.2).symm.trans (er r ss hc.1.2)))
          have hs := mul_nonneg (show (0 : ℝ) ≤ d by exact_mod_cast hd.le)
            (ih p _ xs hc.1.1 hc.2 hlen)
          have hq := pos ((p : ℝ) • x + lin r xs)
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_eq_mul, sym (lin r xs) x] at hq
          apply nonneg_of_mul_nonneg_right _ hp
          rw [val]
          linear_combination hq + hs + hv
end
end Four.Cert
