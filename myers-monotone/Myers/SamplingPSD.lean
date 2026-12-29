module

public import Myers.Sampling
public import Myers.Psd

@[expose] public section

/-! Connecting the upper-triangular PSD checker to conditional independence. -/
open Finset
namespace Myers.Sampling
open Myers.Psd

def upper : {d : ℕ} → (Fin d → Fin d → ℤ) → List (List ℤ)
  | 0, _ => []
  | d+1, M => List.ofFn (M 0) :: upper (fun i j : Fin d => M i.succ j.succ)

theorem dot_ofFn {d : ℕ} (v : Fin d → ℝ) (a : Fin d → ℤ) :
    dot (List.ofFn a) (List.ofFn v) = ∑ i, (a i : ℝ) * v i := by
  induction d with
  | zero => simp [dot]
  | succ d ih =>
    rw [List.ofFn_succ, List.ofFn_succ, dot, Fin.sum_univ_succ, ih]

theorem qf_ofFn {d : ℕ} (M : Fin d → Fin d → ℤ) (sym : ∀ i j, M i j = M j i)
    (v : Fin d → ℝ) :
    qf (upper M) (List.ofFn v) = ∑ i, ∑ j, (M i j : ℝ) * v i * v j := by
  induction d with
  | zero => simp [upper, qf]
  | succ d ih =>
    rw [upper, List.ofFn_succ, List.ofFn_succ, qf, dot_ofFn,
        ih _ (fun i j => sym i.succ j.succ)]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ (n := d), sum_add_distrib]
    simp_rw [show ∀ i : Fin d, M i.succ 0 = M 0 i.succ from fun i => sym _ _]
    simp only [mul_sum]
    have ha : ∀ i : Fin d, (2 : ℝ) * v 0 * (↑(M 0 i.succ) * v i.succ) =
        ↑(M 0 i.succ) * v 0 * v i.succ + ↑(M 0 i.succ) * v i.succ * v 0 := fun _ => by ring
    simp only [ha, sum_add_distrib]
    ring

/-- The entries used in drawing pairs must agree with both triangles, including
the diagonal. Use the scaled term in Square to recover any common positive factor
removed when writing the certificate. -/
structure Checked {d : ℕ} (M : Fin d → Fin d → ℤ) : Prop where
  sym : ∀ i j, M i j = M j i
  check : psd d 1 (upper M) = true

theorem Checked.nonneg {d : ℕ} {M : Fin d → Fin d → ℤ} (hm : Checked M)
    (v : Fin d → ℤ) : 0 ≤ ∑ i, ∑ j, M i j * v i * v j := by
  have h := psd_sound d 1 (upper M) (by decide) hm.check (List.ofFn fun i => (v i : ℝ))
  rw [qf_ofFn M hm.sym] at h
  exact_mod_cast h

theorem Checked.pairs {X : Type*} [Fintype X] {d : ℕ} {M : Fin d → Fin d → ℤ}
    (hm : Checked M) (σ : X → Fin d) :
    0 ≤ ∑ x, ∑ y, M (σ x) (σ y) := by
  let v := fun i => (#{x | σ x = i} : ℤ)
  convert hm.nonneg v using 1
  rw [← sum_fiberwise' univ σ (fun i => ∑ y, M i (σ y))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_const, nsmul_eq_mul, ← sum_fiberwise' univ σ (fun j => M i j), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_const, nsmul_eq_mul]
  dsimp [v]
  ring

/-- A term after fixing the roots. The state space, the scale, the event and
the checked matrix may all depend on the roots. -/
def Square {X : Type*} (g : X → X → ℤ) : Prop :=
  (∀ x y, g x y = 0) ∨
    ∃ (d : ℕ) (M : Fin d → Fin d → ℤ) (σ : X → Fin d) (a : ℕ),
      Checked M ∧ ∀ x y, g x y = a * M (σ x) (σ y)

theorem Square.nonneg {X : Type*} [Fintype X] {g : X → X → ℤ} (hg : Square g) :
    0 ≤ ∑ x, ∑ y, g x y := by
  rcases hg with h | ⟨d,M,σ,a,hm,e⟩
  · simp [h]
  · simp only [e, ← mul_sum]
    exact mul_nonneg (by positivity) (hm.pairs σ)

/-- The roles of the six points may be rearranged in any fixed order. -/
theorem conditional {V R X : Type*} [Fintype V] [Fintype R] [Fintype X]
    (e : R × X × X ≃ Draw V) (g : Draw V → ℤ)
    (hg : ∀ r, Square fun x y => g (e (r,x,y))) : 0 ≤ ∑ v, g v := by
  rw [← Equiv.sum_comp e g, Fintype.sum_prod_type]
  refine sum_nonneg fun r _ => ?_
  rw [Fintype.sum_prod_type]
  exact (hg r).nonneg

abbrev Pair (V : Type*) := V × V
abbrev Triple (V : Type*) := V × V × V
abbrev Quad (V : Type*) := V × V × V × V

def noRoots (V : Type*) : Unit × Triple V × Triple V ≃ Draw V where
  toFun := fun (_, (a,b,c), (d,e,f)) => ![a,b,c,d,e,f]
  invFun := fun v => ((), (v 0,v 1,v 2), (v 3,v 4,v 5))
  left_inv := by rintro ⟨⟨⟩, _, _⟩; rfl
  right_inv := by intro v; ext i; fin_cases i <;> rfl

def twoRoots (V : Type*) : Pair V × Pair V × Pair V ≃ Draw V where
  toFun := fun ((a,b), (c,d), (e,f)) => ![a,b,c,d,e,f]
  invFun := fun v => ((v 0,v 1), (v 2,v 3), (v 4,v 5))
  left_inv := fun _ => rfl
  right_inv := by intro v; ext i; fin_cases i <;> rfl

def fourRoots (V : Type*) : Quad V × V × V ≃ Draw V where
  toFun := fun ((a,b,c,d), e, f) => ![a,b,c,d,e,f]
  invFun := fun v => ((v 0,v 1,v 2,v 3), v 4, v 5)
  left_inv := fun _ => rfl
  right_inv := by intro v; ext i; fin_cases i <;> rfl

/-- The three splittings used by the six-point certificates. -/
def RootTerm {V : Type*} (g : Draw V → ℤ) : Prop :=
  (∀ r, Square fun x y => g (noRoots V (r,x,y))) ∨
  (∀ r, Square fun x y => g (twoRoots V (r,x,y))) ∨
  (∀ r, Square fun x y => g (fourRoots V (r,x,y)))

theorem RootTerm.nonneg {V : Type*} [Fintype V] {g : Draw V → ℤ} (hg : RootTerm g) :
    0 ≤ ∑ v, g v := by
  rcases hg with h | h | h
  · exact conditional (noRoots V) g h
  · exact conditional (twoRoots V) g h
  · exact conditional (fourRoots V) g h

/-- An integer-valued scalar on six draws, and a finite collection of subtracted
terms (including all symmetries). Only the latter may depend on the tags.
A bound on their residual is needed on collisions. -/
theorem certificate {V I : Type*} [Fintype V] [Fintype I] (s : Draw V → ℤ)
    (g : ∀ N : ℕ, I → Draw (V × Fin N) → ℤ) (hg : ∀ N i, RootTerm (g N i))
    (B : ℕ)
    (hb : ∀ N v, -(B : ℤ) ≤ s (Prod.fst ∘ v) - ∑ i, g N i v)
    (hgood : ∀ N v, Function.Injective (Prod.snd ∘ v) →
      0 ≤ ∑ p : Equiv.Perm (Fin 6), (s (Prod.fst ∘ (v ∘ p)) - ∑ i, g N i (v ∘ p))) :
    0 ≤ ∑ x, s x := by
  refine six_point _ B (fun N v => s (Prod.fst ∘ v) - ∑ i, g N i v) hb hgood ?_
  intro N
  rw [sum_sub_distrib, sum_untagged, sum_comm (f := fun v i => g N i v)]
  exact sub_le_self _ (sum_nonneg fun i _ => (hg N i).nonneg)

end Myers.Sampling
