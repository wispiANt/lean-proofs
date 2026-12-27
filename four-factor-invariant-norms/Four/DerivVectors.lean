module

public import Four.DerivRem

@[expose] public section
open Finset Matrix Zhang Recht Recht.Two
open Recht.Three (form square)
open scoped MatrixOrder ComplexOrder
namespace UI4.Deriv
noncomputable section
variable {n : ℕ} [NeZero n] {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
local notation "M" => Mat d K
local notation "R" => Fin n → M
local notation "J" => (univ.erase (0 : Fin n))

def act (X : R) (v : M) : R := fun a => X a * v

def W (X B : R) (v : M) : ℕ → R
  | 0 => act X v
  | 1 => act X (B 0 * v)
  | _ => act B v

def base (X B : R) (v : M) : ℕ → M
  | 0 => v
  | 1 => B 0 * v
  | 2 => X 0 * (B 0 * v)
  | i+3 => mean (W X B v i)

def series (X B : R) (v : M) (i : ℕ) : R :=
  if i < 6 then fixed n (base X B v i) else center (W X B v (i-6))

def data (X B : R) (v : M) : Family
  | 0 => fun i j => av (fixed n 1) (series X B v i) (series X B v j)
  | 1 => fun i j => form (X 0) (base X B v i) (base X B v j)
  | 2 => fun i j => form (B 0) (base X B v i) (base X B v j)
  | 3 => fun i j => av X (series X B v i) (series X B v j)
  | 4 => fun i j => av B (series X B v i) (series X B v j)
  | 5 => fun i j => res X (W X B v i) (W X B v j)
  | _ => fun i j => res B (W X B v i) (W X B v j)

lemma form_act {A : M} (h : Aᴴ = A) (v w : M) : form A v w = form 1 (A*v) w := by
  rw [form,form,conjTranspose_mul,h,Matrix.mul_one]

lemma av_row {A : R} (h : ∀ i, (A i)ᴴ = A i) (v : M) (w : R) :
    av A (fixed n v) w =
    av (fixed n 1) (fixed n (mean (act A v))) w +
    av (fixed n 1) (center (act A v)) w := by
  rw [center,av_lsub,add_sub_cancel]
  unfold av
  exact congrArg _ (sum_congr rfl fun i _ => form_act (h i) _ _)

lemma base_gram (hn : 4 ≤ n) (X B : R) (v : M) {i j : ℕ} (hi : i < 6) (hj : j < 6) :
    data X B v 0 i j = form 1 (base X B v i) (base X B v j) := by
  simp only [data,series,hi,hj,ite_true,av_fixed hn]

lemma adm_symm (hn : 4 ≤ n) {X B : R} (x : ∀ i, (X i)ᴴ = X i)
    (b : ∀ i, (B i)ᴴ = B i) (v : M) : ∀ k, Symm (data X B v k)
  | 0 => fun _ _ => av_symm (Y := fixed n (1 : M)) (fun _ => by simp [fixed]) _ _
  | 1 => fun _ _ => form_symm (x 0) _ _
  | 2 => fun _ _ => form_symm (b 0) _ _
  | 3 => fun _ _ => av_symm x _ _
  | 4 => fun _ _ => av_symm b _ _
  | 5 => fun _ _ => res_symm hn x _ _
  | _+6 => fun _ _ => res_symm hn b _ _

lemma admissible (hn : 4 ≤ n) {X B : R} (hx : ∀ i, 0 ≤ X i) (hu : ∀ i, X i ≤ 1)
    (hl : ∀ i, -X i ≤ B i) (hr : ∀ i, B i ≤ X i) {v : M} (hv : X 0 * v = v) :
    Admissible (data X B v) := by
  have x (i) := herm (hx i)
  have b (i) : (B i)ᴴ = B i := by
    have e := herm (sub_nonneg.mpr (hr i))
    rw [conjTranspose_sub,x] at e
    exact sub_right_inj.mp e
  have p (i) : 0 ≤ X i + B i := by rw [add_comm]; exact neg_le_iff_add_nonneg.mp (hl i)
  have m (i) : 0 ≤ X i - B i := sub_nonneg.mpr (hr i)
  have t (i) : 0 ≤ 1 - X i := sub_nonneg.mpr (hu i)
  refine ⟨adm_symm hn x b v,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi j _ hj
    simp only [data,series,hi,not_lt.mpr hj,ite_true,ite_false,centered hn]
  · apply (gram_psd (p 0) (base X B v) 6).congr
    intro i _ j _
    exact form_madd ..
  · apply (gram_psd (m 0) (base X B v) 6).congr
    intro i _ j _
    exact form_msub ..
  · apply (gram_psd (t 0) (base X B v) 6).congr
    intro i hi j hj
    rw [form_msub,base_gram hn X B v hi hj]
    rfl
  · apply (av_psd hn (Y := X+B) p (series X B v) 9).congr
    intro i _ j _
    exact av_add ..
  · apply (av_psd hn (Y := X-B) m (series X B v) 9).congr
    intro i _ j _
    exact av_sub ..
  · apply (av_psd hn (Y := fixed n 1-X) t (series X B v) 9).congr
    intro i _ j _
    exact av_sub ..
  · apply (res_psd hn (Y := X+B) p (W X B v) 3).congr
    intro i _ j _
    exact res_add ..
  · apply (res_psd hn (Y := X-B) m (W X B v) 3).congr
    intro i _ j _
    exact res_sub ..
  · apply (res_psd hn (Y := fixed n 1-X) t (W X B v) 3).congr
    intro i _ j _
    rw [res_sub,res_one hn]
    simp [data,series]
  · intro j hj
    rw [base_gram hn X B v (by decide) hj]
    simp only [data,base,form_act (x 0),hv]
  · intro j hj
    rw [base_gram hn X B v (by decide) hj]
    exact form_act (x 0) _ _
  · intro j hj
    rw [base_gram hn X B v (by decide) hj]
    exact form_act (b 0) _ _
  · intro j _
    exact av_row x v (series X B v j)
  · intro j _
    exact av_row x (B 0*v) (series X B v j)
  · intro j _
    exact av_row b v (series X B v j)
