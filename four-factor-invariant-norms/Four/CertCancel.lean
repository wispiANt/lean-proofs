module

public import Four.CertTarget

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two Recht.Three
open scoped MatrixOrder ComplexOrder

namespace UI4.Small.Cert
variable {n r : ℕ} [NeZero n]

/-- Merge adjacent like terms. The comparison used to sort is harmless to
soundness even if it is incomplete. -/
def emit (t : ℤ × Word) : Poly → Poly
  | [] => if t.1 == 0 then [] else [t]
  | u :: us =>
    if t.2 == u.2 then
      if t.1 + u.1 == 0 then us else (t.1+u.1,u.2)::us
    else if t.1 == 0 then u::us else t::u::us

def tidy (f : Poly) := (f.mergeSort fun a b => compare a.2 b.2 != .gt).foldr emit []

def rename (key : Word → Word) (f : Poly) := f.map (fun (c,w) => (c,key w))

noncomputable section
def value (F : Word → ℝ) (f : Poly) := (f.map fun t => (t.1:ℝ) * F t.2).sum

lemma value_cons (F : Word → ℝ) (c : ℤ) (w : Word) (f : Poly) :
    value F ((c,w)::f) = c * F w + value F f := by simp [value]

lemma value_emit (F : Word → ℝ) (t : ℤ × Word) (p : Poly) :
    value F (emit t p) = value F (t::p) := by
  obtain ⟨c,w⟩ := t
  cases p with
  | nil => by_cases h : c = 0 <;> simp [value,emit,h]
  | cons u us =>
    obtain ⟨d,v⟩ := u
    by_cases h : w = v
    · subst w
      by_cases e : c+d = 0
      · have x := eq_neg_of_add_eq_zero_left e
        simp [emit,value,x]
      · simp [emit,e,value,add_mul,add_assoc]
    · by_cases e : c = 0 <;> simp [emit,h,e,value]

lemma value_tidy (F : Word → ℝ) (p : Poly) : value F (tidy p) = value F p := by
  have e (q : Poly) : value F (q.foldr emit []) = value F q := by
    induction q with
    | nil => rfl
    | cons t q ih =>
      obtain ⟨c,w⟩ := t
      rw [List.foldr_cons,value_emit,value_cons,ih,value_cons]
  rw [tidy,e,value,value]
  exact ((List.mergeSort_perm p _).map _).sum_eq

lemma value_rename {F : Word → ℝ} {key : Word → Word} (h : ∀ w, F (key w) = F w)
    (p : Poly) : value F (rename key p) = value F p := by
  simp [value,rename,Function.comp_def,h]

variable {m : Type*} [Fintype m] [DecidableEq m]
variable (A : Autos n r) (s : Fin n → Slot m ℂ 1)

namespace Autos

lemma avg_add (x y : Poly) : A.avg s (x++y) = A.avg s x + A.avg s y := by
  simp only [avg,eval_add,tr_add,sum_add_distrib]

lemma avg_scale (c : ℤ) (x : Poly) : A.avg s (scale c x) = c * A.avg s x := by
  simp only [avg,eval_scale,tr_smul,← mul_sum]

lemma avg_sub (x y : Poly) : A.avg s (sub x y) = A.avg s x - A.avg s y := by
  simp only [avg,eval_sub,tr_sub,sum_sub_distrib]

lemma avg_value (f : Poly) : A.avg s f = value (A.weight s) f := by
  induction f with
  | nil => simp [avg,eval,tr,value]
  | cons t f ih =>
    obtain ⟨c,w⟩ := t
    rw [show (c,w)::f = [(c,w)] ++ f from rfl,avg_add,ih,List.singleton_append,value_cons]
    simp [avg,eval,tr_smul,weight,← mul_sum]

lemma avg_tidy (p : Poly) : A.avg s (tidy p) = A.avg s p := by
  simp only [avg_value,value_tidy]

lemma avg_rename (h : A.Valid) (p : Poly) : A.avg s (rename A.key p) = A.avg s p := by
  rw [avg_value,value_rename (A.weight_key s h),avg_value]

end Autos
end

/-- Blocks are folded separately so that each block can also be verified
by a short sequence of row reductions. -/
def canonical (A : Autos n r) (x : Poly) := tidy (rename A.key x)
def combine (A : Autos n r) : List Block → Poly
  | [] => []
  | g::gs => tidy (canonical A g.expansion ++ combine A gs)

def residual (A : Autos n r) (d : ℤ) (bs : List Block) :=
  tidy (sub (scale d (canonical A (target n))) (scale 20 (combine A bs)))

noncomputable section
variable {m : Type*} [Fintype m] [DecidableEq m]
variable (A : Autos n r) (s : Fin n → Slot m ℂ 1)

lemma avg_canonical (h : A.Valid) (p : Poly) : A.avg s (canonical A p) = A.avg s p := by
  rw [canonical,A.avg_tidy,A.avg_rename s h]

lemma combine_nn (h : A.Valid) {bs : List Block} (hg : bs.all Block.ok = true) :
    0 ≤ A.avg s (combine A bs) ∧
    (A.avg s (combine A bs) = 0 → ∀ g ∈ bs, ∀ a i, ∀ x ∈ g.basis,
      eval (A.family s a i) (localPoly g.right) * eval (A.family s a i) x *
      eval (A.family s a i) (localPoly g.left) = 0) := by
  induction bs with
  | nil => simp [combine,Autos.avg,eval,tr]
  | cons g bs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hg
    have p := ih hg.2
    have t (a : Fin r) (i : Fin n) := nonneg (A.family s a i) g hg.1
    have l (a : Fin r) := sum_nonneg (s := univ) fun i _ => (t a i).1
    have q : 0 ≤ A.avg s g.expansion := sum_nonneg fun a _ => l a
    rw [combine,A.avg_tidy,A.avg_add,avg_canonical _ _ h]
    refine ⟨add_nonneg q p.1,fun e b hb a i x hx => ?_⟩
    obtain ⟨z,w⟩ := (add_eq_zero_iff_of_nonneg q p.1).mp e
    rcases List.mem_cons.mp hb with rfl|hb
    · have za := (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ => l j)).mp z a (mem_univ _)
      have zi := (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ => (t a j).1)).mp za i (mem_univ _)
      exact (t a i).2 zi x hx
    · exact p.2 w b hb a i x hx

theorem identity (h : A.Valid) (hn : 4 ≤ n) {bs : List Block} {d : ℤ}
    (cancel : residual A d bs = []) :
    (d:ℝ) * ((r:ℝ) * denom n) * ((∑ i, bill (s i)) - score T s) =
      20 * A.avg s (combine A bs) := by
  have f : A.avg s (residual A d bs) = 0 := by rw [cancel]; simp [Autos.avg,eval,tr]
  rw [residual,A.avg_tidy,A.avg_sub,A.avg_scale,A.avg_scale,
    avg_canonical A s h,A.target_identity s h hn,Int.cast_ofNat,sub_eq_zero] at f
  rw [mul_assoc]; exact f

theorem goal_of_cancel [NeZero r] (h : A.Valid) (hn : 4 ≤ n) {bs : List Block} {d : ℤ}
    (hd : 0 < d) (hg : bs.all Block.ok = true) (cancel : residual A d bs = []) :
    Goal m n T := by
  intro s
  have idn := identity A s h hn cancel
  have e := (combine_nn A s h hg).1
  have p : 0 < (d:ℝ) * ((r:ℝ) * denom n) :=
    mul_pos (by exact_mod_cast hd) (mul_pos (by exact_mod_cast NeZero.pos r) (den_pos hn))
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ p
  rw [idn]; exact mul_nonneg (by norm_num) e

end
end UI4.Small.Cert
