module

public import Four.Symmetry

@[expose] public section

open Matrix Zhang Recht Recht.Two Recht.Three
open scoped MatrixOrder ComplexOrder
namespace UI4.Small.Cert.Fast
variable {n r : ℕ} [NeZero n] [NeZero r] {m : Type*} [Fintype m] [DecidableEq m]
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace Harmonic
def seed (x : Poly) := (x.headD (0,[])).2.reverse

def gen (A : Autos n r) (w : Word) (l : List (ℤ × ℕ)) :=
  l.map fun (c,i) => (c,act A i w)

def average (A : Autos n r) (l : List (ℤ × ℕ)) (q : Poly) :=
  l.flatMap fun (c,i) => scale c (rename (act A (6-i)) q)

def check (A : Autos n r) (cs : List ℤ) (x : Poly) :=
  (mul (mul one (adj x)) one == gen A (seed x) cs.zipIdx) &&
    cs.zipIdx.all (fun u => act A (6-u.2) (act A u.2 (seed x)) == seed x) &&
    (sort (average A cs.zipIdx x) == sort (scale 6 x))

noncomputable def dual (A : Autos n r) (F : Word → ℝ) (w : Word) : List (ℤ × ℕ) → ℝ
  | [] => 0
  | (c,i)::l => c * F (act A (6-i) w) + dual A F w l

lemma avg_value (A : Autos n r) (F : Word → ℝ) (l : List (ℤ × ℕ)) (q : Poly) :
    value F (average A l q) = value (fun w => dual A F w l) q := by
  induction l with
  | nil => simp [average,value,dual]
  | cons t l ih =>
    obtain ⟨c,i⟩ := t
    change value F (scale c (rename (act A (6-i)) q) ++ average A l q) = _
    rw [val_append,value_scale,ih]
    clear ih
    induction q with
    | nil => simp [value,rename]
    | cons t q ihq =>
      obtain ⟨d,w⟩ := t
      change (c:ℝ) * value F ((d,act A (6-i) w)::rename (act A (6-i)) q) + _ = _
      rw [value_cons,value_cons,value_cons,dual]
      rw [← ihq]
      ring

def Eigen (A : Autos n r) (cs : List ℤ) (q : Poly) :=
  ∀ F : Word → ℝ, value (fun w => dual A F w cs.zipIdx) q = 6 * value F q

variable {A : Autos n r} {cs : List ℤ} {p q : Poly}

lemma eigen (h : check A cs p = true) : Eigen A cs p := by
  intro F
  rw [check,Bool.and_eq_true] at h
  have a := congrArg (value F) (beq_iff_eq.mp h.2)
  simp only [sort,val_sort_aux,avg_value,value_scale,Int.cast_ofNat] at a
  exact a

lemma Eigen.append (hp : Eigen A cs p) (hq : Eigen A cs q) :
    Eigen A cs (p++q) := by
  intro F
  rw [val_append,val_append,hp F,hq F,mul_add]

lemma Eigen.scale (hp : Eigen A cs p) (c : ℤ) :
    Eigen A cs (scale c p) := by
  intro F
  rw [value_scale,value_scale,hp F,mul_left_comm]

lemma eigen_mix (ts : LDL.Row) (xs : List Poly) (h : xs.all (check A cs) = true) :
    Eigen A cs (mix ts xs) := by
  induction ts generalizing xs with
  | nil => intro F; simp [value,mix]
  | cons c t ih =>
    cases xs with
    | nil => intro F; simp [value,mix]
    | cons p xs =>
      rw [List.all_cons,Bool.and_eq_true] at h
      exact ((eigen h.1).scale c).append (ih _ h.2)

lemma move (s : Fin n → Slot m ℂ 1) (h : A.Valid) (l : List (ℤ × ℕ)) (w : Word)
    (e : l.all (fun u => act A (6-u.2) (act A u.2 w) == w) = true) (q : Poly) :
    A.avg s (mul (gen A w l) q) = value (fun v => dual A (fun u => A.weight s (w++u)) v l) q := by
  rw [A.avg_value,val_mul,← avg_value]
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨c,i⟩ := t
    rw [List.all_cons,Bool.and_eq_true,beq_iff_eq] at e
    change value _ ((c,act A i w)::gen A w l) =
      value _ (scale c (rename (act A (6-i)) q) ++ average A l q)
    rw [value_cons,val_append,value_scale,ih e.2]
    have a (v) : A.weight s (act A i w ++ v) = A.weight s (w ++ act A (6-i) v) := by
      have b := A.map_weight s h (Autos.index r ((6-i)/8)) (Autos.index n ((6-i)%8)) (act A i w ++ v)
      rw [List.map_append] at b
      change A.weight s (act A (6-i) (act A i w) ++ act A (6-i) v) = _ at b
      rw [e.1] at b
      exact b.symm
    simp [value,rename,Function.comp_def,a]

end Harmonic

open Harmonic

def rowsAux3 : LDL.Table → List Poly → List Poly
  | (p::t)::g, x::xs =>
    mul [(6,seed x)] (scale p x ++ scale 2 (mix t xs)) :: rowsAux3 g xs
  | _, _ => []

def rows3 (_A : Autos n r) (_cs : List ℤ) (g : Block) := rowsAux3 g.g g.basis

lemma avg_reduced3 (A : Autos n r) (s : Fin n → Slot m ℂ 1) (h : A.Valid)
    (cs : List ℤ) (g : Block) (hl : g.left = .id) (hr : g.right = .id)
    (ok : g.basis.all (Harmonic.check A cs) = true) :
    A.avg s g.expansion = A.avg s (rows3 A cs g).flatten := by
  obtain ⟨l,r,xs,t⟩ := g
  change l = .id at hl
  change r = .id at hr
  subst l r
  change xs.all (Harmonic.check A cs) = true at ok
  change A.avg s (contribution one one t xs) = A.avg s (rowsAux3 t xs).flatten
  induction t generalizing xs with
  | nil => rfl
  | cons row t ih =>
    cases row with
    | nil => rfl
    | cons p u =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        rw [List.all_cons,Bool.and_eq_true] at ok
        have inv := ((eigen ok.1).scale p).append ((eigen_mix u xs ok.2).scale 2)
        have eq := ok.1
        rw [Harmonic.check,Bool.and_eq_true,Bool.and_eq_true] at eq
        rw [contribution,rowsAux3,List.flatten_cons,A.avg_add,A.avg_add,ih _ ok.2,
          beq_iff_eq.mp eq.1.1,Harmonic.move s h _ _ eq.1.2,inv _,A.avg_value s (mul _ _),val_mul]
        simp [value]

end UI4.Small.Cert.Fast
