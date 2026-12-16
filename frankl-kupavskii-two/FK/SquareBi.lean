module

public import EMC.CertificatePoly
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A bivariate version of EMC's rational certificate. The outer
variable is the parameter for density loss, the inner one the excess rank. -/
namespace FK.Cert.Bi

namespace P
export EMC.Cert.Poly (Coeffs ev plus prod ev_plus ev_prod pos ev_pos)
end P
abbrev Coeffs := List P.Coeffs

noncomputable def ev : Coeffs → ℝ × ℝ → ℝ
  | [], _ => 0
  | i :: is, z => P.ev i z.1 + z.2 * ev is z

def plus : Coeffs → Coeffs → Coeffs
  | [], bs => bs
  | as, [] => as
  | i :: is, j :: js => (P.plus i j) :: plus is js

def scale (i : P.Coeffs) : Coeffs → Coeffs
  | [] => []
  | j :: js => (P.prod i j) :: scale i js

def times : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | [i], bs => scale i bs
  | i :: j :: is, bs => plus (scale i bs) ([] :: times (j :: is) bs)

def pos : Coeffs → Bool
  | [] => false
  | i :: is => P.pos i && is.all (fun j => P.pos j)

theorem ev_plus (as bs : Coeffs) (z : ℝ × ℝ) :
    ev (plus as bs) z = ev as z + ev bs z := by
  induction as generalizing bs with
  | nil => simp [plus, ev]
  | cons i is ih =>
    cases bs with
    | nil => simp [plus, ev]
    | cons j js => simp [plus, ev, P.ev_plus, ih]; ring

theorem ev_scale (i : P.Coeffs) (as : Coeffs) (z : ℝ × ℝ) :
    ev (scale i as) z = P.ev i z.1 * ev as z := by
  induction as with
  | nil => simp [ev, scale]
  | cons j js ih => simp [ev, scale, P.ev_prod, ih]; ring

theorem ev_times (as bs : Coeffs) (z : ℝ × ℝ) :
    ev (times as bs) z = ev as z * ev bs z := by
  induction as with
  | nil => simp [times, ev]
  | cons i is ih =>
    cases is with
    | nil => simp [times, ev, ev_scale]
    | cons j js =>
      rw [times, ev_plus, ev_scale, ev, ih]
      simp [ev, EMC.Cert.Poly.ev]
      ring

theorem ev_pos {as : Coeffs} {z : ℝ × ℝ} (h : pos as) (hz : 0 ≤ z.1 ∧ 0 ≤ z.2) :
    0 < ev as z := by
  have nn : ∀ bs : Coeffs, (∀ i ∈ bs, P.pos i) → 0 ≤ ev bs z := by
    intro bs
    induction bs with
    | nil => simp [ev]
    | cons i is ih =>
      simp only [List.forall_mem_cons, ev]
      exact fun ⟨h₁,h₂⟩ => add_nonneg (P.ev_pos h₁ hz.1).le (mul_nonneg hz.2 (ih h₂))
  cases as with
  | nil => simp [pos] at h
  | cons i is =>
    simp [pos] at h
    exact add_pos_of_pos_of_nonneg (P.ev_pos h.1 hz.1)
      (mul_nonneg hz.2 (nn is h.2))

/-- An expression and its rational function certificate. When the check succeeds,
the denominator is positive and the evaluation agrees with the expression. -/
structure E where
  val : ℝ × ℝ → ℝ
  num : Coeffs
  den : Coeffs
  ok : Bool
  sound : ∀ z, 0 ≤ z.1 ∧ 0 ≤ z.2 → ok → 0 < ev den z ∧ val z = ev num z / ev den z

noncomputable section

instance (n : ℕ) : OfNat E n where
  ofNat := ⟨fun _ => (n : ℝ), [[n]], [[1]], true, by simp [ev, EMC.Cert.Poly.ev]⟩

/- The literals zero and one must evaluate to the corresponding real literals. -/
instance : OfNat E 0 where
  ofNat := ⟨fun _ => 0, [[0]], [[1]], true, by simp [ev, EMC.Cert.Poly.ev]⟩

instance : OfNat E 1 where
  ofNat := ⟨fun _ => 1, [[1]], [[1]], true, by simp [ev, EMC.Cert.Poly.ev]⟩

def var : E := ⟨Prod.fst, [[0,1]], [[1]], true, by simp [ev, EMC.Cert.Poly.ev]⟩
def varY : E := ⟨Prod.snd, [[0],[1]], [[1]], true, by simp [ev, EMC.Cert.Poly.ev]⟩
def prod (as : Coeffs) : Coeffs → Coeffs
  | [j] => scale j as
  | bs => times as bs

theorem ev_prod (as bs : Coeffs) (z : ℝ × ℝ) :
    ev (prod as bs) z = ev as z * ev bs z := by
  cases bs with
  | nil => simp [prod, ev_times]
  | cons i is =>
    cases is with
    | nil => simp [prod, ev, ev_scale, mul_comm]
    | cons j js => simp [prod, ev_times]

instance : Add E where
  add f g :=
    ⟨fun z => f.val z + g.val z,
      plus (prod f.num g.den) (prod f.den g.num),
      prod f.den g.den, f.ok && g.ok, by
        intro z hz hok
        obtain ⟨hf,hg⟩ := Bool.and_eq_true_iff.mp hok
        obtain ⟨pf,ef⟩ := f.sound z hz hf
        obtain ⟨pg,eg⟩ := g.sound z hz hg
        simp only [ev_plus, ev_prod, ef, eg]
        exact ⟨mul_pos pf pg, div_add_div _ _ pf.ne' pg.ne'⟩⟩

instance : Neg E where
  neg f :=
    ⟨fun z => -f.val z, scale [-1] f.num, f.den, f.ok, by
      intro z hz hok
      obtain ⟨pf,ef⟩ := f.sound z hz hok
      simp [ef, ev_scale, EMC.Cert.Poly.ev, pf, neg_div]⟩

instance : Sub E where sub f g := f + -g

instance : Mul E where
  mul f g :=
    ⟨fun z => f.val z * g.val z, prod f.num g.num, prod f.den g.den, f.ok && g.ok, by
      intro z hz hok
      obtain ⟨hf,hg⟩ := Bool.and_eq_true_iff.mp hok
      obtain ⟨pf,ef⟩ := f.sound z hz hf
      obtain ⟨pg,eg⟩ := g.sound z hz hg
      simp only [ev_prod, ef, eg]
      exact ⟨mul_pos pf pg, div_mul_div_comm ..⟩⟩

instance : Div E where
  div f g :=
    ⟨fun z => f.val z / g.val z, prod f.num g.den, prod f.den g.num,
      f.ok && g.ok && pos g.num, by
        intro z hz hok
        simp only [Bool.and_eq_true] at hok
        obtain ⟨pf,ef⟩ := f.sound z hz hok.1.1
        obtain ⟨pg,eg⟩ := g.sound z hz hok.1.2
        simp only [ev_prod, ef, eg]
        exact ⟨mul_pos pf (ev_pos hok.2 hz), by rw [div_eq_mul_inv (_ / _) (_ / _), inv_div, div_mul_div_comm]⟩⟩

def sq (f : E) : E :=
  { f * f with
    val := fun z => (f.val z)^2
    sound := by
      intro z hz hok
      rw [pow_two]
      exact (f*f).sound z hz hok }

def lt (f g : E) : Bool := (g-f).ok && pos (g-f).num
/-- Use a smaller rational expression after checking the equality by
cross multiplication. Both denominators have positive evaluation. -/
def short (f g : E) : E :=
  ⟨f.val, g.num, g.den, f.ok && g.ok && (prod f.num g.den == prod g.num f.den), by
    intro z hz hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨pf,ef⟩ := f.sound z hz hok.1.1
    obtain ⟨pg,eg⟩ := g.sound z hz hok.1.2
    refine ⟨pg, ?_⟩
    rw [ef, div_eq_div_iff pf.ne' pg.ne', ← ev_prod, ← ev_prod, hok.2]⟩

theorem lt_sound {f g : E} (h : lt f g) {z : ℝ × ℝ} (hz : 0 ≤ z.1 ∧ 0 ≤ z.2) :
    f.val z < g.val z := by
  obtain ⟨ho,hp⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨pd,e⟩ := (g-f).sound z hz ho
  apply sub_pos.mp
  change 0 < (g-f).val z
  rw [e]
  exact div_pos (ev_pos hp hz) pd

end

end FK.Cert.Bi
