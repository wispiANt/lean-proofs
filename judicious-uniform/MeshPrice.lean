module

public import MeshValues
public import BlockPrice

@[expose] public section

/-! Per-cell price certificates. Entropy cells have no external proof
obligation. Interpolation takes the two endpoint free bounds on the
cell's odds interval. -/
open Set Real
namespace TwoColours.Cells
open Reduced

inductive Quote
  | entropy (N L : Fr)
  | band (l u A B : Fr)

namespace Quote

def odds (x : Fr) := x.div ((Fr.nat 1).sub x)
def check (H steps scale : ℕ) (y g fee : Fr) : Quote → Bool
  | .entropy N L => Price.entropy H steps scale (odds y) g N L fee
  | .band l u A B => Price.band l u A B g fee

def Evidence (H : ℕ) (x y : Fr) : Quote → Prop
  | .entropy _ _ => True
  | .band l u A B => ∀ ρ ∈ Icc (odds x).val (odds y).val,
      FreeBound H ρ l.val A.val ∧ FreeBound H ρ u.val B.val

variable {x y g fee : Fr} {n H steps scale : ℕ} {v τ : ℝ} {q : Quote}

lemma odds_eq (h : x.val < 1) : (odds x).val = x.val/(1-x.val) := by
  simp only [odds,Fr.vdiv,Fr.vsub,Fr.vnat,Nat.cast_one,max_eq_right (sub_nonneg.mpr h.le)]

theorem sound (hn : n ≤ H) (hH : 0 < H) (hv : 0 < v) (h : v ∈ Ico x.val y.val)
    (hy : y.val < 1) (hg : g.val ≤ 1-τ) (e : Evidence H x y q)
    (ok : check H steps scale y g fee q = true) :
    Price n (v/(1-v)) τ fee.val := by
  have hv1 := h.2.trans hy
  have hp := sub_pos.mpr hv1
  have ho : v/(1-v) ∈ Icc (odds x).val (odds y).val := by
    rw [odds_eq (h.1.trans_lt hv1),odds_eq hy]
    exact ⟨div_le_div₀ hv.le h.1 hp (sub_le_sub_left h.1 _),
      div_le_div₀ (Fr.nn _) h.2.le (sub_pos.mpr hy) (sub_le_sub_left h.2.le _)⟩
  cases q with
  | entropy N L => exact Price.entropy_ok hn ho.2 hg le_rfl ok
  | band l u A B =>
    obtain ⟨ha,hb⟩ := e _ ho
    exact Price.band_ok hn hH (div_pos hv hp) hg le_rfl ha hb ok
end Quote

namespace Mesh
variable (t : Mesh)

def slack (i : ℕ) := (Fr.nat 1).sub (t.piece i).tau.hi
def initialBase := (Fr.nat 1).sub (t.w.c.pow 2)
def initialCost := t.w.lam.mul (((Fr.nat 1).sub ((Fr.nat 2).mul (t.x 0))).sub t.w.c)
def initialSlack := (Fr.nat 1).sub ((t.initialBase.upperPow t.l t.prec).div
  ((Fr.nat 1).add t.initialCost))

def priced (q : ℕ → Quote) :=
  (t.x 0).le t.w.F &&
    Price.entropy (t.H-1) t.steps t.scale (Fr.nat 1) t.initialSlack
      (Fr.nat (t.H-1)) t.initialL t.initialFee &&
    (List.range t.count).all fun i =>
    !((Fr.nat 1).le (t.x (i+1))) &&
    (q i).check (t.H-1) t.steps t.scale (t.x (i+1)) (t.slack i) (t.cells i).band.fee

def evidence (q : ℕ → Quote) :=
  ∀ i < t.count, (q i).Evidence (t.H-1) (t.x i) (t.x (i+1))

variable {t} {q : ℕ → Quote} {r : ℕ}

lemma initial_slack (hl : t.l ≤ r) (h : (t.x 0).val ≤ t.w.F.val)
    (k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val)
    {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (h0 : v < (t.x 0).val) :
    t.initialSlack.val ≤ 1-k.clock.τ v := by
  have hj := h.trans_lt k.f.2
  have hc := k.join.1
  have ht := k.join.2
  have hp : 0 < 1-t.w.c.val^2 := by nlinarith
  have hb : t.initialBase.val = 1-t.w.c.val^2 := by
    simp [initialBase,max_eq_right hp.le]
  have hx : t.initialCost.val = t.w.lam.val*(1-2*(t.x 0).val-t.w.c.val) := by
    simp only [initialCost,Fr.vmul,Fr.vsub,Fr.vnat,Nat.cast_ofNat,Nat.cast_one,
      max_eq_right (by linarith : 0 ≤ 1-2*(t.x 0).val),
      max_eq_right (by linarith : 0 ≤ 1-2*(t.x 0).val-t.w.c.val)]
  have le : 1+t.initialCost.val ≤ exp (t.w.lam.val*(1-2*v-t.w.c.val)) := by
    rw [hx,add_comm]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) t.w.lam.nn) _).trans
      (add_one_le_exp _)
  have h1 : t.initialBase.val ≤ 1 := by rw [hb]; nlinarith
  have pow := (pow_le_pow_of_le_one t.initialBase.nn h1 hl).trans
    (Fr.upperPow_ok h1 t.l t.prec)
  rw [hb] at pow
  rw [initialSlack,Fr.vsub,Fr.vnat,Nat.cast_one,Fr.vdiv,Fr.vadd,Fr.vnat,Nat.cast_one]
  refine max_le (sub_nonneg.mpr (k.clock.budget v hv).2) (sub_le_sub_left ?_ _)
  change exp (-phi r t.w.c.val t.w.lam.val v) ≤ _
  rw [phi,ite_eq_left (h0.trans hj),neg_mul,neg_add,neg_neg,exp_add,exp_natCast_mul,
    exp_log hp,exp_neg,← div_eq_mul_inv]
  exact div_le_div₀ (Fr.nn _) pow (add_pos_of_pos_of_nonneg zero_lt_one t.initialCost.nn) le

theorem admissible (hl : t.l ≤ r) (hu : r ≤ t.H) (ok : t.check = true)
    (pr : t.priced q = true) (e : t.evidence q)
    (k : Knots r t.w.F.val t.w.E.val t.w.L.val t.w.c.val t.w.lam.val)
    (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) (he : v < t.w.E.val) :
    Price (r-1) (v/(1-v)) (k.clock.τ v) (t.price t.initialFee v) := by
  simp only [priced,Bool.and_eq_true,Fr.vle,
    List.all_eq_true,List.mem_range] at pr
  have hr := k.rank
  have hn : r-1 ≤ t.H-1 := by omega
  have ht := (k.clock.budget v hv).2
  obtain ⟨_,valid⟩ := realize hl hu ok t.initialFee
  rw [price,ite_eq_left he]
  rcases lt_or_ge v (t.x 0).val with h|h
  · have miss : ¬∃ i, t.hit v i := by
      rintro ⟨i,_,hi,_⟩
      exact (not_le.mpr h) ((valid.knots (Nat.zero_le i)).trans hi)
    rw [value,dite_eq_right miss]
    have ho : v/(1-v) ≤ (Fr.nat 1).val := by
      rw [Fr.vnat,Nat.cast_one]
      exact (div_le_one (sub_pos.mpr hv.2)).mpr (by linarith [pr.1.1,k.half])
    exact Price.entropy_ok hn ho (initial_slack hl pr.1.1 k hv h) le_rfl pr.1.2
  obtain ⟨i,hi,hv',_,htau⟩ := valid.locate v hv h he
  rw [read ok (show t.hit v i from ⟨hi,hv'⟩)]
  have p := pr.2 i hi
  have hy : (t.x (i+1)).val < 1 := by
    by_contra! h'
    have h'' : (Fr.nat 1).le (t.x (i+1)) = true := by simpa using h'
    simp [h''] at p
  have hg : (t.slack i).val ≤ 1-k.clock.τ v := by
    rw [slack,Fr.vsub,Fr.vnat,Nat.cast_one]
    exact max_le (sub_nonneg.mpr ht) (sub_le_sub_left htau.2 _)
  exact Quote.sound hn (by omega) hv.1 hv' hy hg (e i hi) p.2

end Mesh
end TwoColours.Cells
