module

public import FiniteMany

@[expose] public section

open Set Real
noncomputable section
namespace TwoColours.Cells

/-- Endpoints used by the reverse scan. Only q = 1-v needs both bounds. -/
structure Row where
  qlo : ℝ
  qhi : ℝ
  price : ℝ
  y : ℝ
  speed : ℝ
  b : ℝ
  A : ℝ
  t : ℝ

variable {r : ℕ} {C : Clock r} {R dh dy m : ℝ → ℝ} {z : Prices}
    {p δ X Y E : ℝ} {n : ℕ}
structure Row.Covers (a : Row) (C : Clock r) (R dh m : ℝ → ℝ) (p : ℝ) : Prop where
  pos : 0 < a.qlo
  lo : a.qlo ≤ 1-p
  hi : 1-p ≤ a.qhi
  rate : R p ≤ a.price
  cap : eta C p ≤ a.y
  slope : dh p ≤ a.speed
  scale : scaleB C m 2 p * factor C p ≤ a.b
  budget : ratio C p ≤ a.A
  theta_le : theta C p ≤ a.t

/-- Each suffix value bounds this row's contribution and the next suffix.
The inequality formulation allows rounding upwards. -/
def Row.check (a : Row) (upper S X Y : ℝ) : Prop :=
  a.price*a.y*a.qhi^2 ≤ S ∧
  2*a.b*(a.y*(1+(upper-2)*a.y/2)+a.speed*(S/a.qlo^2)) ≤ X ∧
  a.A*a.price*a.t^2*(11/4) ≤ Y

variable {a : Row} {upper S : ℝ}
lemma Row.bounds (h : Shape C R z) (s : SmoothClock C dh dy m)
    (hr : 5 ≤ r) (hu : (r:ℝ) ≤ upper) (hp : p ∈ Ioo (0:ℝ) 1)
    (cover : a.Covers C R dh m p) (check : a.check upper S X Y) :
    R p*eta C p*(1-p)^2 ≤ S ∧
    2*(scaleB C m 2 p * factor C p) *
      (eta C p*(1+((r:ℝ)-2)*eta C p/2)+dh p*(S/(1-p)^2)) ≤ X ∧
    ratio C p * R p * theta C p^2 * (11/4) ≤ Y := by
  have hq := sub_pos.mpr hp.2
  have hq0 := cover.pos
  have hprice := h.nn _ hp
  have hy := eta_nn C hp
  have hd := s.dh_nn hp
  have hb := mul_nonneg (s.scale_nn 2 hp) (zero_le_one.trans (le_max_left 1 (C.h p/(3*p*(1-eta C p)))))
  change 0 ≤ scaleB C m 2 p * factor C p at hb
  have ht : 0 ≤ theta C p := div_nonneg hy (C.hpos (Ioo_subset_Icc_self hp)).le
  have ha := ratio_nn C hp
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
  have hru := sub_nonneg.mpr (hr'.trans hu)
  have hrr := sub_nonneg.mpr hr'
  have hp' := hprice.trans cover.rate
  have hy' := hy.trans cover.cap
  have hd' := hd.trans cover.slope
  have hb' := hb.trans cover.scale
  have ha' := ha.trans cover.budget
  have hw : R p*eta C p*(1-p)^2 ≤ S := by
    apply le_trans _ check.1
    gcongr
    · exact cover.rate
    · exact cover.cap
    · exact cover.hi
  have hs := (show 0 ≤ R p*eta C p*(1-p)^2 by positivity).trans hw
  refine ⟨hw,le_trans ?_ check.2.1,le_trans ?_ check.2.2⟩
  · gcongr <;> first | exact cover.cap | exact cover.scale | exact cover.lo |
      exact cover.slope
  · gcongr <;> first | exact cover.rate | exact cover.theta_le | exact cover.budget

/-- The table is indexed by increasing probability. Adjacent checks
suffice to propagate all later prices to the current row. -/
theorem scan (hr : 5 ≤ r) (hu : (r:ℝ) ≤ upper)
    (h : Shape C R z) (s : SmoothClock C dh dy m)
    (hd : δ ∈ Ico (0:ℝ) 1) (cap : ∀ v ∈ Ioo (0:ℝ) 1, eta C v ≤ δ)
    (stop : ∀ v ∈ Ioo (0:ℝ) 1, E ≤ v → C.h v = v ∧ R v = 0)
    (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (rows : Fin (n+1) → Row) (i : ℝ → Fin (n+1)) (S : Fin (n+1) → ℝ)
    (inc : MonotoneOn i (Ioo 0 E))
    (dec : ∀ j : Fin n, S j.succ ≤ S j.castSucc)
    (ok : ∀ j, (rows j).check upper (S j) X Y)
    (cover : ∀ v ∈ Ioo (0:ℝ) 1, v < E → (rows (i v)).Covers C R dh m v)
    (cut : ∀ v ∈ Ioo (0:ℝ) 1, v < E → ∀ k, 2 ≤ k → k ≤ r-1 →
      z k v ≤ (1-C.h v)*(1+1/(↑(r-1-2:ℕ):ℝ)))
    (total : (1+Real.sqrt ((upper-3)*δ/(1-δ)))*(X+Y) ≤ 127/128) :
    ManyTest C R z dh m δ X Y := by
  have ha : Antitone S := Fin.antitone_iff_succ_le.mpr dec
  have hb := fun v hv hE => Row.bounds h s hr hu hv (cover v hv hE) (ok _)
  refine many hr h hd cap stop hx hy (fun v => S (i v)) ?_
    (fun v hv hE => (hb v hv hE).2.1) (fun v hv hE => (hb v hv hE).2.2) cut ?_
  · intro v hv hE p hp hvp
    rcases lt_or_ge p E with hpE|hpE
    · exact (hb p hp hpE).1.trans (ha (inc ⟨hv.1,hE⟩ ⟨hp.1,hpE⟩ hvp))
    rw [(stop p hp hpE).2,zero_mul,zero_mul]
    exact le_trans (mul_nonneg (mul_nonneg (h.nn v hv) (eta_nn C hv)) (sq_nonneg _))
      (hb v hv hE).1
  · refine le_trans ?_ total
    have hδ := hd.1
    have hδ' := sub_pos.mpr hd.2
    rw [Nat.cast_sub (by omega : 2 ≤ r-1),Nat.cast_sub (by omega : 1 ≤ r),
      Nat.cast_one,Nat.cast_ofNat]
    gcongr (1+Real.sqrt (?_*δ/(1-δ)))*(X+Y)
    linarith

end TwoColours.Cells
