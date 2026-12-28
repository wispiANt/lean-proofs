module

public import ExactLowTests
public import BlockProgram

@[expose] public section

/- Rank-four specialization. Retain the existing checks, data structures,
and the transfer and zero-cost arguments. Only the rank bound changes. -/

-- From FiniteMany.lean
open Set Real
noncomputable section
namespace TwoColours.Cells

variable {r : ℕ} {C : Clock r} {R : ℝ → ℝ} {z : Prices} {v : ℝ}

lemma widen_boundLow (hr : 4 ≤ r) (h : Shape C R z) (hv : v ∈ Ioo (0:ℝ) 1)
    {k : ℕ} (hu : k ≤ r-1)
    (hz : z k v ≤ (1-C.h v)*(1+1/(↑(r-1-2:ℕ):ℝ))) :
    widen C z k v^(r-1-2) ≤ 11/4 := by
  let N := r-1-2
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by unfold N; omega)
  have hq := sub_pos.mpr hv.2
  have ha : (1-C.h v)/(1-v) = 1-eta C v := by
    unfold eta
    field_simp
    ring
  have hb : widen C z k v ≤ 1+1/(N:ℝ) := by
    unfold widen
    refine (add_le_add_right (div_le_div_of_nonneg_right hz hq.le) _).trans ?_
    rw [mul_div_right_comm,ha]
    nlinarith [mul_nonneg (eta_nn C hv) (show 0 ≤ 1/(N:ℝ) by positivity)]
  calc
    _ ≤ exp (1/(N:ℝ))^N := pow_le_pow_left₀ (zero_le_one.trans (h.widen_ge hu hv))
      (hb.trans (by linarith [add_one_le_exp (1/(N:ℝ))])) N
    _ = exp 1 := by rw [← exp_natCast_mul,mul_one_div,div_self hn.ne']
    _ ≤ _ := by linarith [exp_one_lt_d9]


/-- Smajor v bounds the suffix maximum of R(p) η(p) (1-p)².
The charge vanishes beyond the end E of the strip. -/
theorem manyLow (hr : 4 ≤ r) (h : Shape C R z) {m dh : ℝ → ℝ}
    {δ X Y E : ℝ} (hd : δ ∈ Ico (0:ℝ) 1)
    (cap : ∀ v ∈ Ioo (0:ℝ) 1, eta C v ≤ δ)
    (stop : ∀ v ∈ Ioo (0:ℝ) 1, E ≤ v → C.h v = v ∧ R v = 0)
    (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (Smajor : ℝ → ℝ)
    (suf : ∀ v ∈ Ioo (0:ℝ) 1, v < E → ∀ p ∈ Ioo (0:ℝ) 1, v ≤ p →
      R p * eta C p * (1-p)^2 ≤ Smajor v)
    (early : ∀ v ∈ Ioo (0:ℝ) 1, v < E →
      2*(scaleB C m 2 v * factor C v) *
        (eta C v*(1+((r:ℝ)-2)*eta C v/2)+dh v*(Smajor v/(1-v)^2)) ≤ X)
    (late : ∀ v ∈ Ioo (0:ℝ) 1, v < E → ratio C v * R v * theta C v^2 * (11/4) ≤ Y)
    (cut : ∀ v ∈ Ioo (0:ℝ) 1, v < E → ∀ k, 2 ≤ k → k ≤ r-1 →
      z k v ≤ (1-C.h v)*(1+1/(↑(r-1-2:ℕ):ℝ)))
    (total : (1+Real.sqrt (((r-1-2:ℕ):ℝ)*δ/(1-δ)))*(X+Y) ≤ 127/128) :
    ManyTest C R z dh m δ X Y := by
  refine ⟨hd,cap,hx,hy,?_,?_,total⟩
  · intro v hv p hp hvp
    have hf := factor_ok hv ((cap v hv).trans_lt hd.2)
    rcases lt_or_ge v E with hvE|hvE
    · refine ⟨Smajor v/(1-v)^2,factor C v,?_,le_max_left _ _,hf,?_⟩
      · rw [div_pow,← mul_div_assoc]
        exact div_le_div_of_nonneg_right (suf v hv hvE p hp hvp) (sq_nonneg _)
      rw [mul_assoc 2,show 1-eta C v+r*eta C v/2 = 1+((r:ℝ)-2)*eta C v/2 by ring]
      exact early v hv hvE
    refine ⟨0,factor C v,?_,le_max_left _ _,hf,?_⟩
    · rw [(stop p hp (hvE.trans hvp)).2,zero_mul,zero_mul]
    rw [show eta C v = 0 by simp [eta,(stop v hv hvE).1]]
    simpa using hx
  · intro k hk hu p hp
    rcases lt_or_ge p E with hpE|hpE
    · exact (mul_le_mul_of_nonneg_left (widen_boundLow hr h hp hu (cut p hp hpE k hk hu))
        (mul_nonneg (mul_nonneg (ratio_nn C hp) (h.nn _ hp)) (sq_nonneg _))).trans (late p hp hpE)
    rw [(stop p hp hpE).2,mul_zero,zero_mul,zero_mul]
    exact hy

end TwoColours.Cells

-- From FiniteScan.lean
open Set Real
noncomputable section
namespace TwoColours.Cells
variable {r : ℕ} {C : Clock r} {R dh dy m : ℝ → ℝ} {z : Prices}
    {p δ X Y E : ℝ} {n : ℕ}
variable {a : Row} {upper S : ℝ}
lemma Row.boundsLow (h : Shape C R z) (s : SmoothClock C dh dy m)
    (hr : 4 ≤ r) (hu : (r:ℝ) ≤ upper) (hp : p ∈ Ioo (0:ℝ) 1)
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
theorem scanLow (hr : 4 ≤ r) (hu : (r:ℝ) ≤ upper)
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
  have hb := fun v hv hE => Row.boundsLow h s hr hu hv (cover v hv hE) (ok _)
  refine manyLow hr h hd cap stop hx hy (fun v => S (i v)) ?_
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

-- From FiniteCheck.lean
open Set Real
namespace TwoColours.Cells
open Reduced
variable {upper X Y δ : Fr}
variable {n : ℕ}
theorem acceptedLow {r : ℕ} {C : Clock r} {R dh dy m : ℝ → ℝ} {z : Prices}
    {E : ℝ} {a : Fin (n+1) → Entry}
    (hr : 4 ≤ r) (hu : (r:ℝ) ≤ upper.val)
    (h : Shape C R z) (s : SmoothClock C dh dy m)
    (hd : δ.val < 1) (cap : ∀ v ∈ Ioo (0:ℝ) 1, eta C v ≤ δ.val)
    (stop : ∀ v ∈ Ioo (0:ℝ) 1, E ≤ v → C.h v = v ∧ R v = 0)
    (i : ℝ → Fin (n+1)) (inc : MonotoneOn i (Ioo 0 E))
    (cover : ∀ v ∈ Ioo (0:ℝ) 1, v < E → (a (i v)).row.Covers C R dh m v)
    (cut : ∀ v ∈ Ioo (0:ℝ) 1, v < E → ∀ k, 2 ≤ k → k ≤ r-1 →
      z k v ≤ (1-C.h v)*(1+1/(↑(r-1-2:ℕ):ℝ)))
    (ok : accept upper δ X Y a) : ManyTest C R z dh m δ.val X.val Y.val := by
  have hu' : 3 ≤ upper.val := le_trans (by exact_mod_cast (show 3 ≤ r by omega)) hu
  simp only [accept,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,forall_const,
    Fr.vle] at ok
  exact scanLow hr hu h s ⟨δ.nn,hd⟩ cap stop X.nn Y.nn (fun j => (a j).row) i
    (fun j => (a j).suffix.val) inc ok.2 (fun j => Entry.sound (by linarith) (ok.1.2 j))
    cover cut (total_ok hu' hd ok.1.1)

end TwoColours.Cells

-- From BlockSingle.lean
open Set
namespace TwoColours.Cells
open Reduced

variable {r L H n prec : ℕ} {C : Clock r} {R dh dy m : ℝ → ℝ} {E : ℝ} {u : Prices}
    {tab : Fin (n+1) → Band} {b : Budget} {index : ℝ → Fin (n+1)}
theorem singleLow (hr : 4 ≤ r) (hL : 1 ≤ L) (hl : L ≤ r-1) (hu : r-1 ≤ H)
    (s : SmoothClock C dh dy m) (strict : StrictMonoOn C.h (Icc 0 1))
    (anti : AntitoneOn (eta C) (Ico 0 1)) (nn : ∀ v ∈ Ioo (0:ℝ) 1, 0 ≤ R v)
    (prop : Proposals u)
    (stop : ∀ v ∈ Ioo (0:ℝ) 1, E ≤ v → C.h v = v ∧ R v = 0)
    (inc : MonotoneOn index (Ioo 0 E))
    (cover : ∀ v ∈ Ioo (0:ℝ) 1, v < E → (tab (index v)).Covers C R dh m u v)
    (high : High C R m b.Y.val b.M.val b.P.val b.F.val)
    (zero : ∀ l p q : ℝ, 0 < l → l ≤ p → p < 1 → l ≤ q → q < 1 →
      zeroCost C dh m l p + singleLate C R (cuts C u) 0 q ≤ b.B.val)
    (small : ∀ j ∈ Icc (1:ℕ) 2, ∀ p ∈ Ioo (0:ℝ) 1,
      EarlyTest C R (cuts C u) dh m j p (b.A j).val)
    (ok : positive tab L H prec b = true) :
    ∃ α D : ℕ → ℝ, SingleTest C R (cuts C u) dh m b.B.val α D := by
  have pos := index_tests hL hl hu s nn prop stop inc cover small ok
  rw [positive,Bool.and_eq_true] at ok
  obtain ⟨hJ,hy,ht⟩ := Budget.sound (by omega : 2 ≤ r) hu ok.1
  refine truncated (J := b.J) high s (shape prop anti nn) (by omega) hy strict
    (fun p _ => by simp [cuts]) ?_ zero (fun j _ => (b.A j).nn)
    (fun j hj => (pos j hj).1) (fun j hj => (pos j hj).2) ht
  intro j hj p hp
  have h := sub_le_sub_left (C.hm (by simp) (Ioo_subset_Icc_self hp) hp.1.le) (1:ℝ)
  have hj' := hj.1
  simp [cuts,stretch,prop.high (j+1) (by omega) p hp,min_eq_right h]

end TwoColours.Cells

-- From BlockProgram.lean
open Set
namespace TwoColours.Cells
open Reduced
namespace Program

variable {n r : ℕ} (a : Program n)
variable {a} {C : Clock r} {R dh dy m : ℝ → ℝ} {u : Prices}
    {E startAt : ℝ} {index : ℝ → Fin (n+1)}
    (ok : a.Checked) (lo : a.L ≤ r-1) (hi : r-1 ≤ a.H)
    (h : a.Models C R dh dy m u E index startAt)
include ok lo hi h
theorem soundLow (hr : 4 ≤ r) : Weighted r := by
  have sh := shape h.prop h.anti h.nn
  have zero := Zero.ZRow.sound ok.scale
    (show Zero.Context C R (cuts C u) dh dy m from
      ⟨by omega,h.smooth,sh,fun _ _ => by simp [cuts]⟩)
    h.start h.grid h.right (Zero.Tile.accept ok.zero ok.tail)
  obtain ⟨α,D,one⟩ := singleLow hr (le_trans (by decide : 1 ≤ 3) ok.lower) lo hi
    h.smooth h.strict h.anti h.nn h.prop h.stop h.inc h.band h.high zero
    (fun _ hj => early ok lo hi h hj) ok.positive
  have hu : (r:ℝ) ≤ (Fr.nat (a.H+1)).val := by
    rw [Fr.vnat]
    exact_mod_cast (show r ≤ a.H+1 by omega)
  refine weighted_of_two_testsLow hr sh h.smooth h.budget ?_
    (acceptedLow hr hu sh h.smooth h.cap h.below h.stop index h.inc h.many
      (fun _ hv _ _ hj _ => cut_cap h.prop C hv hj) ok.many) one
  intro p hp hlt
  have he : p < E := lt_of_not_ge fun he => hlt.ne (h.stop p hp he).1.symm
  exact (h.price p hp he).sound (by omega) (div_pos hp.1 (sub_pos.mpr hp.2))
    (C.budget p hp).1

end Program
end TwoColours.Cells
