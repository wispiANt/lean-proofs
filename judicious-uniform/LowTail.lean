module

public import MiddleCertificate
public import LeastPrice

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr TwoColours.Cells
namespace AllColours.Bounded.Block
def tailQ (B : Block) := (nat 1).sub ((Fr.frac 5 2).div (nat B.h))
def tailD (B : Block) :=
  (nat 1).add ((B.t.hi.sub (nat 1)).mul (B.tailQ.pow B.h))
def tailDen (B : Block) :=
  (((nat B.l).mul (B.t.lo.add ((Fr.frac 5 2).div (nat B.h)))).div B.tailD).sub
    ((nat (B.h-1)).mul B.tailQ)
def tailHi (B : Block) := (((nat 1).add B.t.hi).mul B.tailD).div B.tailDen
def tailCheck (B : Block) (G : Grid) :=
  (Span.pt B.tailDen).positive &&
    B.tailHi.le ((nat (G.o (G.n-1))).div (nat G.q))

variable {r : ℕ} {a b d w s u m p v : ℝ} {P : Data r a b d w} {B : Block}
lemma tail_point_low (e : B.Fits P) (eh : B.h = r) (hp : 0 < B.tailDen.val)
    (hs : 5/2 ≤ s) (hu : s ≤ u) (hur : u < r)
    (hm : den r (a/b) s ≤ Q r s * m) :
    X₀ r (a/b) s m * V₀ r (a/b) u ≤ B.tailHi.val := by
  let t := a/b
  have ht : 4/3 ≤ t := P.lo
  have hr4 := P.rank
  change den r t s ≤ _ at hm
  change X₀ r t s m * V₀ r t u ≤ _
  have rp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have tp : 0 < t := by linarith
  have qs : 0 < Q r s := sub_pos.mpr ((div_lt_one rp).mpr (hu.trans_lt hur))
  have qu : 0 < Q r u := sub_pos.mpr ((div_lt_one rp).mpr hur)
  have weak : Q r s ≤ 1 := sub_le_self _ (div_nonneg (by linarith) rp.le)
  have mono : Q r u ≤ Q r s := sub_le_sub_left (div_le_div_of_nonneg_right hu rp.le) _
  have tp' : 0 ≤ t-1 := by linarith
  have ds : 0 < D r t s := by unfold D; positivity
  have du : 1 ≤ D r t u := le_add_of_nonneg_right (by positivity)
  have hq : Q r s ≤ B.tailQ.val := by
    simp only [tailQ,Fr.frac,Fr.vsub,vdiv,vnat,eh,Nat.cast_one,Nat.cast_ofNat,Q]
    exact (sub_le_sub_left (div_le_div_of_nonneg_right hs rp.le) _).trans (le_max_right _ _)
  have hd : D r t s ≤ B.tailD.val := by
    simp only [tailD,vadd,vnat,Nat.cast_one,vmul,Fr.vsub,vpow,eh,D]
    exact add_le_add le_rfl (mul_le_mul
      ((sub_le_sub_right e.odds.2 1).trans (le_max_right _ _))
      (pow_le_pow_left₀ qs.le hq _) (by positivity) (le_max_left _ _))
  have dn : B.tailDen.val ≤ den r t s := by
    have hn := P.rank
    have hraw : 0 < (((nat B.l).mul (B.t.lo.add ((Fr.frac 5 2).div (nat B.h)))).div B.tailD).val -
        ((nat (B.h-1)).mul B.tailQ).val := by
      rw [tailDen,Fr.vsub] at hp
      exact (lt_max_iff.mp hp).resolve_left (lt_irrefl _)
    rw [tailDen,Fr.vsub,max_eq_right hraw.le]
    simp only [vdiv,vmul,vadd,Fr.frac,vnat,eh,Nat.cast_ofNat,Nat.cast_sub (by omega : 1 ≤ r),
      Nat.cast_one,den]
    have h1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    apply sub_le_sub _ (mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr h1))
    exact div_le_div₀ (by positivity) (mul_le_mul (Nat.cast_le.mpr e.rank.1)
      (add_le_add e.odds.1 (div_le_div_of_nonneg_right hs rp.le))
      (add_nonneg B.t.lo.nn (by positivity)) rp.le) ds hd
  have pos := hp.trans_le dn
  have mp := pos.trans_le hm
  have v : V₀ r t u ≤ t * Q r s :=
    mul_le_mul (div_le_self tp.le du) mono qu.le tp.le
  calc
    _ ≤ X₀ r t s m * (t * Q r s) := by
      apply mul_le_mul_of_nonneg_left v
      unfold X₀
      positivity
    _ = (1+t)*D r t s / (Q r s*m) := by
      unfold X₀
      field_simp
    _ ≤ (1+t)*D r t s / den r t s := div_le_div_of_nonneg_left (by positivity) pos hm
    _ ≤ _ := by
      rw [tailHi,vdiv,vmul,vadd,vnat,Nat.cast_one]
      exact div_le_div₀ (mul_nonneg (add_nonneg zero_le_one B.t.hi.nn) B.tailD.nn)
        (mul_le_mul (add_le_add le_rfl e.odds.2) hd ds.le (add_nonneg zero_le_one B.t.hi.nn)) hp dn

lemma low_tail (P : Data r a b d w) (e : B.Fits P) (eh : B.h = r) (hd : 0 < B.tailDen.val)
    (R : ℝ → ℝ)
    (hv : v ∈ Ioo (0:ℝ) 1) (he : a+w ≤ v) (hs : 5/2 ≤ Data.coord r a b v)
    (hp : p ∈ Ioo (0:ℝ) 1) (h : v ≤ p) : P.early R 1 0 p v ≤ B.tailHi.val := by
  have hb := P.hb
  have hq := sub_pos.mpr hv.2
  have ht := div_pos P.ha hb
  have hu : Data.coord r a b p < r := by
    have H := (P.coord_eq p).1
    unfold Q at H
    exact (div_lt_one P.rank_pos).mp (by linarith [div_pos (sub_pos.mpr hp.2) hb])
  have hm : Data.coord r a b v ≤ Data.coord r a b p :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_sub_right h _) hb.le) P.rank_pos.le
  apply le_trans _ (tail_point_low e eh hd hs hm hu (P.tail_den hv he))
  rw [P.early_zero_tail R hv he hp h,Data.pref,show P.clock.h v = v from (P.right he).1,
    P.tilt_eq hv,P.tilt_eq hp,X₀,V₀,(P.coord_eq p).1,(P.coord_eq v).1,
    show 1+a/b = 1/b by field_simp; linarith [P.sum]]
  exact le_of_eq (by field_simp)

end AllColours.Bounded.Block
namespace AllColours.Bounded.Data
open Block
variable {r f : ℕ} {a b d w : ℝ} (P : Data r a b d w) (R : ℝ → ℝ)
    (G : Grid) (M : Mesh)

set_option maxHeartbeats 600000 in
theorem local_low {W : Block} (e : W.Fits P) (eh : W.h = r) (tail : W.tailCheck G) (ok : G.check) (hg : G.guard f)
    (B : P.MeshBoxes R G M f) : P.Local R G M := by
  have g := Grid.of_guard hg
  have hn := B.size
  have hp0 (s : ℕ) (hs : 0 < s) : a ≤ M.x s := B.first.symm.trans_le (M.mono hs)
  refine ⟨hn,g.qp,g.mass,?_,?_,?_,?_⟩
  · intro j hj s hs p hp hpc v hv hvc
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans hp.2⟩
    rcases eq_zero_or_pos s with e|h
    · subst s
      have hh := hvc.2.trans_eq B.first
      rw [P.first R hv' hp hv.2.le (by decide : 0 ≤ 1)]
      simp only [X,(P.left hh).2,mul_zero,zero_mul,zero_div,add_zero,Grid.table,Grid.cost,g.left]
      exact B.left v hv' hh
    rcases lt_or_ge s (G.n-1) with he|he
    · have ha := (hp0 _ h).trans hvc.1.le
      have ht := zero_lt_one.trans_le (P.toSplit.tilt_ge r hp (ha.trans hv.2.le))
      have hb := P.hb
      have hq := sub_pos.mpr hp.2
      have hv0 : 0 ≤ P.V 0 p := by simp only [V,pow_zero]; positivity
      rw [P.first R hv' hp hv.2.le (by decide : 0 ≤ 1)]
      apply (add_le_add (B.ord s h he v hv' hvc)
        (mul_le_mul (B.coeff s h he v hv' hvc) (B.terminal j (by omega) (by omega) p hp hpc)
          hv0 (by positivity))).trans
      simp only [Grid.table,Grid.cost,Nat.cast_add,Nat.cast_mul,g.scale,add_div,sq,div_mul_div_comm,
        le_refl]
    have heq : s = G.n-1 := by omega
    have hv0 := (M.mono he).trans hvc.1.le
    have hh : 5/2 ≤ coord r a b v := B.finish.trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_sub_right hv0 _) P.hb.le)
        P.rank_pos.le)
    rw [heq]
    obtain ⟨hd,ht⟩ := Bool.and_eq_true_iff.mp tail
    have hden : 0 < W.tailDen.val := Span.positive_ok (a := Span.pt W.tailDen) hd
    apply (low_tail P e eh hden R hv' (B.last.trans hv0) hh hp hv.2.le).trans
    simpa only [Grid.table,Grid.cost,g.right,zero_mul,add_zero,vle,vdiv,vnat] using ht
  · intro t ht p hp hpc
    rcases lt_or_ge t (G.n-1) with h|h
    · exact B.late t h p hp hpc
    rw [P.late_right R (B.last.trans ((M.mono h).trans hpc.1.le)) (by decide : 1 ≤ 1)]
    simp only [Grid.table]; positivity
  · intro i hi hx hy
    have h0 : i ≠ 0 := by intro e; rw [e,M.zero] at hx; exact lt_irrefl _ hx
    have h1 : i+1 ≠ M.n := by intro e; rw [e,M.last] at hy; exact lt_irrefl _ hy
    exact B.mass i (by omega) (by omega)
  · intro j hj t ht s hs hz
    obtain ⟨h0,h1⟩ := g.inside ok (by omega : j < G.n) (by omega : t < G.n) hs hz
    exact ⟨P.ha.trans_le (hp0 _ h0),(M.mono h1).trans_lt B.end_lt⟩

end AllColours.Bounded.Data
