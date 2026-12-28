module

public import LowCertificate
public import LocalRows

@[expose] public section

open Set Finset TwoColours TwoColours.Reduced TwoColours.Reduced.Fr
namespace AllColours.Bounded
namespace LowRows

/-- Drop the survival factor. Consecutive terms after t then
have ratio at most (n-t) z / (t+1). -/
lemma geometric {n t : ℕ} {z : ℝ} (hz : 0 ≤ z)
    (ratio : (↑(n-t:ℕ):ℝ)*z ≤ (↑(t+1:ℕ):ℝ)/2) (j : ℕ) :
    (↑(n.choose (t+j)):ℝ)*z^(t+j) ≤ (↑(n.choose t):ℝ)*z^t*decay j := by
  induction j with
  | zero => simp [decay]
  | succ j ih =>
    let i := t+j
    have e := congrArg Nat.cast (Nat.choose_succ_right_eq n i) (β := ℝ)
    rw [Nat.cast_mul,Nat.cast_mul] at e
    have k : (↑(n-i:ℕ):ℝ)*z ≤ (↑(i+1:ℕ):ℝ)/2 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold i; omega)) hz).trans
        (ratio.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by unfold i; omega))
          (by norm_num)))
    have h : (↑(n.choose (i+1)):ℝ)*z ≤ (↑(n.choose i):ℝ)*(1/2) := by
      apply le_of_mul_le_mul_right _ (show 0 < (↑(i+1:ℕ):ℝ) by positivity)
      rw [mul_right_comm,e,mul_assoc]
      exact (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg _)).trans_eq (by ring)
    rw [← Nat.add_assoc,pow_succ,show decay (j+1) = decay j*(1/2) from pow_succ _ _,
      ← mul_assoc _ (z^(t+j)),← mul_assoc _ (decay j)]
    exact (show (↑(n.choose (i+1)):ℝ)*z^i*z ≤ (↑(n.choose i):ℝ)*z^i*(1/2) by
      rw [mul_right_comm,mul_right_comm _ (z^i)]
      exact mul_le_mul_of_nonneg_right h (pow_nonneg hz i)).trans
        (mul_le_mul_of_nonneg_right ih (show (0:ℝ) ≤ 1/2 by norm_num))

def mass (r t : ℕ) (c : Costs) := (chooseFr (r-1-1) t).mul (c.hi.pow t)

def check (r t k : ℕ) (c : Costs) (E L : Fr) :=
  let m := mass r t c
  ((nat r).mul c.hi).le (nat 5) &&
    ((nat (r-1-1-t)).mul c.hi).le ((nat (t+1)).div (nat 2)) &&
    ((c.B.mul (nat k)).mul m).le E && (c.late.mul m).le L

variable {r t k : ℕ} {a b d w v : ℝ} {P : Data r a b d w} {B : Bands}
    {R : ℝ → ℝ} {E L : Fr} {c : Costs}

lemma prob (e : c.Covers P R v) (ok : check r t k c E L) (j : ℕ) :
    (r:ℝ)*eta P.clock v ≤ 5 ∧
    (∀ x ∈ Icc 0 (eta P.clock v), Large.prob (r-1-1) (t+j) x ≤ (mass r t c).val*decay j) ∧
    c.B.val*k*(mass r t c).val ≤ E.val ∧ c.late.val*(mass r t c).val ≤ L.val := by
  simp only [check,Bool.and_eq_true,vle,vmul,vnat,vdiv,Nat.cast_ofNat] at ok
  refine ⟨(mul_le_mul_of_nonneg_left e.hi (Nat.cast_nonneg _)).trans ok.1.1.1,
    ?_,ok.1.2,ok.2⟩
  intro x hx
  have hm := pow_le_one₀ (sub_nonneg.mpr (hx.2.trans (e.hi.trans e.one))) (sub_le_self 1 hx.1)
    (n := r-1-1-(t+j))
  rw [Large.prob,mul_comm _ (↑((r-1-1).choose (t+j)):ℝ),mass,vmul,vpow,chooseFr_val]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (pow_nonneg hx.1 _) hm).trans
      (pow_le_pow_left₀ hx.1 (hx.2.trans e.hi) _)) (Nat.cast_nonneg _)).trans
    (geometric c.hi.nn ok.1.1.2 j)

def test (B : Bands) (r t : ℕ) (E L : Fr) :=
  B.left.all (fun c => check r t 6 c E L) &&
    B.right.all (fun z => check r t 6152 z.cost E L)

lemma pick (e : B.Covers P R) (ok : test B r t E L)
    (hv : v ∈ Ioo (0:ℝ) 1) (hz : P.z ≤ v) (hw : v < a+w) :
    ∃ c : Costs, c.Covers P R v ∧ check r t (if v ≤ a then 6 else 6152) c E L := by
  simp only [test,Bool.and_eq_true,List.all_eq_true] at ok
  split
  next h =>
    obtain ⟨c,hc,g⟩ := e.left v hv hz h
    exact ⟨c,g,ok.1 c hc⟩
  next h =>
    obtain ⟨xs,c,ys,eq,hc,_⟩ := e.right v (lt_of_not_ge h) v le_rfl hw
    exact ⟨_,hc.cost,ok.2 c (by rw [eq]; simp)⟩

lemma row (e : B.Covers P R) (ok : test B r t E L)
    (price : ∀ p ∈ Ioo (0:ℝ) 1, R p ∈ Icc (0:ℝ) 3072) (ht : 0 < t)
    (j : ℕ) (hi : t+j < r-1) :
    P.Row R 1 (t+j) ((E.val+L.val)*decay j) := by
  refine .direct (E.val*decay j) (L.val*decay j) (mul_nonneg E.nn (decay_nn _))
    (add_mul _ _ _).symm.le ?_ ?_
  · intro p hp v hv
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans hp.2⟩
    rcases lt_or_ge v P.z with g|g
    · rw [P.early_left R g]; exact mul_nonneg E.nn (decay_nn j)
    rcases le_or_gt (a+w) v with h|h
    · rw [P.early_right R h hv.2.le (by omega : 2 ≤ 1+(t+j))]
      exact mul_nonneg E.nn (decay_nn j)
    obtain ⟨c,hc,hk⟩ := pick e ok hv' g h
    obtain ⟨hx,hb,hk⟩ := prob hc hk j
    have he := hc.hi.trans hc.one
    let Y := (mass r t c).val * decay j
    have hy : 0 ≤ Y := mul_nonneg (Fr.nn _) (decay_nn j)
    have ho := P.ord_cap hy hv' hi he hx hb
    have ht : (↑((r-1-1).choose (t+j)):ℝ) * P.ord (t+j) v +
        (↑((r-1-1).choose (t+j)):ℝ) * P.extra R (t+j) p v ≤
        (↑(if v ≤ a then 6 else 6152 : ℕ):ℝ) * Y := by
      split
      next hl => simpa only [P.no_extra R hl,mul_zero,add_zero,Nat.cast_ofNat] using ho
      next =>
        have hd := P.extra_cap R hy hv' hp hv.2.le (price p hp) he
          (hb _ ⟨P.en hv',le_rfl⟩)
        push_cast
        linarith only [ho,hd]
    simp only [Data.early,mult,Nat.sub_self,pow_zero,div_one,Nat.cast_one,mul_one,
      show 1+(t+j)-1 = t+j by omega,mul_assoc,mul_add (↑((r-1-1).choose (t+j)):ℝ)]
    apply (mul_le_mul_of_nonneg_left ht (P.pn hv')).trans
    apply (mul_le_mul_of_nonneg_right hc.pref (mul_nonneg (Nat.cast_nonneg _) hy)).trans
    simpa only [mul_assoc,Y] using mul_le_mul_of_nonneg_right hk.1 (decay_nn j)
  · intro p hp
    rcases lt_or_ge p P.z with g|g
    · rw [P.late_left R g]; exact mul_nonneg L.nn (decay_nn j)
    rcases le_or_gt (a+w) p with h|h
    · rw [P.late_right R h (by decide : 1 ≤ 1)]; exact mul_nonneg L.nn (decay_nn j)
    obtain ⟨c,hc,hk⟩ := pick e ok hp g h
    obtain ⟨_,hb,hk⟩ := prob hc hk j
    have hm := hb _ ⟨P.en hp,le_rfl⟩
    rw [P.late_mass R hp (.inl (by omega)),pow_one]
    apply (mul_le_mul hc.late hm (Binomial.nn _ _ ⟨P.en hp,hc.hi.trans hc.one⟩) c.late.nn).trans
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hk.2 (decay_nn j)

end LowRows

namespace LowCertificate

/-- Rows 1 through t-1 use the individual bounds. Starting at t,
use one binomial estimate followed by a geometric series. -/
def short (C : LowCertificate) (t : ℕ) :=
  C.common && decide (0 < t ∧ t ≤ C.block.l-1) &&
    (List.range (t-1)).all (fun i => C.program.bands.test (i+1) (C.early i) (C.late i)) &&
    LowRows.test C.program.bands C.block.l t (C.early (t-1)) (C.late (t-1)) &&
    ((C.program.total (t-1)).add ((nat 2).mul ((C.early (t-1)).add (C.late (t-1))))).le (nat 1)

variable {C : LowCertificate} {r t : ℕ} {a b d w : ℝ}

lemma price_bound (P : Data r a b d w) (hr : 14 ≤ r) (hu : r ≤ 33) (hw : r*w ≤ 2*b)
    (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) : least P.clock p ∈ Icc (0:ℝ) 3072 := by
  have ht : a+w ≤ 3/4 := by
    have hr0 : (14:ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [P.sum,P.wp,P.toSplit.top]
  refine ⟨least_nn _ hp,(least_entropy P.clock (by omega) hp).trans ?_⟩
  rcases le_or_gt (a+w) p with h|h
  · simp [Large.price,show P.clock.h p = p from (P.right h).1]
  have h' : (r:ℝ) ≤ 33 := by exact_mod_cast hu
  exact (Large.price_le (C := P.clock) (by norm_num : (1:ℝ) ≤ 3) hp (by linarith)).trans (by linarith)

theorem short_sound (ok : C.short t) (hr : 14 ≤ r) (hu : r ≤ 33)
    (s : Large.Split a b) (lo : C.block.l = r) (hi : C.block.h = r)
    (odds : C.block.t.Has (a/b)) : UnequalScalar r a b := by
  simp only [short,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,lo] at ok
  obtain ⟨⟨⟨⟨base,⟨ht,ht'⟩⟩,rows⟩,tail⟩,sum⟩ := ok
  let cap (i : ℕ) := (C.early i).val+(C.late i).val
  let cost (i : ℕ) := if i < t-1 then cap i else cap (t-1)*decay (i-(t-1))
  apply of_rows base (by omega) s lo hi odds cost
  · intro d w P hw bnd i hi'
    unfold cost
    split
    next h =>
      exact Bands.row bnd (by omega : 0 < i+1) (by simp only [program,Block.low_bands]; omega)
        (rows i h)
    next h =>
      rw [show i+1 = t+(i-(t-1)) by omega]
      exact LowRows.row bnd tail (price_bound P hr hu hw) ht _ (by omega)
  · have head : ∑ i ∈ range (t-1), cost i = ∑ i ∈ range (t-1), cap i :=
      sum_congr rfl (fun i hi => ite_eq_left (mem_range.mp hi))
    have rest (n : ℕ) : ∑ i ∈ range n, cost (t-1+i) ≤ cap (t-1)*2 := by
      have h : ∑ i ∈ range n, cost (t-1+i) = cap (t-1) * ∑ i ∈ range n, decay i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        simp [cost]
      rw [h]
      exact mul_le_mul_of_nonneg_left (decay_sum _) (add_nonneg (Fr.nn _) (Fr.nn _))
    rw [show r-1-1 = (t-1)+(r-1-t) by omega,sum_range_add,head,← add_assoc]
    apply (add_le_add le_rfl (rest (r-1-t))).trans
    rw [mul_comm]
    simpa only [vle,Program.total_eq,vadd,vmul,vnat,Nat.cast_one,Nat.cast_ofNat,program,cap]
      using sum

end LowCertificate
end AllColours.Bounded
