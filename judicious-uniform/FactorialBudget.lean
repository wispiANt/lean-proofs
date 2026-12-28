module

public import FactorialRows
public import JoinRow

@[expose] public section

open Set TwoColours Finset
noncomputable section
namespace AllColours.Bounded.Data
variable {r i : ℕ} {a b d w v p : ℝ} (P : Data r a b d w) (R : ℝ → ℝ)

structure SmallTail : Prop where
  price : ∀ p ∈ Ioo (0:ℝ) 1, R p ∈ Icc (0:ℝ) 3072
  active : ∀ v ∈ Ioo (0:ℝ) 1, P.z ≤ v → v < a+w →
    P.pref v ≤ 4 ∧ (r:ℝ)*eta P.clock v ≤ 5

lemma fac_row (S : P.SmallTail R) (hi : i < r-1) (hi' : 28 ≤ i) :
    P.Row R 1 i (30000*fac i) := by
  have hf := fac_pos i
  have hr : (6:ℝ) ≤ r := by exact_mod_cast (show 6 ≤ r by omega)
  refine .direct (24608*fac i) (3072*fac i) (by positivity) (by linarith) ?_ ?_
  · intro p hp v hv
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans hp.2⟩
    rcases lt_or_ge v P.z with g|g
    · rw [P.early_left R g]; positivity
    rcases le_or_gt (a+w) v with h|h
    · rw [P.early_right R h hv.2.le (by omega : 2 ≤ 1+i)]; positivity
    have ⟨hb,hx⟩ := S.active v hv' g h
    have he : eta P.clock v ≤ 1 := by nlinarith [P.en hv']
    have ho := P.fac_ord hv' hi he hx
    have hd := P.fac_extra R hv' hp hv.2.le (S.price p hp) he hx i
    simp only [early,mult,Nat.sub_self,pow_zero,div_one,Nat.cast_one,mul_one,
      show 1+i-1 = i by omega,mul_assoc,mul_add (↑((r-1-1).choose i):ℝ)]
    apply (mul_le_mul_of_nonneg_left (add_le_add ho hd) (P.pn hv')).trans
    nlinarith
  · intro p hp
    rcases lt_or_ge p P.z with g|g
    · rw [P.late_left R g]; positivity
    rcases le_or_gt (a+w) p with h|h
    · rw [P.late_right R h (by omega : 1 ≤ 1)]; positivity
    obtain ⟨_,hx⟩ := S.active p hp g h
    have he : eta P.clock p < 1 := by nlinarith [P.en hp]
    have hm : Binomial.prob (r-1-1) i (eta P.clock p) ≤ fac i :=
      fac_prob ⟨P.en hp,he.le⟩ ((mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (show r-1-1 ≤ r by omega)) (P.en hp)).trans hx)
    have ht := P.theta_range hp he
    rw [P.late_mass R hp (.inl (by omega)),pow_one]
    exact mul_le_mul ((mul_le_of_le_one_right (mul_nonneg (P.an hp) (S.price p hp).1)
      ht.2.le).trans ((mul_le_of_le_one_left (S.price p hp).1 (P.a_le hp)).trans
      (S.price p hp).2)) hm (Binomial.nn _ _ ⟨P.en hp,he.le⟩) (by norm_num)

lemma small_entropy (hr : r ≤ 1023) (hw : a+w ≤ 3/4)
    (active : ∀ v ∈ Ioo (0:ℝ) 1, P.z ≤ v → v < a+w →
      P.pref v ≤ 4 ∧ (r:ℝ)*eta P.clock v ≤ 5) : P.SmallTail (Large.price P.clock) := by
  refine ⟨?_,active⟩
  intro p hp
  refine ⟨Large.price_nn _ hp,?_⟩
  rw [Large.price]
  split
  next h =>
    have hl : p < a+w := lt_of_not_ge (fun g => h.ne (P.right g).1.symm)
    have hb : p/(1-p) ≤ 3 := (div_le_iff₀ (sub_pos.mpr hp.2)).mpr (by linarith)
    apply (Large.entropy_bounds _ _ (P.clock.budget p hp)).2.1.trans
    exact (mul_le_mul (by exact_mod_cast (show r-1 ≤ 1024 by omega) : (↑(r-1:ℕ):ℝ) ≤ 1024)
      (max_le (by norm_num : (1:ℝ) ≤ 3) hb) (zero_le_one.trans (le_max_left _ _))
      (by norm_num)).trans (by norm_num)
  norm_num

theorem entropy28 {δ E L : ℝ} {G : Grid} {M : Mesh} (hr : 30 ≤ r)
    (ok : G.check) (loc : P.Local (Large.price P.clock) G M)
    (many : P.Many (Large.price P.clock) δ E L) (tail : P.SmallTail (Large.price P.clock))
    (cap : ℕ → ℝ) (rest : ∀ i < 27, P.Row (Large.price P.clock) 1 (i+1) (cap i))
    (total : G.limit + ∑ i ∈ range 27, cap i ≤ 99997/100000) : UnequalScalar r a b := by
  let f (i : ℕ) := if i < 27 then cap i else 30000*fac (i+1)
  apply P.entropy_join G M ok loc many f
  · intro i hi
    unfold f
    split
    · exact rest _ (by omega)
    · exact P.fac_row _ tail (by omega) (by omega)
  · have head : ∑ i ∈ range 27, f i = ∑ i ∈ range 27, cap i :=
      sum_congr rfl (fun i hi => ite_eq_left (mem_range.mp hi))
    have tail' (n : ℕ) : ∑ i ∈ range n, f (27+i) ≤ 3/100000 := by
      have h : ∑ i ∈ range n, f (27+i) = 30000 * ∑ i ∈ range n, fac (28+i) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        unfold f
        rw [ite_eq_right (by omega : ¬27+i < 27),show 27+i+1 = 28+i by omega]
      rw [h]
      linarith [fac_sum n]
    rw [show r-1-1 = 27+(r-29) by omega,sum_range_add,head]
    linarith [tail' (r-29)]

end AllColours.Bounded.Data
