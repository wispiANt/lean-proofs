module

public import SixLocal

@[expose] public section

noncomputable section
namespace TwoColours.Six

def probHi (n j : ℕ) (lo hi : ℝ) := hi^j * (1-lo)^(n-j) * (↑(Nat.choose n j):ℝ)

def chargeHi (j : ℕ) (b lo hi d q S : ℝ) :=
  b * ((1-lo)*probHi 4 j lo hi + 6/5*Binomial.tail 5 j hi +
    (if j=0 then 0 else d*(↑(Nat.choose 4 j):ℝ)*(1-lo)^(4-j)*S*hi^(j-1)/q^2))

lemma tail_mono {n j : ℕ} (hj : j < n) :
    MonotoneOn (Binomial.tail n j) (Set.Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  rw [Binomial.tail_eq hj, Binomial.tail_eq hj]
  exact mul_le_mul_of_nonneg_left (primitive_mono n j hx hy hxy) (by positivity)

lemma tail_nn {n j : ℕ} (hj : j < n) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ Binomial.tail n j x := by
  have h := tail_mono hj (by simp : (0:ℝ) ∈ Set.Icc 0 1) hx hx.1
  simpa [Binomial.tail_eq hj, primitive] using h

lemma prob_le (n j : ℕ) {lo y hi : ℝ} (hl : 0 ≤ lo) (hly : lo ≤ y)
    (hyh : y ≤ hi) (hu : hi ≤ 1) : Binomial.prob n j y ≤ probHi n j lo hi := by
  have := (hl.trans hly).trans hyh
  have := hl.trans hly
  have := sub_nonneg.mpr (hyh.trans hu)
  unfold Binomial.prob probHi
  gcongr

theorem charge_le {j : ℕ} (hj : j < 5) {b b' lo y hi d q q' S : ℝ}
    (hb : 0 ≤ b) (hbb : b ≤ b') (hl : 0 ≤ lo) (hly : lo ≤ y)
    (hyh : y ≤ hi) (hu : hi ≤ 1) (hd : 0 ≤ d) (hq : 0 < q') (hqq : q' ≤ q)
    (hs : 0 ≤ S) :
    charge j b y d q (if j=0 then 0 else S*(q*y)^(j-1)) ≤ chargeHi j b' lo hi d q' S := by
  have hy : y ∈ Set.Icc (0:ℝ) 1 := ⟨hl.trans hly,hyh.trans hu⟩
  have hy0 := hy.1
  have hy1 := sub_nonneg.mpr hy.2
  have hl1 := sub_nonneg.mpr (hly.trans hy.2)
  have h0 := hy0.trans hyh
  have hq0 := hq.trans_le hqq
  have hp := Binomial.nn 4 j hy
  have ht := tail_nn hj hy
  have he : 0 ≤ (if j=0 then 0 else S*(q*y)^(j-1)) := by split <;> positivity
  unfold charge chargeHi
  refine mul_le_mul hbb (add_le_add (add_le_add ?_ ?_) ?_) (by positivity) (hb.trans hbb)
  · exact mul_le_mul (sub_le_sub_left hly _) (prob_le 4 j hl hly hyh hu) hp hl1
  · exact mul_le_mul_of_nonneg_left (tail_mono hj hy ⟨h0,hu⟩ hyh) (by positivity)
  by_cases hz : j = 0
  · simp [hz]
  rw [ite_eq_right hz, ite_eq_right hz, show q^(j+1) = q^(j-1)*q^2 by
    rw [← pow_add,show j-1+2=j+1 by omega],mul_pow]
  rw [show d*(↑(Nat.choose 4 j):ℝ)*(1-y)^(4-j)*(S*(q^(j-1)*y^(j-1))) =
    q^(j-1)*(d*(↑(Nat.choose 4 j):ℝ)*(1-y)^(4-j)*S*y^(j-1)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ hq0.ne')]
  gcongr

theorem delay_le (j : ℕ) {a a' h h' R lo y hi : ℝ}
    (ha : 0 ≤ a) (haa : a ≤ a') (hh : 0 < h') (hhh : h' ≤ h) (hr : 0 ≤ R)
    (hl : 0 ≤ lo) (hly : lo ≤ y) (hyh : y ≤ hi) (hu : hi ≤ 1) :
    delay j a h R y ≤ a'/h'*(R*hi)*probHi 4 j lo hi := by
  have hy := hl.trans hly
  have := hy.trans hyh
  have := hh.trans_le hhh
  have := ha.trans haa
  refine mul_le_mul ?_ (prob_le 4 j hl hly hyh hu)
    (Binomial.nn 4 j ⟨hy,hyh.trans hu⟩) (by positivity)
  gcongr

end TwoColours.Six
