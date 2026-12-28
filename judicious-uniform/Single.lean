module

public import Tests

@[expose] public section

noncomputable section
open Finset
namespace TwoColours.Binomial

def tail (n j : ℕ) (y : ℝ) := 1 - ∑ i ∈ range (j+1), prob n i y

lemma tail_eq {n j : ℕ} (hj : j < n) (y : ℝ) :
    tail n j y = n * ((n-1).choose j:ℝ) * primitive n j y := by
  have hn : n-1+1 = n := by omega
  have eq (k : ℕ) (hk : k < n) :
      (n:ℝ) * ((n-1).choose k:ℝ) = n.choose k * ((n:ℝ)-k) := by
    rw [mul_comm,← Nat.cast_sub hk.le]
    have h := Nat.choose_mul_succ_eq (n-1) k
    rw [hn] at h
    exact_mod_cast h
  induction j with
  | zero =>
    have he := late_identity (n := n) (j := 0) (by omega) y
    simp [tail,prob] at he ⊢
    linarith
  | succ j ih =>
    have h := Nat.add_one_mul_choose_eq (n-1) j
    rw [hn] at h
    have hc : (n:ℝ) * ((n-1).choose j:ℝ) = (n.choose (j+1):ℝ) * (↑(j+1:ℕ):ℝ) :=
      by exact_mod_cast h
    have ht : tail n (j+1) y = tail n j y - prob n (j+1) y := by
      rw [tail,tail,sum_range_succ,sub_add_eq_sub_sub]
    rw [ht,ih (by omega),hc,eq _ hj,prob,late_identity hj.le]
    simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    ring

lemma diag_eq {r j : ℕ} (hj : j < r-1) (y : ℝ) :
    ((r-1-1).choose j:ℝ)*diagonal r j y =
      (1-y)*prob (r-1-1) j y + (r:ℝ)/(↑(r-1:ℕ):ℝ)*tail (r-1) j y := by
  have hn : (0:ℝ) < (↑(r-1:ℕ):ℝ) := by exact_mod_cast (show 0 < r-1 by omega)
  rw [diagonal,prob,tail_eq hj,show (1-y)^(r-1-j) = (1-y)^(r-1-1-j)*(1-y) by
    rw [← pow_succ,show r-1-1-j+1 = r-1-j by omega]]
  field_simp

end TwoColours.Binomial

namespace TwoColours
noncomputable section
open Set
variable {r : ℕ} (C : Clock r)

def singleM (m : ℝ → ℝ) (j : ℕ) (v : ℝ) :=
  scaleB C m 1 v * ((1-eta C v)*Binomial.prob (r-1-1) j (eta C v) +
    (r:ℝ)/(↑(r-1:ℕ):ℝ)*Binomial.tail (r-1) j (eta C v))

def singleT (dh m : ℝ → ℝ) (j : ℕ) (v : ℝ) :=
  scaleB C m 1 v * dh v * ((r-1-1).choose j:ℝ) / (↑(r-1:ℕ):ℝ)^j *
    (1-eta C v)^(r-1-j-1) / (1-v)^(j+1)

def singleW (j : ℕ) (p : ℝ) := (1-p)^(j+1) * ((↑(r-1:ℕ):ℝ)*eta C p)^j

def singleD (dh m : ℝ → ℝ) (j : ℕ) (v : ℝ) :=
  singleM C m j v - singleW C j v * singleT C dh m j v

def singleLate (R : ℝ → ℝ) (z : Prices) (j : ℕ) (p : ℝ) :=
  ((r-1-1).choose j:ℝ)*ell C R z 1 (j+1) p

variable {C} {R : ℝ → ℝ} {z : Prices} {dh dy m : ℝ → ℝ}

lemma SmoothClock.single_eq (s : SmoothClock C dh dy m)
    {j : ℕ} (hj : j < r-1) {p v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    ((r-1-1).choose j:ℝ) * (scaleB C m 1 v * kernel C R z dh dy j p v) =
      singleD C dh m j v + (1 + if z j p^(r-1-j) < (1-C.h v)^(r-1-j) then R p else 0) *
        singleW C j p * singleT C dh m j v := by
  have hn : 0 < (↑(r-1:ℕ):ℝ) := by exact_mod_cast (show 0 < r-1 by omega)
  have hq := sub_pos.mpr hv.2
  have he : (1-eta C v)^(r-1-j) = (1-eta C v)^(r-1-j-1)*(1-eta C v) := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have hw (x : ℝ) : singleW C j x * singleT C dh m j v =
      ((r-1-1).choose j:ℝ) * (scaleB C m 1 v *
        (dh v * (1-eta C v)^(r-1-j-1) * ((1-x)/(1-v))^(j+1) * eta C x^j)) := by
    unfold singleW singleT
    rw [mul_pow,div_pow]
    field_simp
  rw [singleD,singleM,← Binomial.diag_eq hj,mul_assoc _ (singleW _ _ _) _,hw,hw,
    div_self hq.ne',one_pow,diagonal,he]
  unfold kernel
  dsimp only
  rw [s.identity hv]
  ring

lemma Shape.ordinary (h : Shape C R z) (s : SmoothClock C dh dy m)
    {j : ℕ} {p v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1)
    (hp : p ∈ Ioo (0:ℝ) 1) (hle : v ≤ p) :
    singleD C dh m j v + singleW C j p * singleT C dh m j v ≤ singleM C m j v := by
  have ht := s.scale_nn 1 hv
  have hd := s.dh_nn hv
  have hn := eta_nn C hv
  have hm := eta_nn C hp
  have hq := sub_pos.mpr hv.2
  have hr := sub_pos.mpr hp.2
  have hy : 0 ≤ 1-eta C v := by
    have := survival_nn C (Ioo_subset_Icc_self hv)
    exact sub_nonneg.mpr ((div_le_one hq).mpr (by linarith))
  have hw : singleW C j p ≤ singleW C j v := by
    unfold singleW
    gcongr
    exact h.anti (Ioo_subset_Ico_self hv) (Ioo_subset_Ico_self hp) hle
  have hs : 0 ≤ singleT C dh m j v := by unfold singleT; positivity
  unfold singleD
  linarith [mul_le_mul_of_nonneg_right hw hs]

end
end TwoColours
