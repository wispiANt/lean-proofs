module

public import BoundedDone

@[expose] public section

open Set TwoColours
noncomputable section
namespace AllColours.Bounded.Data

variable {r : ℕ} {a b d w v p : ℝ} (P : Data r a b d w) (R : ℝ → ℝ)

def A (v : ℝ) := ratio P.clock (P.rates (fun _ => 0)) a b v
def signed (v : ℝ) := -(1-v)*P.dY v / y P.clock a v
def logSlope (v : ℝ) := growth r a b d w v + drag r a w v * weight r a b d v
def pref (v : ℝ) := 1 / (P.clock.h v * (1-v) * logSlope (r:=r) (a:=a) (b:=b) (d:=d) (w:=w) v)
def ord (j : ℕ) (v : ℝ) :=
  let z := eta P.clock v
  max 0 (P.A v * (1-z-slope a w v) * z^j*(1-z)^(r-1-j-1) +
    P.signed v * primitive (r-1) j z)
def fee (j : ℕ) (p v : ℝ) :=
  1 + if (P.rates R).z j p^(r-1-j) < (1-P.clock.h v)^(r-1-j) then R p else 0
def future (j : ℕ) (p v : ℝ) :=
  P.H p * ((1-v)/b)^r / y P.clock a v *
    ((1-p)/(1-v))^(j+1) * eta P.clock p^j
def extra (j : ℕ) (p v : ℝ) :=
  slope a w v * (1-eta P.clock v)^(r-1-j-1) * P.future j p v * P.fee R j p v

def early (k i : ℕ) (p v : ℝ) :=
  P.pref v / P.clock.h v^(k-1) * mult r k i *
    (P.ord (k+i-1) v + P.extra R (k+i-1) p v)
def late (k i : ℕ) (p : ℝ) :=
  ((r-1-k).choose i : ℝ) * ell P.clock (P.rates R) a b k (k+i) p

lemma yp (hv : v ∈ Ioo (0:ℝ) 1) : 0 < y P.clock a v := by
  rw [P.y_eq hv]
  exact div_pos (pow_pos P.ha _) (P.wpos hv)

lemma eta_slope (hv : v ∈ Ioo (0:ℝ) 1) :
    -(1-v)*(P.rates R).dη v = 1-eta P.clock v-slope a w v := by
  have := sub_pos.mpr hv.2
  simp only [rates,de,eta,clock]
  field_simp
  ring

lemma ord_eq (hv : v ∈ Ioo (0:ℝ) 1) (j : ℕ) :
    (P.rates R).density P.clock b j v = y P.clock a v / (1-v) * P.ord j v :=
  ordinary_eq _ _ _ _ _ _ _ (P.yp hv) (sub_pos.mpr hv.2)
    (div_mul_cancel₀ _ (P.yp hv).ne').symm (div_mul_cancel₀ _ (P.yp hv).ne').symm (P.eta_slope R hv)

lemma extra_eq (hp : p ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) {j : ℕ} (hj : j < r-1) :
    (P.rates R).extra P.clock b j p v = y P.clock a v / (1-v) * P.extra R j p v := by
  have he : (1-P.clock.h v) = (1-v)*(1-eta P.clock v) := by
    have := sub_pos.mpr hv.2
    rw [eta]; field_simp; ring
  have hq := sub_pos.mpr hv.2
  have hy := P.yp hv
  have hb := P.hb
  have hx : (1-v)^r = (1-v)*(1-v)^(j+1)*(1-v)^(r-1-j-1) := by
    rw [← pow_succ',← pow_add,show j+1+1+(r-1-j-1) = r by omega]
  rw [Rates.extra,refusal,weight_eq _ _ _ (by omega) _ hp]
  change multiplier r b P.H p * 2^r * (1-p)^(j+1) * eta P.clock p^j *
    ((1-P.clock.h v)^(r-1-j-1)*slope a w v) * P.fee R j p v = _
  rw [he,mul_pow,extra,future,div_pow,div_pow,hx,multiplier]
  field_simp

lemma mass_eq (hv : v ∈ Ioo (0:ℝ) 1) :
    P.density v = P.clock.β v * logSlope (r:=r) (a:=a) (b:=b) (d:=d) (w:=w) v := by
  have := P.wpos hv
  have := P.rp v
  simp only [density,logSlope,Clock.β,clock,B]
  field_simp

include P in
lemma log_pos (hv : v ∈ Ioo (0:ℝ) 1) :
    0 < logSlope (r:=r) (a:=a) (b:=b) (d:=d) (w:=w) v := by
  have := P.gp hv
  have := P.wpos hv
  have := P.rp v
  have := (P.sn v).1
  unfold logSlope drag
  positivity

theorem early_eq {k i : ℕ} (hk : 1 ≤ k) (hi : k+i ≤ r-1)
    (hp : p ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    mult r k i * charge P.clock k (Large.rate P.clock (P.rates R) b (k+i-1)) p v =
    2^r*a^r * P.early R k i p v * P.density v := by
  have hv0 := hv.1
  have hq := sub_pos.mpr hv.2
  have hh := P.clock.hpos (Ioo_subset_Icc_self hv)
  have hlog := P.log_pos hv
  have hm := mul_pos hv0 hlog
  rw [charge,Large.rate,P.ord_eq R hv,P.extra_eq R hp hv (by omega),← mul_add,
    Large.scale_flat (by omega) P.ha hv hm,early,pref,P.mass_eq hv]
  have he : P.clock.h v^k = P.clock.h v * P.clock.h v^(k-1) := by
    rw [← pow_succ',Nat.sub_add_cancel hk]
  rw [he]
  field_simp

theorem late_eq {k i : ℕ} (hk : 1 ≤ k) (hi : k+i ≤ r-1)
    (hp : p ∈ Ioo (0:ℝ) 1) :
    mult r k i * P.clock.lateRate (division ((P.rates R).late P.clock b) k (k+i)) k p =
    2^r*a^r * P.late R k i p := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [AllColours.late_eq _ _ _ _ P.ha _ _ hi (by omega) hp,mult,late]
  field_simp

end AllColours.Bounded.Data
