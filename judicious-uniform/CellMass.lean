module

public import BoundedReduction

@[expose] public section

open Set TwoColours MeasureTheory
noncomputable section
namespace AllColours.Bounded

def Table.reweight (T : Table) (c : ℝ) : Table where
  early := T.early
  late := T.late
  lo i := c*T.lo i
  hi i := c*T.hi i

lemma Table.weight_ok {T : Table} {M : Mesh} {K c : ℝ} (ok : T.Accept M K)
    (hc : 0 ≤ c) : (T.reweight c).Accept M K := by
  intro i hi j hj ij t ht it
  obtain ⟨hl,h⟩ := ok i hi j hj ij t ht it
  refine ⟨hl,?_⟩
  apply le_trans _ (mul_nonpos_of_nonneg_of_nonpos hc h)
  rw [Finset.mul_sum]
  apply le_of_eq
  refine Finset.sum_congr rfl ?_
  intro k _
  simp only [reweight,residual,excess]
  by_cases h1 : 0 < T.early k j - (K - T.late t) <;> by_cases h2 : i < k ∧ k < j <;> simp [h1,h2,mul_left_comm]

namespace Data
variable {r : ℕ} {a b d w v x y l u : ℝ} (P : Data r a b d w)

def mstar (_P : Data r a b d w) (v : ℝ) := v * logSlope (r:=r) (a:=a) (b:=b) (d:=d) (w:=w) v
def rho (v : ℝ) := a/v * P.clock.τ v * (P.clock.h v/v)^(r-1) * P.mstar v / (r*(v/b))

lemma beta_eq (hv : v ∈ Ioo (0:ℝ) 1) :
    P.clock.β v = P.clock.τ v / v * (P.clock.h v / v)^(r-1) := by
  have h := P.clock.scale v hv
  have hv0 := hv.1
  have hh := P.clock.hpos (Ioo_subset_Icc_self hv)
  have ht := (P.clock.budget v hv).1
  have he : v^r = v^(r-1)*v := by rw [← pow_succ,Nat.sub_add_cancel (by have := P.rank; omega)]
  rw [Clock.β,h,he,div_pow]
  field_simp

lemma rho_eq (hv : v ∈ Ioo (0:ℝ) 1) :
    P.density v = (r:ℝ)/(a*b) * P.rho v := by
  have ha := P.ha
  have hb := P.hb
  have hr := P.rank_pos
  have hv0 := hv.1
  rw [P.mass_eq hv,P.beta_eq hv,rho,mstar]
  field_simp

theorem mass_strip (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1)
    (box : ∀ v ∈ Icc x y, P.rho v ∈ Icc l u) :
    P.clock.corrected x - P.clock.corrected y ∈
      Icc ((1/a)*((coord r a b y - coord r a b x)*l))
        ((1/a)*((coord r a b y - coord r a b x)*u)) := by
  obtain ⟨hi,he⟩ := P.mass.interval hx hxy hy
  have ha := P.ha
  have hb := P.hb
  have hn := div_nonneg (Nat.cast_nonneg (α := ℝ) r) (mul_pos ha hb).le
  have hc (z : ℝ) : IntegrableOn (fun _ => r/(a*b)*z) (Icc x y) volume :=
    integrableOn_const measure_Icc_lt_top.ne
  have eq (z : ℝ) : (∫ _ in Icc x y, r/(a*b)*z) =
      (1/a)*((coord r a b y - coord r a b x)*z) := by
    rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hxy),smul_eq_mul]
    unfold coord
    ring
  have sub := Icc_subset_Ioo hx hy
  rw [← he,← eq,← eq]
  constructor
  · apply setIntegral_mono_on (hc l) hi measurableSet_Icc
    intro v hv
    rw [P.rho_eq (sub hv)]
    exact mul_le_mul_of_nonneg_left (box v hv).1 hn
  · apply setIntegral_mono_on hi (hc u) measurableSet_Icc
    intro v hv
    rw [P.rho_eq (sub hv)]
    exact mul_le_mul_of_nonneg_left (box v hv).2 hn

end Data
end AllColours.Bounded
