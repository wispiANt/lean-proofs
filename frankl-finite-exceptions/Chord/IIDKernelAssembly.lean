module

public import Chord.FractionalEnvelope
public import Chord.ChordBenchmark
public import Chord.IIDIntegerQuota
public import Chord.IIDSmallQuotaChallenge
public import Chord.IIDSmallAssembly

@[expose] public section

/-! The finite challenge and its equality implication from (K*). -/

open MeasureTheory ProbabilityTheory Set

namespace Chord

theorem quotaChordLevel_le_benchmark {n k : ℕ} (hk : k < n) {b x c l f : ℝ}
    (hc : 1 ≤ c) (hl : 0 < l) (hb : b = x/c-l) (hbf : b = k+f)
    (hf : f ∈ Ico 0 1) (hx : x ∈ Ioo 0 ((n+1 : ℕ) : ℝ)) :
    quotaChordLevel hk hf x ≤ V (n+1) c l := by
  let d := n+1
  let p := quotaChordLevel hk hf x
  let u := binQuantile (show k < d by dsimp [d]; omega) p
  let v := binQuantile (show k+1 < d by dsimp [d]; omega) p
  obtain ⟨hp,hX⟩ := quotaChordLevel_spec hk hf hx
  rw [closedBinomialChord_eq hk f hp] at hX
  obtain ⟨hu,hpu⟩ := binQuantile_spec (show k < d by dsimp [d]; omega) hp
  obtain ⟨hv,hpv⟩ := binQuantile_spec (show k+1 < d by dsimp [d]; omega) hp
  exact chord_le_benchmark hc hl hb hbf hf.1 hf.2.le (show k+1 < d by dsimp [d]; omega)
    (u := u) (v := v) hX.symm hu.2.le hv.2.le hpu.symm hpv.symm

theorem quotaStar_le_benchmark {n k : ℕ} (hk : k ≤ n) {b x c l δ : ℝ}
    (hc : 1 ≤ c) (hl : 0 < l) (hb : b = x/c-l) (hkb : (k : ℝ) ≤ b)
    (hxd : x ≤ (n+1 : ℕ)) (hδ : δ = x-b) :
    quotaStar (n+1) k δ ≤ V (n+1) c l := by
  obtain ⟨j,hj,he⟩ := exists_quotaStar_rank (n+1) k δ
  rw [he,hδ]
  exact star_le_benchmark hc hl hb (show j < n+1 by omega) ((Nat.cast_le.mpr hj).trans hkb) hxd

theorem iid_fractional_lt_benchmark {n k : ℕ} (hK : ChordKernelCondition)
    (hd : 7 ≤ n+1) (hk₀ : 0 < k) (hk : k < n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    {m b f c l : ℝ} (hm : (∫ y, y ∂μ) = m) (hc : 1 ≤ c) (hl : 0 < l)
    (hb : b = (n+1 : ℕ)*m/c-l) (hbf : b = k+f) (hf : f ∈ Ioo 0 1)
    (hn : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ)) :
    iidLowerTail (n+1) μ b < V (n+1) c l := by
  let d := n+1
  let x := (d : ℝ)*m
  let δ := x-b
  have hd₀ : (0 : ℝ) < d := by dsimp [d]; positivity
  have hxm : x/(d : ℝ) = m := mul_div_cancel_left₀ _ hd₀.ne'
  have hb₀ : 0 < b := hbf ▸ add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hf.1
  have hcx : x = c*(b+l) := by
    have hc₀ := zero_lt_one.trans_le hc
    have hh := (div_eq_iff hc₀.ne').mp (show x/c = b+l by change b = x/c-l at hb; linarith only [hb])
    simpa only [mul_comm c] using hh
  have hδ₀ : 0 < δ := by
    have hh := mul_le_mul_of_nonneg_right hc hb₀.le
    have hL := mul_pos (zero_lt_one.trans_le hc) hl
    dsimp only [δ]
    rw [hcx,mul_add]
    rw [one_mul] at hh
    linarith only [hh,hL]
  have hm₀ : 0 < m :=
    pos_of_mul_pos_right (hb₀.trans (sub_pos.mp hδ₀)) hd₀.le
  have hm₁ : m < 1 := by
    have hU := (show UnitLaw m from ⟨μ,inferInstance,hμ,hm⟩).mean_mem
    exact hU.2.lt_of_ne (fun he => by
      have hv := variance_deficit μ id measurable_id hμ hm
      have h₀ : m*(1-m) = 0 := by rw [he,sub_self,mul_zero]
      have hV : 0 ≤ ∫ z, (id z-m)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
      exact hn (hv.2.mp (le_antisymm hv.1 (h₀ ▸ hV))))
  have hx : x ∈ Ioo 0 (d : ℝ) :=
    ⟨mul_pos hd₀ hm₀,by simpa [x] using mul_lt_mul_of_pos_left hm₁ hd₀⟩
  have hC := quotaChordLevel_le_benchmark hk hc hl hb hbf (Ioo_subset_Ico_self hf) hx
  have hkb : (k : ℝ) ≤ b := hbf ▸ le_add_of_nonneg_right hf.1.le
  by_cases hδ₁ : 1 ≤ δ
  · by_cases hflarge : 2*((b+1)/(d : ℝ)) < f*(1+1/(d : ℝ))
    · exact (iid_chord_large_deficit_of_kernel hK hd hk₀ hk μ hμ hm hm₀ hm₁ hbf hf hδ₁ hflarge).trans_le hC
    · have hfsmall : f*(1+1/(d : ℝ)) ≤ 2*(b+1)/(d : ℝ) := by
        rw [mul_div_assoc]
        exact le_of_not_gt hflarge
      have hp := iid_fractional_deficit_ge_one_strict hk.le μ hμ hm hm₀ hm₁ hbf
        (Ioo_subset_Ico_self hf) hδ₁ hfsmall hn
      have he : m-f/(d : ℝ) = ((k : ℝ)+(x-b))/(d : ℝ) := by
        rw [show (k : ℝ)+(x-b)=x-f by rw [hbf]; ring,sub_div,hxm]
      rw [he] at hp
      exact hp.trans_le (star_le_benchmark hc hl hb (show k < d by dsimp [d]; omega) hkb hx.2.le)
  · have hh := maximalQuotaTail_lt_fractional_envelope hK hd hk₀ hk hbf hf ⟨hδ₀,lt_of_not_ge hδ₁⟩
    have hproj : x/(d : ℝ) ∈ Icc (0 : ℝ) 1 := hxm.symm ▸ ⟨hm₀.le,hm₁.le⟩
    have hle : iidLowerTail d μ b ≤ maximalQuotaTail d b x := by
      unfold maximalQuotaTail
      rw [Set.projIcc_of_mem _ hproj]
      exact iidLowerTail_le_maximizingIIDValue μ hμ (hm.trans hxm.symm)
    exact (hle.trans_lt hh).trans_le (max_le hC (quotaStar_le_benchmark hk.le hc hl hb hkb hx.2.le rfl))

theorem iid_bound_of_chordKernelCondition (hK : ChordKernelCondition)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (hd : 1 ≤ d) {c l μ : ℝ} (hc : 1 ≤ c) (hl : 0 < l)
    (Y : Fin d → Ω → ℝ) (hmeas : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hlaw : ∀ i j, P.map (Y i) = P.map (Y j))
    (hrange : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Icc (0 : ℝ) 1)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = μ) :
    let b := (d : ℝ)*μ/c-l
    let p := P.real {ω | ∑ i, Y i ω ≤ b}
    p ≤ V d c l ∧ (0 < V d c l → p = V d c l →
      (∀ i, ∀ᵐ ω ∂P, Y i ω ∈ ({0,1} : Set ℝ)) ∧
      ∃ k : ℕ, b = k ∧ c*(k+l) ≤ d ∧ candidate d c l k = V d c l) := by
  by_cases hdim : d ≤ 6
  · exact iid_bound_through_six P hd hdim hc hl Y hmeas hind hlaw hrange hmean
  by_cases hsmall : (d : ℝ)*μ/c-l < 1
  · exact iid_bound_quota_lt_one P hd hc hl Y hmeas hind hlaw hrange hmean hsmall
  let k := ⌊(d : ℝ)*μ/c-l⌋₊
  by_cases hInt : (d : ℝ)*μ/c-l = k
  · exact iid_bound_integer_quota P hd hc hl Y hmeas hind hlaw hrange hmean hInt
  apply iid_bound_of_remaining_interior P hd hc hl Y hmeas hind hlaw hrange hmean
  intro b _ hb₀ hb₁ _ hn
  let j : Fin d := ⟨0,by omega⟩
  obtain ⟨hρp,hρ,hm,hP,hBern⟩ := iid_commonLaw P j Y hmeas hind (fun i => hlaw i j) (hrange j) (hmean j)
  let := hρp
  rw [hP]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hk₀ : 0 < k := by
    have hh : (1 : ℝ) ≤ b := le_of_not_gt hsmall
    exact Nat.succ_le_iff.mp ((Nat.le_floor_iff hb₀.le).mpr (by exact_mod_cast hh) : 1 ≤ k)
  have hkb : (k : ℝ) ≤ b := Nat.floor_le hb₀.le
  have hk : k < n := Nat.cast_lt.mp (hkb.trans_lt (by simpa only [Nat.cast_succ,add_sub_cancel_right] using hb₁))
  let f := b-k
  have hbf : b = (k : ℝ)+f := by dsimp [f]; ring
  have hf : f ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr (hkb.lt_of_ne (Ne.symm hInt)),by
    have hh : b < (k : ℝ)+1 := Nat.lt_floor_add_one b
    dsimp only [f]
    linarith only [hh]⟩
  exact iid_fractional_lt_benchmark hK (by omega) hk₀ hk (P.map (Y j)) hρ hm hc hl rfl hbf hf
    (fun h => hn (hBern.mp h))

end Chord
