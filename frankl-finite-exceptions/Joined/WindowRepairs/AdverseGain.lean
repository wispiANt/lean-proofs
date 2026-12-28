module

public import Joined.WindowHomogeneous.Inputs
public import Joined.WindowRepairs.AdverseCount
public import Joined.WindowRepairs.FirstLoss
public import Joined.WindowRepairs.PointLoss

@[expose] public section

/-! Lemma 18.6. -/

namespace WindowRepairs

universe u₁ u₂

open Finset Filter Window WindowHomogeneous WindowMerge Window.Location MeasureTheory
open scoped BigOperators Topology

/-- The adverse acceptance at a first group: the group test passes, and the pool has no
partition into rows of `supp f₀`. -/
def Adverse (s : HomogeneousSequence) (i : ℕ) (C₀ ε δ : ℝ) (q m : ℕ) (U : Row (s.N i)) : Prop :=
  GroupPass (support s i) (s.coeff i) C₀ (s.d i) m (allowed ε q m) U ∧
    ¬∃ R : Fin m → Row (s.N i), RowPartition (s.d i) m U R ∧
      ∀ a, 0 < leaf s (cut δ q) δ i (R a)

/-- Step 5: good pools are adverse. -/
theorem good_adverse {s : HomogeneousSequence} {i j k q : ℕ} {F : Family (s.N i)}
    {b C C₀ ε δ β w : ℝ} {U : Row (s.N i)} (hF : AdverseRows s i j b C F) (hw : 0 ≤ w)
    (hwb : 8*w*(k+2:ℕ) = b) (hj : j ≤ allowed ε q (k+2)) (hC : C ≤ (k+2:ℕ))
    (hτ : 2*j*s.tau i ≤ b/4) (hδ : 0 < δ) (hδb : δ < b/4) (hq : 0 < q) (hq₁ : k+2 ≤ 2*q)
    (hU : U.card = (k+2)*s.d i)
    (h : GoodPool (support s i) F (s.coeff i) β w w (s.d i) (k+2) U) :
    Adverse s i C₀ ε δ q (k+2) U := by
  obtain ⟨t,ht,hf⟩ := h
  have hb : 0 < b := by linarith
  obtain ⟨X,hXF,h₁,h₂⟩ := good_score (e := 2*w) hw (by linarith) hU ht hf
  have h₃ := hF.lower X hXF
  have h₄ := hF.upper X hXF
  refine ⟨⟨by linarith,Or.inr ?_⟩,?_⟩
  · cases t with
    | nil => exact hf.elim
    | cons X₀ t =>
      obtain ⟨Y,hY,hYc,hXY⟩ := hF.target X₀ hf.1.1
      let R : Fin (k+2) → Row (s.N i) := fun a => (X₀ :: t).get (a.cast ht.length.symm)
      have hR : RowPartition (s.d i) (k+2) U R := ht.partition hU
      have h0 : R 0 = X₀ := rfl
      have hR₁ (a : Fin (k+2)) (ha : a ≠ 0) : R a ∈ support s i := by
        obtain ⟨a',rfl⟩ := Fin.exists_succ_eq.mpr ha
        have : R a'.succ ∈ t := by
          change (X₀ :: t).get _ ∈ t
          exact List.getElem_mem (l := t) _
        exact (hf.2 _ this).2
      refine ⟨R,Function.update R 0 Y,hR,fun a => ?_,?_⟩
      · by_cases ha : a = 0
        · subst ha; rw [Function.update_self]; exact ⟨hY,hYc⟩
        · rw [Function.update_of_ne ha]; exact ⟨hR₁ a ha,hR.card a⟩
      · rw [← add_sum_erase _ _ (mem_univ (0:Fin (k+2))),Function.update_self,sum_eq_zero]
        · rw [h0]; omega
        · intro a ha
          rw [Function.update_of_ne (mem_erase.mp ha).1]; simp
  · rintro ⟨R,hR,hleaf⟩
    have h₅ : ∀ a, -(cut δ q) ≤ score (s.coeff i) (R a) := fun a => by
      by_contra hh
      have := hleaf a
      unfold leaf at this
      rw [ite_eq_left (show s.V i (R a) < -(cut δ q) from not_le.mp hh)] at this
      exact lt_irrefl _ this
    have h₆ : ((k+2:ℕ):ℝ)*(-(cut δ q)) ≤ score (s.coeff i) U := by
      rw [hR.score_eq (s.coeff i)]
      calc
        _ = ∑ _a : Fin (k+2), -(cut δ q) := by simp
        _ ≤ _ := sum_le_sum fun a _ => h₅ a
    have hq₂ : (0:ℝ) < q := by exact_mod_cast hq
    have h₇ : ((k+2:ℕ):ℝ)*cut δ q ≤ δ/5 := by
      have : ((k+2:ℕ):ℝ) ≤ 2*q := by exact_mod_cast hq₁
      calc
        _ ≤ 2*q*cut δ q := mul_le_mul_of_nonneg_right this (cut_pos hδ hq).le
        _ = _ := by unfold cut; field_simp; norm_num
    push_cast at h₂ hwb h₆ h₇
    nlinarith

/-- The pool law for `|z| ≤ 1` against the uniform law, from below, on pools with scores in
`[-a,0]`. -/
theorem tilt_event_lower {N k : ℕ} {v : Fin N → ℝ} {G : Row N → ℝ} {err σ a z : ℝ} (ha : 1 ≤ a)
    (hσ : 2*a/5 ≤ σ) (hz : |z| ≤ 1) (hG : rowAvg k univ (fun U => |G U-1|^2) ≤ err)
    {E : Row N → Prop} (hE : ∀ U, U.card = k → E U → -a ≤ score v U ∧ score v U ≤ 0) :
    Real.exp (-4)/2*rowAvg k univ (fun U => ind (E U))-2*Real.exp 4*err ≤
      rowAvg k univ (fun U => ind (E U)*(G U*proxy v σ z U)) := by
  have hσ₀ : 0 < σ := by linarith
  have h₁ : rowAvg k univ (fun U => Real.exp (-4)/2*ind (E U)-2*Real.exp 4*|G U-1|^2) ≤
      rowAvg k univ (fun U => ind (E U)*(G U*proxy v σ z U)) := by
    refine rowAvg_mono fun U _ hU => ?_
    by_cases hEU : E U
    swap
    · rw [ind_false hEU]
      have : 0 ≤ 2*Real.exp 4*|G U-1|^2 := by positivity
      linarith
    rw [ind_true hEU,one_mul,mul_one]
    obtain ⟨hW,hW₁⟩ := hE U hU hEU
    set W := score v U
    have hz₁ := abs_le.mp hz
    have hzz : z^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hz
    have h₂ : |z*W| ≤ a := by
      rw [abs_mul]
      have : |W| ≤ a := abs_le.mpr ⟨hW,by linarith⟩
      exact (mul_le_mul hz this (abs_nonneg _) zero_le_one).trans_eq (one_mul a)
    have h₃ := abs_le.mp h₂
    have hup : -(z*W+z^2/2)/σ ≤ 4 := by rw [div_le_iff₀ hσ₀]; nlinarith
    have hlo : -4 ≤ -(z*W+z^2/2)/σ := by rw [le_div_iff₀ hσ₀]; nlinarith
    have hp : proxy v σ z U ≤ Real.exp 4 := Real.exp_le_exp.mpr hup
    have hp₁ : Real.exp (-4) ≤ proxy v σ z U := Real.exp_le_exp.mpr hlo
    have hp₀ : 0 < proxy v σ z U := Real.exp_pos _
    have hGU : 1/2-2*|G U-1|^2 ≤ G U := by
      rw [sq_abs]; nlinarith [sq_nonneg (4*(G U-1)+1)]
    have h₄ := mul_le_mul_of_nonneg_right hGU hp₀.le
    have h₅ := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*|G U-1|^2 by positivity)
    linarith
  rw [rowAvg_sub,rowAvg_mul,rowAvg_mul] at h₁
  have := mul_le_mul_of_nonneg_left hG (show 0 ≤ 2*Real.exp 4 by positivity)
  linarith

/-- The constant of Lemma 18.6. -/
noncomputable def adverseConst (b c₁ : ℝ) : ℝ := Real.exp (-4)*b^2/(4718592*(1+3/c₁))

theorem adverse_const_le {b c₁ : ℝ} (hc₁ : 0 < c₁) {q m j : ℕ} (hq : 0 < q)
    (hqm : q ≤ m) (hm : m ≤ 2*q) : adverseConst b c₁*((q:ℝ)^j/q^3) ≤
      Real.exp (-4)/4*((b/(8*m)/24)^2/(4*(1+3/c₁)*m)*(m:ℝ)^j) := by
  have hq₀ : (0:ℝ) < q := by exact_mod_cast hq
  have hqm' : (q:ℝ) ≤ m := by exact_mod_cast hqm
  have hm' : (m:ℝ) ≤ 2*q := by exact_mod_cast hm
  have hm₀ : (0:ℝ) < m := by linarith
  calc
    _ ≤ adverseConst b c₁*((m:ℝ)^j/(m/2)^3) := by
      have : 0 ≤ adverseConst b c₁ := by unfold adverseConst; positivity
      gcongr; linarith
    _ = _ := by unfold adverseConst; field_simp; ring

/-- **Lemma 18.6**, at every displacement `|z| ≤ 1`: the probability of an adverse acceptance is
at least `c₂ q^{j-3}ξ`, `j = ⌊εq/4⌋`, with `c₂` depending on `b`, `c₁` only. -/
theorem adverse_point {b c₁ : ℝ} (hb : 0 < b) (hb₁ : b < 1) (hc₁ : 0 < c₁) {ε δ C₀ γ : ℝ}
    (hδ : 0 < δ) (hδb : δ < b/4) (hγ : 0 < γ) (hγ₁ : γ ≤ 1/5) {q m : ℕ} (hq : 2 ≤ q)
    (hqC : 60/c₁+3 ≤ q) (hq₁ : 4 ≤ ε*q) (hm : m = q ∨ m = q+1) {s : HomogeneousSequence}
    (hs : s.Valid ε) : ∀ᶠ i in atTop, c₁*s.xi i ≤ s.tail b i →
      ∀ {K : ℕ} {I : Type u₁} {O : Type u₂} [Fintype I] [Fintype O] [DecidableEq I]
        [DecidableEq O], Node (s.N i) (s.d i) m K I O γ → ∀ z : ℝ, |z| ≤ 1 →
        adverseConst b c₁*((q:ℝ)^⌊ε*q/4⌋₊/q^3)*s.xi i ≤
          tiltedPoolExpect (K := K) (I := I) (O := O) (s.coeff i) (γ*m*s.d i) (-z*s.d i)
            fun U => ind (Adverse s i C₀ ε δ q m U) := by
  have hqm : q ≤ m := by omega
  have hq₀ : 0 < q := by omega
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hmr : (q:ℝ) ≤ m := by exact_mod_cast hqm
  have hm₁ : (1:ℝ) ≤ m := hqr.trans hmr
  have hm₀ : (0:ℝ) < m := by linarith
  set j := ⌊ε*q/4⌋₊ with hj
  have hj₀ : 0 < j := Nat.floor_pos.mpr (by linarith)
  have hjJ : j ≤ allowed ε q m := by
    unfold allowed; rw [Nat.le_div_iff_mul_le hq₀]; exact Nat.mul_le_mul_left _ hqm
  obtain ⟨β,hcount⟩ := adverse_count hb hb₁ hc₁ (by omega : 2 ≤ m) hj₀ hs
  obtain ⟨B,hB,hform⟩ := tilt_form.{u₁,u₂} m 1 γ hm₁ hγ hγ₁
  let c := (b/(8*m)/24)^2/(4*(1+3/c₁)*m)*(m:ℝ)^j
  have hc : 0 < c := by positivity
  have hτs := hs.2.2.2.1
  have ht : Tendsto s.tau atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hτs,by
      filter_upwards [eventually_good hs] with i hi using (scores_of_good hi).tau_pos⟩
  filter_upwards [eventually_good hs,hcount,ht.eventually hform,hs.1.eventually_ge_atTop (2*m),
    hτs.eventually_le_const (show 0 < Real.exp (-1) from Real.exp_pos _),
    hτs.eventually_le_const (show 0 < b/4/(2*(j:ℝ)+1) by positivity),
    hτs.eventually_le_const (show 0 < γ/2 by positivity),
    hτs.eventually_le_const (show 0 < Real.exp (-4)/4*c/(2*Real.exp 4*(B*(2^14)^2)) by positivity)]
    with i hi h₁ h₂ hr hτ₁ hτ₂ hτ₄ hτ₃
  intro htail K I O _ _ _ _ hn z hz
  have hSc := scores_of_good hi
  have hτ := hSc.tau_pos
  have hξ : 0 < s.xi i := xi_pos hi
  have hτξ := tau_le_xi (s := s) (i := i)
  have hP := node_data hi (by omega) hn
  obtain ⟨F,hF,hmass⟩ := h₁ htail
  have hlog : 1 ≤ √(Real.log (1/s.tau i)) := by
    rw [Real.one_le_sqrt,one_div,Real.log_inv]
    have := Real.log_le_log hτ hτ₁
    rw [Real.log_exp] at this; linarith
  have hd := hP.d_pos
  have hj₁ : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hjτ : 2*j*s.tau i ≤ b/4 := by
    rw [le_div_iff₀ (by positivity)] at hτ₂; nlinarith
  let E : Row (s.N i) → Prop := fun U => U.card = m*s.d i ∧
    GoodPool (support s i) F (s.coeff i) β (b/(8*m)) (b/(8*m)) (s.d i) m U
  have hw : 0 ≤ b/(8*(m:ℝ)) := by positivity
  have hwb : 8*(b/(8*(m:ℝ)))*m = b := by field_simp
  have hE (U : Row (s.N i)) (hU : E U) : Adverse s i C₀ ε δ q m U ∧
      score (s.coeff i) U ≤ 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ m)
    refine ⟨good_adverse hF hw hwb hjJ (hqC.trans hmr) hjτ hδ hδb hq₀ (by omega) hU.1 hU.2,?_⟩
    obtain ⟨t,ht,hf⟩ := hU.2
    obtain ⟨X,hXF,_,h₄⟩ := good_score (e := 2*(b/(8*((k+2:ℕ):ℝ)))) hw (by linarith) hU.1 ht hf
    have h₅ := hF.upper X hXF
    push_cast at h₄ hwb hw
    nlinarith
  have hmono : tiltedPoolExpect (K := K) (I := I) (O := O) (s.coeff i) (γ*m*s.d i) (-z*s.d i)
      (fun U => ind (E U)) ≤ tiltedPoolExpect (K := K) (I := I) (O := O) (s.coeff i)
        (γ*m*s.d i) (-z*s.d i) (fun U => ind (Adverse s i C₀ ε δ q m U)) := by
    refine tilt_mono (by positivity) (fun x y => ?_) fun U => ind_mono fun hU => (hE U hU).1
    have h₃ : |s.coeff i x-s.coeff i y| ≤ 2*s.tau i := by
      linarith [abs_sub (s.coeff i x) (s.coeff i y),hP.bound x,hP.bound y]
    have h₄ : |-z*s.d i/(γ*m*s.d i)| = |z|/(γ*m) := by
      rw [abs_div,abs_mul,abs_neg,abs_of_pos hd,abs_of_pos (by positivity : 0 < γ*m*s.d i)]
      field_simp
    rw [abs_mul,h₄,div_mul_eq_mul_div,div_le_one (by positivity)]
    calc
      _ ≤ 1*(2*s.tau i) := mul_le_mul hz h₃ (abs_nonneg _) zero_le_one
      _ ≤ γ := by linarith
      _ ≤ γ*m := le_mul_of_one_le_right hγ.le hm₁
  refine le_trans ?_ hmono
  obtain ⟨G,hG₁,hG₂⟩ := h₂ (O := O) (s.coeff i) _ z _ hP rfl (by linarith)
  rw [hG₁]
  have hN₀ : (0:ℝ) < s.N i := by have := N_two_le hi; exact_mod_cast (by omega : 0 < s.N i)
  have hσ : 2*(m:ℝ)/5 ≤ ((K+Fintype.card I:ℕ):ℝ)*(s.N i-(K+Fintype.card I:ℕ))/(s.N i*s.d i) := by
    have hpart := hP.part
    have hsize := hP.size
    rw [le_div_iff₀ (by positivity)]
    rw [hsize] at hpart ⊢
    have h₃ : 2/5*(s.N i:ℝ) ≤ s.N i-m*s.d i := by linarith
    have := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (m:ℝ)*s.d i by positivity)
    linarith
  rw [hn.size] at hσ hG₂ ⊢
  have hlow := tilt_event_lower hm₁ hσ hz hG₂ (E := E)
    fun U _ hU => ⟨(hE U hU).1.1.1,(hE U hU).2⟩
  refine le_trans ?_ hlow
  have hmass' : c*s.xi i ≤ rowAvg (m*s.d i) univ fun U => ind (E U) := by
    refine le_trans (le_of_eq (by simp only [c]; ring)) (hmass.trans (rowAvg_mono fun U _ hU =>
      ind_mono fun h => ⟨hU,h⟩))
  have h₃ := mul_le_mul_of_nonneg_right (adverse_const_le (b := b) hc₁ (j := j) hq₀ hqm
    (by omega : m ≤ 2*q)) hξ.le
  have h₄ : B*((1+|z|)^14*s.tau i)^2 ≤ B*(2^14)^2*(s.tau i)^2 := by
    have : (1+|z|)^14 ≤ 2^14 := pow_le_pow_left₀ (by positivity) (by linarith) 14
    calc
      _ ≤ B*(2^14*s.tau i)^2 := by gcongr
      _ = _ := by ring
  have h₅ : 2*Real.exp 4*(B*((1+|z|)^14*s.tau i)^2) ≤ Real.exp (-4)/4*c*s.xi i := by
    rw [le_div_iff₀ (by positivity)] at hτ₃
    calc
      _ ≤ 2*Real.exp 4*(B*(2^14)^2*(s.tau i)^2) := by gcongr
      _ = s.tau i*(2*Real.exp 4*(B*(2^14)^2))*s.tau i := by ring
      _ ≤ _ := mul_le_mul hτ₃ hτξ hτ.le (by positivity)
  have h₆ := mul_le_mul_of_nonneg_left hmass' (show 0 ≤ Real.exp (-4)/2 by positivity)
  change _ ≤ Real.exp (-4)/4*c*s.xi i at h₃
  linarith

theorem poolNum_continuous {N : ℕ} (K : ℕ) (I : Type u₁) (O : Type u₂) [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (v : Fin N → ℝ) (n : ℕ) (U : Row N) :
    Continuous fun c : ℝ => poolNum K I O v c n U := by
  unfold poolNum
  apply continuous_finsetSum
  intro p _
  split_ifs
  · have h (x : ℕ) : Continuous fun c : ℝ => 1+c*poolSlot v x p := by fun_prop
    exact continuous_const.mul (continuous_finsetProd (range n) fun x _ => h x)
  · exact continuous_const

/-- The pool law is continuous in the displacement. -/
theorem tilt_continuous {N K : ℕ} {I : Type u₁} {O : Type u₂} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (v : Fin N → ℝ) (l d : ℝ) (f : Row N → ℝ) :
    Continuous fun z : ℝ => tiltedPoolExpect (K := K) (I := I) (O := O) v l (-z*d) f := by
  have h (n : ℕ) (U : Row N) : Continuous fun z : ℝ => poolNum K I O v (-z*d/l) n U :=
    (poolNum_continuous K I O v n U).comp (by fun_prop : Continuous fun z : ℝ => -z*d/l)
  simp only [pool_tilt_sum]
  fun_prop

/-- **Lemma 18.6**: the additional mean of the cutoff at a first group is at least
`c₂ q^{j-4}ξ`. -/
theorem adverse_gain {b c₁ : ℝ} (hb : 0 < b) (hb₁ : b < 1) (hc₁ : 0 < c₁) {ε δ C₀ γ : ℝ}
    (hδ : 0 < δ) (hδb : δ < b/4) (hγ : 0 < γ) (hγ₁ : γ ≤ 1/5) {q m : ℕ} (hq : 2 ≤ q)
    (hqC : 60/c₁+3 ≤ q) (hq₁ : 4 ≤ ε*q) (hm : m = q ∨ m = q+1) {s : HomogeneousSequence}
    (hs : s.Valid ε) : ∀ᶠ i in atTop, c₁*s.xi i ≤ s.tail b i →
      ∀ {K : ℕ} {I : Type u₁} {O : Type u₂} [Fintype I] [Fintype O] [DecidableEq I]
        [DecidableEq O], Node (s.N i) (s.d i) m K I O γ →
        adverseConst b c₁*((q:ℝ)^⌊ε*q/4⌋₊/q^4)*s.xi i ≤ ∫ z in Set.Icc (-1:ℝ) 1,
          tiltedPoolExpect (K := K) (I := I) (O := O) (s.coeff i) (γ*m*s.d i) (-z*s.d i)
            fun U => ind (Adverse s i C₀ ε δ q m U) := by
  filter_upwards [adverse_point.{u₁,u₂} (C₀ := C₀) hb hb₁ hc₁ hδ hδb hγ hγ₁ hq hqC hq₁ hm hs,
    eventually_good hs] with i h hi
  intro ht K I O _ _ _ _ hn
  have hξ : 0 < s.xi i := xi_pos hi
  have hc : 0 < adverseConst b c₁ := by unfold adverseConst; positivity
  have hq₀ : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  let A := adverseConst b c₁*((q:ℝ)^⌊ε*q/4⌋₊/q^3)*s.xi i
  have hA : 0 ≤ A := by positivity
  calc
    _ ≤ A := by
      simp only [A]; gcongr
      norm_num
    _ ≤ ∫ _z in Set.Icc (-1:ℝ) 1, A := by
      have hv : volume.real (Set.Icc (-1:ℝ) 1) = 2 := by
        rw [measureReal_def,Real.volume_Icc]; norm_num
      rw [setIntegral_const,hv,smul_eq_mul]; linarith
    _ ≤ _ := setIntegral_mono_on (continuous_const.integrableOn_Icc)
      ((tilt_continuous _ _ _ _).integrableOn_Icc) measurableSet_Icc
      fun z hz => h ht hn z (abs_le.mpr hz)

end WindowRepairs
