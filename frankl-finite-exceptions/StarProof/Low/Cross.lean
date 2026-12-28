module

public import StarProof.Low.Stop
public import StarProof.Slices.Tools
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

open Finset
namespace Low
open StarProofLastStretch
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {z k : ℕ} {θ L : ℝ} {d : ι → ℕ} {g : ι → Finset ℕ → ℝ}

/-- probability of the event -/
noncomputable def PP (s : Finset ι) (z k : ℕ) (d : ι → ℕ) (g : ι → Finset ℕ → ℝ) : ℝ :=
  pr (fun _ => 1) d g s.toList (range (z+k))

theorem sz_toList : sz d s.toList = ∑ i ∈ s, d i := by unfold sz; exact sum_map_toList s d

theorem pp_nonneg (h : Adm s z k d g) : 0 ≤ PP s z k d g :=
  pr_nonneg (fun _ => zero_le_one) (fun i hi A => (h.nn (mem_toList.mp hi) A).1) _

theorem pp_step (hs : ∑ i ∈ s, d i ≤ z + k) : av s (z+k) (PP s z k) d g = PP s z (k+1) d g := by
  have h1 := reveal (d := d) (g := g) s.toList (range (z+k+1)) (nodup_toList s) (m := z+k) (by simp)
    (by rw [sz_toList, card_range]; omega)
  rw [card_range, range_erase, sz_toList, sum_map_toList] at h1
  have h3 : (0:ℝ) < ((z+k+1:ℕ):ℝ) := by positivity
  unfold av
  rw [div_eq_iff h3.ne', mul_comm (PP s z (k+1) d g)]
  exact h1.symm

theorem pp_zero (h : Adm s z 0 d g) : PP s z 0 d g = ZZ s z 0 d g := by
  unfold PP ZZ
  rw [Nat.add_zero]
  have h1 : pr (fun _ => 1) d g s.toList (range z) = (s.toList.map fun i => avg (range z) (d i) (g i)).prod := by
    refine pr_const s.toList _ (by rw [sz_toList]; simpa using h.hs) fun i hi P hP hc => ?_
    have hd := h.dle (mem_toList.mp hi)
    rw [← avg_const (V := range z) (a := d i) (by simpa using hd) (g i P)]
    refine avg_congr fun A hA hAc => h.dep i (mem_toList.mp hi) P A hP hA (hc.trans hAc.symm) ?_
    rw [sdiff_eq_empty_iff_subset.mpr hP, sdiff_eq_empty_iff_subset.mpr hA]
  rw [h1]; exact prod_map_toList _ _

open Classical in
/-- positive product -/
noncomputable def I1 (s : Finset ι) (z : ℕ) (k : ℕ) (d : ι → ℕ) (g : ι → Finset ℕ → ℝ) : ℝ :=
  if 0 < ZZ s z k d g then 1 else 0

theorem i1_le : I1 s z k d g ≤ 1 := by unfold I1; split_ifs <;> norm_num

/-- with only pads left the product is `0` or `1` -/
theorem i1_zero (h : Adm s z 0 d g) : I1 s z 0 d g ≤ ZZ s z 0 d g := by
  unfold I1
  split_ifs with h1
  · refine le_of_eq (Eq.symm (prod_eq_one fun i hi => ?_))
    have hd := h.dle hi
    have h2 : 0 < avg (range (z+0)) (d i) (g i) := by
      refine lt_of_le_of_ne (avg_nonneg fun A _ _ => (h.nn hi A).1) fun e => ?_
      unfold ZZ at h1; rw [prod_eq_zero hi e.symm] at h1; exact lt_irrefl _ h1
    obtain ⟨P, hP, hPc, hP0⟩ : ∃ P ⊆ range (z+0), P.card = d i ∧ g i P ≠ 0 := by
      by_contra hn; push Not at hn
      rw [avg_congr hn, avg_const (by simpa using hd)] at h2
      exact lt_irrefl _ h2
    have h3 := (h.h01 i hi P).resolve_left hP0
    rw [← avg_const (V := range (z+0)) (a := d i) (by simpa using hd) 1]
    refine avg_congr fun A hA hAc => ?_
    rw [← h3]
    refine h.dep i hi A P hA hP (hAc.trans hPc.symm) ?_
    rw [sdiff_eq_empty_iff_subset.mpr (show P ⊆ range z from hP), sdiff_eq_empty_iff_subset.mpr (show A ⊆ range z from hA)]
  · exact zz_nonneg h

/-! ### the crossing probability -/
/-- exponential moment of the number of covered labels among the first `z + 1` -/
noncomputable def EM (L : ℝ) (z M q : ℕ) : ℝ :=
  avg (range M) q (fun W => Real.exp (L * ((W ∩ range (z+1)).card : ℝ)))

noncomputable def PH (s : Finset ι) (L : ℝ) (z k : ℕ) (d : ι → ℕ) (_ : ι → Finset ℕ → ℝ) : ℝ :=
  if k = 0 then 0 else EM L z (z+k) (∑ i ∈ s, d i)

theorem ph_nonneg : 0 ≤ PH s L z k d g := by
  unfold PH; split_ifs
  · exact le_rfl
  · exact avg_nonneg fun _ _ _ => (Real.exp_pos _).le

theorem ph_step (hs : ∑ i ∈ s, d i ≤ z + k) : av s (z+k) (PH s L z k) d g ≤ PH s L z (k+1) d g := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine le_trans (le_of_eq ?_) ph_nonneg
    simp [av, PH]
  have h3 : (0:ℝ) < ((z+k+1:ℕ):ℝ) := by positivity
  have e0 : PH s L z k d g = EM L z (z+k) (∑ i ∈ s, d i) := by simp [PH, hk.ne']
  have e1 : ∑ i ∈ s, (d i : ℝ) * PH s L z k (dU d i) (gU (z+k) g i) =
      ((∑ i ∈ s, d i : ℕ):ℝ) * EM L z (z+k) (∑ i ∈ s, d i - 1) := by
    push_cast; rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rcases Nat.eq_zero_or_pos (d i) with h0 | h0
    · simp [h0]
    · have := Adm.sum_dU hi h0
      simp only [PH, hk.ne', ite_false]
      rw [show ∑ j ∈ s, dU d i j = ∑ j ∈ s, d j - 1 by omega]
  have e2 : PH s L z (k+1) d g = EM L z (z+k+1) (∑ i ∈ s, d i) := by simp [PH, Nat.add_assoc]
  unfold av
  rw [e0, e1, e2, div_le_iff₀ h3]
  refine le_of_eq ?_
  have h1 := split_all (V := range (z+k+1)) (m := z+k) (by simp) (by rw [card_range]; omega : ∑ i ∈ s, d i ≤ _)
    (fun W => Real.exp (L * ((W ∩ range (z+1)).card : ℝ)))
  rw [card_range, range_erase] at h1
  have h4 : ∀ A : Finset ℕ, insert (z+k) A ∩ range (z+1) = A ∩ range (z+1) := fun A =>
    insert_inter_of_notMem (by rw [mem_range]; omega)
  simp only [h4] at h1
  rw [mul_comm (EM _ _ _ _)]
  exact h1.symm

theorem mean_card {M q K : ℕ} (hq : q ≤ M) (hK : K ≤ M) :
    avg (range M) q (fun W => ((W ∩ range K).card : ℝ)) = q / M * K := by
  classical
  have h := mean1 (V := range M) (a := q) (c := fun i => if i ∈ range K then 1 else 0) (by simpa using hq)
  have e : ∀ W : Finset ℕ, lin (fun i => if i ∈ range K then 1 else 0) W = ((W ∩ range K).card : ℝ) := by
    intro W; unfold lin; rw [sum_ite_mem]; simp
  rw [avg_congr (g := lin (fun i => if i ∈ range K then 1 else 0)) fun W _ _ => (e W).symm, h, pi1, card_range]
  congr 1
  unfold ps
  simp only [pow_one, sum_ite_mem]
  rw [inter_eq_right.mpr (range_subset_range.mpr hK)]; simp

theorem em_lower (hL : 0 ≤ L) (hk : 0 < k) {q : ℕ} (hq : q ≤ z + k) (hθ : θ * ((z+k:ℕ):ℝ) < q) :
    Real.exp (L * ((z+1:ℕ) * θ)) ≤ EM L z (z+k) q := by
  refine le_trans ?_ (exp_avg_le (by simpa using hq) _)
  rw [avg_mul_left, mean_card hq (by omega)]
  have h3 : (0:ℝ) < ((z+k:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < z + k)
  have : θ ≤ q / ((z+k:ℕ):ℝ) := by rw [le_div_iff₀ h3]; exact hθ.le
  rw [mul_comm ((z+1:ℕ):ℝ)]
  gcongr

theorem em_upper {M q : ℕ} {p B : ℝ} (hL : 0 ≤ L) (hq : q ≤ M) (hz : z + 1 ≤ M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : (q:ℝ) ≤ p * M) (hB : 1 + p * (Real.exp L - 1) ≤ Real.exp B) :
    EM L z M q ≤ Real.exp ((z+1:ℕ) * B) := by
  classical
  have hc : 0 ≤ Real.exp L - 1 := by linarith [Real.add_one_le_exp L]
  have h1 : ∀ W : Finset ℕ, Real.exp (L * ((W ∩ range (z+1)).card : ℝ)) =
      ∑ T ∈ (range (z+1)).powerset, (Real.exp L - 1)^T.card * (if T ⊆ W then (1:ℝ) else 0) := by
    intro W
    have e1 : Real.exp (L * ((W ∩ range (z+1)).card : ℝ)) =
        ∏ x ∈ range (z+1), (1 + (Real.exp L - 1) * (if x ∈ W then (1:ℝ) else 0)) := by
      have : ∀ x ∈ range (z+1), (1 + (Real.exp L - 1) * (if x ∈ W then (1:ℝ) else 0)) =
          if x ∈ W then Real.exp L else 1 := fun x _ => by split_ifs <;> ring
      rw [prod_congr rfl this, prod_ite, prod_const, prod_const_one, mul_one, ← Real.exp_nat_mul, mul_comm L,
        filter_mem_eq_inter, inter_comm]
    rw [e1, prod_one_add]
    refine sum_congr rfl fun T _ => ?_
    rw [prod_mul_distrib, prod_const]
    congr 1
    split_ifs with h
    · exact prod_eq_one fun x hx => by simp [h hx]
    · obtain ⟨x, hx, hxW⟩ := not_subset.mp h
      exact prod_eq_zero hx (by simp [hxW])
  unfold EM
  rw [avg_congr fun W _ _ => h1 W, avg_sum]
  have h2 : ∀ T ∈ (range (z+1)).powerset,
      avg (range M) q (fun W => (Real.exp L - 1)^T.card * (if T ⊆ W then (1:ℝ) else 0)) ≤
        (p * (Real.exp L - 1))^T.card * 1^((range (z+1)).card - T.card) := by
    intro T hT
    rw [avg_mul_left, mul_pow, one_pow, mul_one, mul_comm (p^_)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact contain_prob hp0 hp1 T _ q ((mem_powerset.mp hT).trans (range_subset_range.mpr hz)) (by simpa using hq)
      (by simpa using hp)
  refine (sum_le_sum h2).trans ?_
  rw [sum_pow_mul_eq_add_pow, card_range, Real.exp_nat_mul, add_comm]
  exact pow_le_pow_left₀ (by positivity) hB _

/-- probability that the stopped product is positive -/
theorem i1_bound (hL : 0 ≤ L) (hθ1 : θ < 1) (h : Adm s z k d g) (hk : 0 < k) {p B : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : ((∑ i ∈ s, d i : ℕ):ℝ) ≤ p * ((z+k:ℕ):ℝ)) (hB : 1 + p * (Real.exp L - 1) ≤ Real.exp B) :
    St s z θ (I1 s z) k d g ≤ PP s z k d g + Real.exp (-((z+1:ℕ) * (L * θ - B))) := by
  have key := St_le (s := s) (z := z) (f := I1 s z)
    (F := fun k d g => 1 * PP s z k d g + Real.exp (-(L * ((z+1:ℕ) * θ))) * PH s L z k d g) hθ1
    (fun k d g h hs => ?_) (fun k d g h h1 h2 => ?_) k d g h
  · refine key.trans ?_
    rw [one_mul]
    gcongr
    simp only [PH, hk.ne', ite_false]
    refine (mul_le_mul_of_nonneg_left (em_upper (z := z) hL h.hs (by omega) hp0 hp1 hp hB) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have := (i1_zero h).trans_eq (pp_zero h).symm
      have := mul_nonneg (Real.exp_pos (-(L * ((z+1:ℕ) * θ)))).le (ph_nonneg (s := s) (L := L) (z := z) (k := 0) (d := d) (g := g))
      linarith
    · have h2 := em_lower hL hk h.hs (hs.resolve_left hk.ne')
      have h3 := pp_nonneg h
      have h4 : 1 ≤ Real.exp (-(L * ((z+1:ℕ) * θ))) * PH s L z k d g := by
        simp only [PH, hk.ne', ite_false]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith [i1_le (s := s) (z := z) (k := k) (d := d) (g := g)]
  · rw [av_lin, pp_step h1]
    gcongr
    exact ph_step h1

/-- **Hölder** at a stopping time -/
theorem holder {a a' P Q : ℝ} (hθ1 : θ < 1) (ha : 0 < a) (haa : a ≤ a') (hP : 0 < P) (hQ : 0 < Q)
    (h : Adm s z k d g) (h1 : St s z θ (I1 s z) k d g ≤ P)
    (h2 : St s z θ (fun k d g => ZZ s z k d g ^ a') k d g ≤ Q) :
    St s z θ (fun k d g => ZZ s z k d g ^ a) k d g ≤ P ^ (1 - a/a') * Q ^ (a/a') := by
  have ha' : 0 < a' := ha.trans_le haa
  set lam := a/a' with hl
  have l0 : 0 ≤ lam := div_nonneg ha.le ha'.le
  have l1 : lam ≤ 1 := (div_le_one ha').mpr haa
  set C := P ^ (1 - lam) * Q ^ lam with hC
  have hC0 : 0 ≤ C := by positivity
  have h3 := St_mono (s := s) (z := z) hθ1 (f := fun k d g => ZZ s z k d g ^ a)
    (f' := fun k d g => C * ((1-lam)/P) * I1 s z k d g + C * (lam/Q) * ZZ s z k d g ^ a') (fun k d g h => ?_) k d g h
  · rw [St_lin] at h3
    refine h3.trans ?_
    have e1 : C * ((1-lam)/P) * St s z θ (I1 s z) k d g ≤ C * ((1-lam)/P) * P :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hC0 (div_nonneg (by linarith) hP.le))
    have e2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC0 (div_nonneg l0 hQ.le))
    have e3 : C * ((1-lam)/P) * P + C * (lam/Q) * Q = C := by field_simp; ring
    linarith
  · have hz := zz_nonneg h
    rcases hz.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow ha.ne', Real.zero_rpow ha'.ne']
      have : I1 s z k d g = 0 := by unfold I1; rw [← h0]; simp
      rw [this]; simp
    · have : I1 s z k d g = 1 := by unfold I1; simp [h0]
      rw [this, mul_one]
      have h4 := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - lam) l0 (inv_nonneg.mpr hP.le)
        (div_nonneg (Real.rpow_nonneg hz a') hQ.le) (by ring)
      have e : ZZ s z k d g ^ a = C * (P⁻¹ ^ (1-lam) * (ZZ s z k d g ^ a' / Q)^lam) := by
        rw [Real.inv_rpow hP.le, Real.div_rpow (Real.rpow_nonneg hz _) hQ.le, ← Real.rpow_mul hz,
          show a' * lam = a by rw [hl]; field_simp, hC]
        have := (Real.rpow_pos_of_pos hP (1-lam)).ne'
        have := (Real.rpow_pos_of_pos hQ lam).ne'
        field_simp
      rw [e]
      refine (mul_le_mul_of_nonneg_left h4 hC0).trans_eq ?_
      rw [inv_eq_one_div]; ring

/-! ### the chain over a mesh -/
/-- the product of the bounds `P θ_j ^ (θ_{j+1} - θ_j)`, the last step going up to `1` -/
noncomputable def ch (P : ℝ → ℝ) : List ℝ → ℝ
  | [] => 1
  | [θ] => P θ ^ (1 - θ)
  | θ :: θ' :: l => P θ ^ (θ' - θ) * ch P (θ' :: l)

theorem ch_pos {P : ℝ → ℝ} (hP : ∀ θ, 0 < P θ) : ∀ l, 0 < ch P l
  | [] => one_pos
  | [θ] => Real.rpow_pos_of_pos (hP θ) _
  | θ :: θ' :: l => mul_pos (Real.rpow_pos_of_pos (hP θ) _) (ch_pos hP (θ' :: l))

theorem chain {P : ℝ → ℝ} (hP : ∀ θ, 0 < P θ) (h : Adm s z k d g) : ∀ (l : List ℝ) (θ : ℝ),
    (θ :: l).IsChain (· ≤ ·) → 0 < θ → (∀ x ∈ θ :: l, x < 1) →
    (∀ x ∈ θ :: l, St s z x (I1 s z) k d g ≤ P x) →
    St s z θ (fun k d g => ZZ s z k d g ^ (1-θ)⁻¹) k d g ≤ ch P (θ :: l) ^ (1-θ)⁻¹ := by
  intro l
  induction l with
  | nil =>
    intro θ _ h0 h1 h2
    have hθ1 := h1 θ (by simp)
    have h3 : 0 < 1 - θ := by linarith
    refine (St_mono hθ1 (f' := I1 s z) (fun k d g h => ?_) k d g h).trans ((h2 θ (by simp)).trans (le_of_eq ?_))
    · unfold I1
      split_ifs with h4
      · exact Real.rpow_le_one h4.le (zz_le h) (inv_nonneg.mpr h3.le)
      · rw [le_antisymm (not_lt.mp h4) (zz_nonneg h), Real.zero_rpow (inv_pos.mpr h3).ne']
    · rw [ch, ← Real.rpow_mul (hP θ).le, mul_inv_cancel₀ h3.ne', Real.rpow_one]
  | cons θ' l ih =>
    intro θ hc h0 h1 h2
    obtain ⟨hθθ, hc⟩ := List.isChain_cons_cons.mp hc
    have hθ1 := h1 θ (by simp)
    have hθ'1 := h1 θ' (by simp)
    have h3 : 0 < 1 - θ := by linarith
    have h3' : 0 < 1 - θ' := by linarith
    have h4 := ih θ' hc (by linarith) (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
    have h5 := St_later hθθ ⟨by linarith, hθ'1, inv_mul_cancel₀ h3'.ne'⟩ k d g h
    have hR := ch_pos hP (θ' :: l)
    refine (holder hθ1 (inv_pos.mpr h3) (inv_anti₀ h3' (by linarith)) (hP θ) (Real.rpow_pos_of_pos hR _) h
      (h2 θ (by simp)) (h5.trans h4)).trans (le_of_eq ?_)
    rw [ch, Real.mul_rpow (Real.rpow_nonneg (hP θ).le _) hR.le, ← Real.rpow_mul (hP θ).le, ← Real.rpow_mul hR.le]
    congr 2
    · field_simp; ring
    · field_simp

/-- **the lower bound**, for a finite mesh `θ_0 < θ_1 < … < 1` -/
theorem main_lower {P : ℝ → ℝ} (hP : ∀ θ, 0 < P θ) (h : Adm s z k d g) {l : List ℝ} {θ : ℝ}
    (hc : (θ :: l).IsChain (· ≤ ·)) (h0 : 0 < θ) (h1 : ∀ x ∈ θ :: l, x < 1)
    (h2 : ∀ x ∈ θ :: l, St s z x (I1 s z) k d g ≤ P x) : ZZ s z k d g ≤ ch P (θ :: l) := by
  have hθ1 := h1 θ (by simp)
  have h3 : 0 < 1 - θ := by linarith
  have h4 := (zz_le_St ⟨h0, hθ1, inv_mul_cancel₀ h3.ne'⟩ k d g h).trans (chain hP h l θ hc h0 h1 h2)
  exact (Real.rpow_le_rpow_iff (zz_nonneg h) (ch_pos hP _).le (inv_pos.mpr h3)).mp h4

end Low
