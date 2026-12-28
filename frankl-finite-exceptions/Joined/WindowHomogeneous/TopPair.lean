module

public import Joined.WindowHomogeneous.PoolSwap
public import Joined.WindowHomogeneous.Top
public import Joined.WindowHomogeneous.TreeAbove

@[expose] public section

/-! Lemma 18.8 for the two top groups. The cutoffs need not live on one space: the pool law of
the second group at `-z` is the law of the complement of the first pool at `z`, so
`P(X ≥ z)+P(Y ≥ -z) ≤ 1+e(z)`, and the two layer integrals add up. -/

open MeasureTheory WindowMerge WindowRepairs Window Window.Location Filter
open scoped BigOperators Topology
namespace WindowHomogeneous
noncomputable section

variable {N d n a b : ℕ} {v : Fin N → ℝ} {τ H : ℝ}

theorem Child.mean_layer {P : Finset (Fin N) → Prop} (c : Child N d v P H n)
    (w : ScoreWin N d v τ H) (hn : 0 < n)
    (hp : ∀ z, |z| ≤ n*H → c.pass z ≤ poolProb d n v z P) :
    ∫ x, c.X x ∂c.μ ≤ -(n*H)+∫ z in -(n*H)..(n*H), poolProb d n v z P := by
  have hH : 0 ≤ (n:ℝ)*H := mul_nonneg (Nat.cast_nonneg _) w.H_nonneg
  have h₁ := measured_cutoff_layer c.μ c.X c.meas (-(n*H)) c.hi c.lo_le c.mem id (fun _ => 1)
    intervalIntegrable_const (fun z _ => by simp)
  simp only [id,one_mul] at h₁
  have hc := poolProb_continuous d n v P
  have hi (x y : ℝ) : IntervalIntegrable (fun z => poolProb d n v z P) volume x y :=
    hc.intervalIntegrable _ _
  have h₂ : ∫ z in -(n*H)..c.hi, measuredCutoffTail c.μ c.X z ≤
      ∫ z in -(n*H)..c.hi, poolProb d n v z P := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo c.lo_le
      ((tail_antitone c.μ c.X).antitoneOn _).intervalIntegrable (hi _ _) fun z hz => ?_
    refine (c.tail z ⟨hz.1,hz.2.le⟩).le.trans (hp z ?_)
    exact abs_le.mpr ⟨hz.1.le,hz.2.le.trans c.hi_le⟩
  have h₃ : 0 ≤ ∫ z in c.hi..(n*H), poolProb d n v z P :=
    intervalIntegral.integral_nonneg c.hi_le fun z hz => poolProb_nonneg w hn
      (abs_le.mpr ⟨c.lo_le.trans hz.1,hz.2⟩) P
  rw [h₁,← intervalIntegral.integral_add_adjacent_intervals (hi (-(n*H)) c.hi) (hi c.hi (n*H))]
  linarith

theorem poolProb_le_one (w : ScoreWin N d v τ H) (hn : 0 < n) (hsz : 5*(n*d) ≤ 3*N) {z : ℝ}
    (hz : |z| ≤ n*H) (E : Finset (Fin N) → Prop) : poolProb d n v z E ≤ 1 := by
  classical
  haveI := pool_order hsz
  have hl : 0 < nodeRate d n := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    have : (0:ℝ) < d := by exact_mod_cast w.d_pos
    unfold nodeRate; positivity
  have h₁ := tilted_pool_mass (K := pairsOf d n) (I := InRest d n) (O := OutRest N d n) v
    (nodeRate d n) (-z*d) (by rw [nodeRate_floor]; have := pairsOf_mul d n; omega)
  rw [← h₁]
  unfold poolProb
  rw [← sub_nonneg,← pool_sub]
  exact pool_nonneg hl (win_clip w hn hz) fun U => by split_ifs <;> norm_num

/-- Two groups that never pass on a pool and its complement. -/
theorem pair_le (w : ScoreWin N d v τ H) (hτ₀ : 0 < τ) (hd : 200 ≤ d) (ha : 0 < a) (hab : a ≤ b) (hba : b ≤ a+1)
    (hN : N = (a+b)*d) (P Q : Finset (Fin N) → Prop) (hPQ : ∀ S, P S → ¬Q Sᶜ) {z : ℝ}
    (hz : |z| ≤ a*H) : poolProb d a v z P+poolProb d b v (-z) Q ≤
      1+(Real.exp (-nodeRate d a/12)+Real.exp (-nodeRate d b/12)) := by
  classical
  have hd₀ : (0:ℝ) < d := by exact_mod_cast w.d_pos
  have ha₀ : (0:ℝ) < a := by exact_mod_cast ha
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have h200 : 200 ≤ a*d := hd.trans (Nat.le_mul_of_pos_left _ ha)
  have hd' : a*d ≤ b*d := Nat.mul_le_mul_right _ hab
  have hd₂ : b*d ≤ a*d+d := (Nat.mul_le_mul_right _ hba).trans_eq (by ring)
  have hdd : d ≤ a*d := Nat.le_mul_of_pos_left _ ha
  have hN' : N = a*d+b*d := by rw [hN]; ring
  have p₁ := pairsOf_mul d a
  have p₂ := pairsOf_mul d b
  have hsz : 5*(a*d) ≤ 3*N := by omega
  have la : 0 < nodeRate d a := by unfold nodeRate; positivity
  have lb : 0 < nodeRate d b := by
    have : (0:ℝ) < b := by linarith
    unfold nodeRate; positivity
  have lab : nodeRate d a ≤ nodeRate d b := by unfold nodeRate; gcongr
  have fa : ⌊nodeRate d a+nodeRate d a⌋₊ < pairsOf d a := by rw [nodeRate_floor]; omega
  have fb : ⌊nodeRate d b+nodeRate d b⌋₊ < pairsOf d a := by rw [nodeRate_floor]; omega
  -- the second group on the complement of the first pool
  haveI := pool_order hsz
  have h₁ : poolProb d a v z P ≤ 1-poolProb d a v z (fun S => Q Sᶜ) := by
    have k₀ := tilted_pool_mass (K := pairsOf d a) (I := InRest d a) (O := OutRest N d a) v
      (nodeRate d a) (-z*d) fa.le
    have k₁ := pool_nonneg (K := pairsOf d a) (I := InRest d a) (O := OutRest N d a) la
      (win_clip w ha hz) (f := fun U => ((1:ℝ)-if P U then 1 else 0)-if Q Uᶜ then 1 else 0)
      (fun U => by
        by_cases h : P U
        · simp [h,hPQ U h]
        · simp only [h,if_false]; split_ifs <;> norm_num)
    rw [pool_sub,pool_sub,k₀] at k₁
    unfold poolProb
    linarith
  have h₂ : poolProb d a v z (fun S => Q Sᶜ) = tiltedPoolExpect (K := pairsOf d a)
      (I := OutRest N d a) (O := InRest d a) v (nodeRate d a) (z*d)
      (fun S => if Q S then 1 else 0) := by
    have := tilted_swap (K := pairsOf d a) (I := InRest d a) (O := OutRest N d a) v (nodeRate d a)
      (-z*d) (fun S => if Q S then (1:ℝ) else 0)
    rw [show -(-z*(d:ℝ)) = z*d by ring] at this
    exact this
  have hσ : 0 < 2*τ := by linarith
  have hsm : |2*τ*(z*d)| ≤ nodeRate d a/18 := by
    have k : 2*τ*H ≤ 1/720 := by linarith [w.small]
    rw [abs_mul (2*τ),abs_mul z,abs_of_pos hσ,abs_of_pos hd₀]
    unfold nodeRate
    calc
      2*τ*( |z| * d) ≤ 2*τ*(a*H*d) := by gcongr
      _ = (2*τ*H)*(a*d) := by ring
      _ ≤ 1/720*(a*d) := by gcongr
      _ = _ := by ring
  have h₃ := tilted_pool_compare_signed (K := pairsOf d a) (I := OutRest N d a) (O := InRest d a)
    (fun i => v i/(2*τ)) (nodeRate d a) (nodeRate d b) (2*τ*(z*d)) la lb hsm
    (hsm.trans (by linarith)) fa fb (fun S => if Q S then (1:ℝ) else 0)
    (fun S => by split_ifs <;> simp)
    (rescaled_score_range v _ hσ fun i j => by
      linarith [abs_sub (v i) (v j),w.bound i,w.bound j])
  rw [tilted_pool_rescale v _ hσ,tilted_pool_rescale v _ hσ] at h₃
  have h₄ := tilted_reindex (K := pairsOf d a) (K' := pairsOf d b) (I := OutRest N d a)
    (O := InRest d a) (I' := InRest d b) (O' := OutRest N d b) v (nodeRate d b) (z*d)
    (fun S => if Q S then (1:ℝ) else 0) fb.le (by rw [nodeRate_floor]; omega)
    (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
    (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  have h₅ : poolProb d b v (-z) Q = tiltedPoolExpect (K := pairsOf d a) (I := OutRest N d a)
      (O := InRest d a) v (nodeRate d b) (z*d) (fun S => if Q S then 1 else 0) := by
    rw [h₄]; unfold poolProb; rw [neg_neg]
  rw [h₂] at h₁
  rw [h₅]
  linarith [(abs_le.mp h₃).1]

/-- **Lemma 18.8** for two children, `a ≤ b ≤ a+1`. -/
theorem top_pair (w : ScoreWin N d v τ H) (hτ₀ : 0 < τ) (hd : 200 ≤ d) (ha : 2 ≤ a) (hab : a ≤ b)
    (hba : b ≤ a+1) (hN : N = (a+b)*d) {P Q : Finset (Fin N) → Prop}
    (hPQ : ∀ S, P S → ¬Q Sᶜ) (c₁ : Child N d v P H a) (c₂ : Child N d v Q H b)
    (h₁ : ∀ z, |z| ≤ a*H → c₁.pass z ≤ poolProb d a v z P)
    (h₂ : ∀ z, |z| ≤ b*H → c₂.pass z ≤ poolProb d b v z Q) {e : ℝ} (he₀ : 0 ≤ e)
    (he : ∀ z ∈ Set.Icc (a*H) (b*H), poolProb d b v z Q ≤ e) :
    ∫ x, c₁.X x ∂c₁.μ+∫ x, c₂.X x ∂c₂.μ ≤
      2*(a*H)*(Real.exp (-nodeRate d a/12)+Real.exp (-nodeRate d b/12))+H*e := by
  have hH := w.H_nonneg
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hba' : (b:ℝ) ≤ a+1 := by exact_mod_cast hba
  have haH : 0 ≤ (a:ℝ)*H := by positivity
  have hle : (a:ℝ)*H ≤ b*H := by gcongr
  have hsz : 5*(b*d) ≤ 3*N := by
    have k₁ : b*d ≤ a*d+d := (Nat.mul_le_mul_right _ hba).trans_eq (by ring)
    have k₃ : N = a*d+b*d := by rw [hN]; ring
    have : 2*d ≤ a*d := Nat.mul_le_mul_right _ ha
    omega
  have k₁ := c₁.mean_layer w (by omega) h₁
  have k₂ := c₂.mean_layer w (by omega) h₂
  have hc₁ := poolProb_continuous d a v P
  have hc₂ := poolProb_continuous d b v Q
  have hi (x y : ℝ) : IntervalIntegrable (fun z => poolProb d b v z Q) volume x y :=
    hc₂.intervalIntegrable _ _
  set E := Real.exp (-nodeRate d a/12)+Real.exp (-nodeRate d b/12) with hE
  have k₃ : (∫ z in -(a*H)..(a*H), poolProb d a v z P)+
      ∫ z in -(a*H)..(a*H), poolProb d b v z Q ≤ 2*(a*H)*(1+E) := by
    have m : ∫ z in -(a*H)..(a*H), poolProb d b v (-z) Q =
        ∫ z in -(a*H)..(a*H), poolProb d b v z Q := by
      rw [intervalIntegral.integral_comp_neg (fun z => poolProb d b v z Q),neg_neg]
    have i₂ : IntervalIntegrable (fun z => poolProb d b v (-z) Q) volume (-(a*H)) (a*H) :=
      (hc₂.comp continuous_neg).intervalIntegrable _ _
    rw [← m,← intervalIntegral.integral_add (hc₁.intervalIntegrable _ _) i₂]
    calc
      _ ≤ ∫ _z in -(a*H)..(a*H), (1+E) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((hc₁.add (hc₂.comp continuous_neg)).intervalIntegrable _ _)
          intervalIntegrable_const fun z hz => ?_
        exact pair_le w hτ₀ hd (by omega) hab hba hN P Q hPQ (abs_le.mpr hz)
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
  have k₄ : ∫ z in -(b*H)..-(a*H), poolProb d b v z Q ≤ b*H-a*H := by
    calc
      _ ≤ ∫ _z in -(b*H)..-(a*H), (1:ℝ) := by
        refine intervalIntegral.integral_mono_on (by linarith) (hi _ _)
          intervalIntegrable_const fun z hz => ?_
        exact poolProb_le_one w (by omega) hsz (abs_le.mpr ⟨hz.1,by linarith [hz.2]⟩) Q
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
  have k₅ : ∫ z in (a*H)..(b*H), poolProb d b v z Q ≤ H*e := by
    calc
      _ ≤ ∫ _z in (a*H)..(b*H), e :=
        intervalIntegral.integral_mono_on hle (hi _ _) intervalIntegrable_const he
      _ = (b*H-a*H)*e := by rw [intervalIntegral.integral_const,smul_eq_mul]
      _ ≤ _ := by gcongr; nlinarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-(b*H)) (-(a*H))) (hi (-(a*H)) (b*H)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-(a*H)) (a*H)) (hi (a*H) (b*H))] at k₂
  linarith

/-- **Lemma 18.8** along a sequence: the means of the two top groups add up to at most `Cτ³`. -/
theorem top_sum {s : HomogeneousSequence} {ε : ℝ} (hε : 0 < ε) (hs : s.Valid ε) {C₀ R h : ℝ}
    (hC₀ : 2 ≤ C₀) (hR : 1 ≤ R) :
    ∀ᶠ i in atTop, ∀ q, 0 < q → ∀ a b : ℕ, a ≤ b → b ≤ a+1 → a+b = s.r i →
      ∀ U m U' m', TreeChild s i C₀ ε R h q a U m → TreeChild s i C₀ ε R h q b U' m' →
        m+m' ≤ 27648*(s.tau i)^3 := by
  filter_upwards [eventually_scale (C := 6) hs hR,hs.1.eventually_ge_atTop 30000,hs.2.2.1]
    with i hi hr hv
  obtain ⟨hg,hN,hd,hτ,hτ₁,-,hH₁,hH₆,hHd,hw⟩ := hi
  rintro q hq a b hab hba hsum U m U' m' ⟨c₁,-,p₁,-,rfl⟩ ⟨c₂,-,p₂,-,rfl⟩
  have ha : 14000 ≤ a := by omega
  have hNe : s.N i = (a+b)*s.d i := by rw [hsum]
  have ha' : (14000:ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hba' : (b:ℝ) ≤ a+1 := by exact_mod_cast hba
  have hd₀ : (0:ℝ) < s.d i := by exact_mod_cast hg.d_pos
  have hsz : 5*(b*s.d i) ≤ 3*s.N i := by
    rw [hNe,← mul_assoc,← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have hexcl : ∀ S, groupTest s i C₀ ε q a S → ¬groupTest s i C₀ ε q b Sᶜ := by
    intro S h₁ h₂
    refine top_groups_exclusive (ε := ε) hg.scores.2.1 (by omega) (by omega) (by nlinarith)
      (by nlinarith) ?_ ?_ S h₁ h₂
    · have k₁ := allowed_add ε q a b
      have k₂ : ((allowed ε q (a+b):ℕ):ℝ) ≤ ε*q/4*(a+b:ℕ)/q := by
        unfold allowed
        refine Nat.cast_div_le.trans ?_
        push_cast
        gcongr
        exact Nat.floor_le (by positivity)
      have k₃ : ((allowed ε q a+allowed ε q b:ℕ):ℝ) ≤ (allowed ε q (a+b):ℕ) := by
        exact_mod_cast k₁
      have hq' : (0:ℝ) < q := by exact_mod_cast hq
      have hm : (0:ℝ) < (a+b:ℕ) := by push_cast; linarith
      calc
        _ ≤ ε*q/4*(a+b:ℕ)/q := k₃.trans k₂
        _ = ε*(a+b:ℕ)/4 := by field_simp
        _ < _ := by nlinarith [mul_pos hε hm]
    · rw [hsum]
      intro X hX
      exact hv.2.1 X fun j => ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(hX j).2⟩,
        mem_support.mp (hX j).1⟩
  have hb₂ : 5*b ≤ 3*s.r i := by omega
  have hE : ∀ z ∈ Set.Icc (a*winR R (s.tau i)) (b*winR R (s.tau i)),
      poolProb (s.d i) b (s.coeff i) z (groupTest s i C₀ ε q b) ≤
        4*Real.exp (-(a*(winR R (s.tau i))^2/1728)) := by
    intro z hz
    have ha₀ : (0:ℝ) < a := by linarith
    have hz₁ : winR R (s.tau i) ≤ z/a := by rw [le_div_iff₀ ha₀]; linarith [hz.1]
    have hz₂ : z/a ≤ 2*winR R (s.tau i) := by
      rw [div_le_iff₀ ha₀]
      refine hz.2.trans ?_
      nlinarith
    have k := top_pass_small hg hN (std_node hsz) hb₂ (by norm_num) (by norm_num) (H := z/a)
      (by have := hw.small; nlinarith) (by omega : 0 < a) hab (by omega) (hH₆.trans hz₁)
      (k := allowed ε q b) (A := support s i) (C₀ := C₀)
    rw [mul_div_cancel₀ z ha₀.ne'] at k
    refine LE.le.trans k (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have : (winR R (s.tau i))^2 ≤ (z/a)^2 := by gcongr
    have := mul_le_mul_of_nonneg_left this ha₀.le
    linarith
  have hmain := top_pair hw hτ hd (by omega) hab hba hNe hexcl c₁ c₂ p₁ p₂ (by positivity) hE
  set H := winR R (s.tau i) with hH
  set x := Real.exp (-(a*H^2/1728)) with hx
  have hx₀ : 0 < x := Real.exp_pos _
  have e₁ : Real.exp (-nodeRate (s.d i) a/12) ≤ x := by
    refine Real.exp_le_exp.mpr ?_
    have : a*H^2 ≤ a*(s.d i:ℝ) := by gcongr
    unfold nodeRate; nlinarith [mul_pos (by linarith : (0:ℝ) < a) hd₀]
  have e₂ : Real.exp (-nodeRate (s.d i) b/12) ≤ x := by
    refine (Real.exp_le_exp.mpr ?_).trans e₁
    have : (a:ℝ)*s.d i ≤ b*s.d i := by gcongr
    unfold nodeRate; linarith
  have h₁ := size_exp_small (c := 1/1728) (by norm_num) hR 1 (a := a) (by linarith) hτ hτ₁
  rw [← hH,show 1/1728*a*H^2 = a*H^2/1728 by ring,pow_one] at h₁
  norm_num at h₁
  have hH₀ : 0 < H := by linarith
  calc
    _ ≤ 2*(a*H)*(x+x)+H*(4*x) := hmain.trans (by gcongr)
    _ ≤ 8*((a*H)*x) := by nlinarith [mul_pos hH₀ hx₀]
    _ ≤ _ := by linarith

end
end WindowHomogeneous
