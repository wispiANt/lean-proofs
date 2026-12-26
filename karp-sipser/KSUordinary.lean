module
public import KSUordMass
@[expose] public section

namespace ULocal
open KS KSRandom Finset KSAttachment Filter Topology
noncomputable section
variable {n k : ℕ} {c d z D θ ρ κ K ε : ℝ}

private theorem ord_label (hc : 0 < c) (hn : 0 < (n:ℝ))
    (hκ : 0 < κ) (low : κ*n ≤ k) (hk : k ≤ n)
    (hr : c * Real.exp (d+3*z+D*θ+K*ρ) < 1) :
    (n.choose k : ℝ) *
      (↑(2*k+1) * (k.factorial * (c/n)^k * Real.exp (k*(3*z+D*θ+K*ρ))) *
      Real.exp (k*d)) ≤ (4 * fifth (c*Real.exp (d+3*z+D*θ+K*ρ)) / κ^5) / (n:ℝ)^3 := by
  let ξ := c * Real.exp (d+3*z+D*θ+K*ρ)
  have fp : (0:ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have eq : (n:ℝ)^k / k.factorial *
      (↑(2*k+1) * (k.factorial * (c/n)^k * Real.exp (k*(3*z+D*θ+K*ρ))) *
      Real.exp (k*d)) = ↑(2*k+1) * ξ^k := by
    unfold ξ
    rw [mul_pow c (Real.exp _),← Real.exp_natCast_mul,
      show (k:ℝ)*(d+3*z+D*θ+K*ρ) = k*(3*z+D*θ+K*ρ)+k*d by ring,Real.exp_add,div_pow]
    field_simp
  refine (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity)).trans ?_
  rw [eq]
  have xp : 0 ≤ ξ := by unfold ξ; positivity
  have a : ((2*k+1:ℕ):ℝ) ≤ 2 * ((k*k+1:ℕ):ℝ) := by exact_mod_cast (show 2*k+1 ≤ 2*(k*k+1) by nlinarith)
  refine (mul_le_mul_of_nonneg_right a (pow_nonneg xp k)).trans ?_
  rw [mul_assoc]
  have p := mul_le_mul_of_nonneg_left (poly_bound hn hκ low hk hk xp hr) (show (0:ℝ) ≤ 2 by norm_num)
  exact p.trans (le_of_eq (by ring))

private theorem ord_union_at (hc : 0 < c) (hn : 0 < (n:ℝ)) (hp : c/n < 1)
    (hz : 0 < z) (hD : Real.exp (-D) ≤ z^3) (hd : 0 ≤ D)
    (he : 4*c*ε ≤ z^2) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2) (hκ : 0 < κ)
    (lb : z^2 ≤ K*c*κ) (kn : 0 ≤ K) (hr : c * Real.exp (d+3*z+D*θ+K*ρ) < 1)
    (P : Finset (Fin n) → Board n → Prop)
    (fixed : ∀ W : Finset (Fin n), κ*n ≤ W.card → (W.card : ℝ) ≤ ε*n →
        mass (c/n) (P W) ≤ mass (c/n) (fun s => reg θ ρ W (U.net s)) * Real.exp (W.card*d)) :
    mass (c/n) (fun s : Board n => ∃ W, κ*n ≤ W.card ∧ (W.card : ℝ) ≤ ε*n ∧ P W s) ≤
      (4 * fifth (c * Real.exp (d+3*z+D*θ+K*ρ)) / κ^5) / n := by
  classical
  have hp0 := div_nonneg hc.le hn.le
  let J := Icc 1 n ×ˢ Icc 1 n
  let Q := fun x : ℕ × ℕ => fun s : Board n =>
    ∃ W, W.card = x.1 ∧ κ*n ≤ W.card ∧ (W.card : ℝ) ≤ ε*n ∧ P W s
  have upper (S : Finset (Fin n)) : S.card ≤ n :=
    (card_le_univ S).trans_eq (Fintype.card_fin n)
  refine (KSRect.union_bound hp0 hp.le J Q ?_).trans ?_
  · rintro s ⟨W,g,h,p⟩
    have kp : 0 < W.card := Nat.cast_pos.mp ((mul_pos hκ hn).trans_le g)
    exact ⟨(W.card,W.card),mem_product.mpr ⟨mem_Icc.mpr ⟨kp,upper _⟩,
      mem_Icc.mpr ⟨kp,upper _⟩⟩,W,rfl,g,h,p⟩
  let M := 4 * fifth (c * Real.exp (d+3*z+D*θ+K*ρ)) / κ^5
  have card : J.card = n*n := by simp [J,card_product,Nat.card_Icc]
  have eq : M/n = ∑ _x ∈ J, M/(n:ℝ)^3 := by
    rw [sum_const,card,nsmul_eq_mul,Nat.cast_mul]
    field_simp
  rw [eq]
  apply sum_le_sum
  rintro ⟨k,a⟩ hka
  have hk := (mem_Icc.mp (mem_product.mp hka).1).2
  let B := (univ : Finset (Fin n)).powersetCard k
  let F := fun (W : Finset (Fin n)) s => κ*n ≤ W.card ∧ (W.card : ℝ) ≤ ε*n ∧ P W s
  refine (KSRect.union_bound hp0 hp.le B F ?_).trans ?_
  · rintro s ⟨W,r,g,h,p⟩
    exact ⟨W,mem_powersetCard.mpr ⟨subset_univ _,r⟩,g,h,p⟩
  have bs : B.card = n.choose k := by simp [B,card_powersetCard]
  by_cases good : κ*n ≤ k ∧ (k : ℝ) ≤ ε*n
  swap
  · have zero : ∑ W ∈ B, mass (c/n) (F W) = 0 := by
      apply sum_eq_zero
      intro W hw
      have e : W.card = k := (mem_powersetCard.mp hw).2
      simp only [F,e,mass]
      apply sum_eq_zero
      exact fun _ _ => ite_eq_right (fun a => good ⟨a.1,a.2.1⟩)
    rw [zero]
    have nn := fifth_lower (by positivity) hr 0
    have : 0 ≤ fifth (c * Real.exp (d+3*z+D*θ+K*ρ)) := by simpa using nn
    unfold M
    positivity
  refine le_trans ?_ (ord_label hc hn hκ good.1 hk hr)
  rw [← bs,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro W hw
  have e : W.card = k := (mem_powersetCard.mp hw).2
  subst k
  have scale : 4 * (c/n)*W.card ≤ z^2 := by
    have h := mul_le_mul_of_nonneg_left good.2 (show 0 ≤ 4 * (c/n) by positivity)
    exact h.trans ((le_of_eq (by field_simp : 4 * (c/n)*(ε*n) = 4*c*ε)).trans he)
  have lower : z^2 ≤ K * (c/n)*W.card := by
    refine lb.trans ?_
    exact (le_of_eq (by field_simp : K*c*κ = K*(c/n)*(κ*n))).trans
      (mul_le_mul_of_nonneg_left good.1 (by positivity))
  refine (mass_mono hp0 hp.le (B := P W) (fun s h => h.2.2)).trans ((fixed W good.1 good.2).trans ?_)
  exact mul_le_mul_of_nonneg_right (ord_mass hp0 hp.le hz hD hd hρ.le hρ' scale lower kn)
    (Real.exp_pos _).le

theorem ord_union {c d : ℝ} (hc : 0 < c) (hr : c * Real.exp d < 1) :
    ∃ ε₀ > (0:ℝ), ∃ θ > (0:ℝ), ∀ κ > (0:ℝ), ∃ ρ > (0:ℝ),
    ∀ P : ∀ n, Finset (Fin n) → Board n → Prop,
    (∀ᶠ n : ℕ in atTop, ∀ W : Finset (Fin n),
      κ*n ≤ W.card → (W.card : ℝ) ≤ ε₀*n →
        mass (c/n) (P n W) ≤
        mass (c/n) (fun s => reg θ ρ W (U.net s)) * Real.exp (W.card*d)) →
    Tendsto (fun n : ℕ => mass (c/n) (fun s : Board n =>
      ∃ W, κ*n ≤ W.card ∧ (W.card : ℝ) ≤ ε₀*n ∧ P n W s)) atTop (𝓝 0) := by
  let f (z : ℝ) := c * Real.exp (d + 5*z)
  have cont : Continuous f := by unfold f; fun_prop
  have pick : ∀ᶠ z : ℝ in 𝓝[>] 0, f z < 1 :=
    (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa [f] using hr : f 0 < 1))
  obtain ⟨z,hz,hzr⟩ := (eventually_mem_nhdsWithin.and pick).exists
  change 0 < z at hz
  let D := 1/z^3
  have hd : 0 < D := by unfold D; positivity
  have hD : Real.exp (-D) ≤ z^3 := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp D)) (by positivity))
    unfold D
    exact le_of_eq (by field_simp)
  let ε := z^2/(4*c)
  have he : 4*c*ε ≤ z^2 := by unfold ε; exact le_of_eq (by field_simp)
  let θ := z/D
  refine ⟨ε,by unfold ε; positivity,θ,by unfold θ; positivity,?_⟩
  intro κ hκ
  let K := z^2/(c*κ)
  have kn : 0 < K := by unfold K; positivity
  have lb : z^2 ≤ K*c*κ := by unfold K; exact le_of_eq (by field_simp)
  let ρ := min (1/2) (z/K)
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hr' : c * Real.exp (d+3*z+D*θ+K*ρ) < 1 := by
    have eq : D*θ = z := by unfold θ; field_simp
    have e : K*ρ ≤ z := by rw [mul_comm]; exact (le_div_iff₀ kn).mp (min_le_right _ _)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith : d+3*z+D*θ+K*ρ ≤ d+5*z)) hc.le) hzr
  refine ⟨ρ,hρ,?_⟩
  intro P bound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (KSApprox.tendsto_rate (4 * fifth (c * Real.exp (d+3*z+D*θ+K*ρ)) / κ^5)) ?_ ?_
  · filter_upwards [valid hc.le] with n hn
    rw [← avg_ind]
    exact le_trans (avg_const (V := Fin n × Fin n) (c/n) 0).symm.le
      (avg_mono hn.2.1 hn.2.2.le fun _ => (ind_bounds _).1)
  · filter_upwards [bound,valid hc.le] with n hb hn
    exact ord_union_at hc hn.1 hn.2.2 hz hD hd.le he hρ (min_le_left _ _) hκ lb kn.le hr' _ hb

#print axioms ord_union
end
end ULocal
