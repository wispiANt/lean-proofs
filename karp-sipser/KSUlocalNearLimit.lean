module
public import KSUlocalNearLabels
@[expose] public section
namespace ULocal
open Finset KSRandom KSAttachment Filter Topology
noncomputable section
variable {n k a : ℕ} {c d z D τ ρ κ ε : ℝ}

theorem near_union_at (hc : 0 < c) (hn : 0 < (n:ℝ)) (hp : c/n < 1)
    (hz : 0 < z) (hz' : z ≤ 1) (hD : Real.exp (-D) ≤ z^3) (hd : 0 ≤ D)
    (he : Real.exp z * c * ε ≤ z^2) (hρ : 0 < ρ) (hκ : 0 < κ)
    (hr : nearRate c d z D τ ρ κ < 1)
    (P : Finset (Fin n) → Finset (Fin n) → Board n → Prop)
    (fixed : ∀ S A, sizes n κ ε τ S A →
      mass (c/n) (P S A) ≤ mass (c/n) (fun s => rowsAndCols S A τ ρ (net s)) *
        Real.exp (S.card*d)) :
    mass (c/n) (fun s : Board n => ∃ S A, sizes n κ ε τ S A ∧ P S A s) ≤
      (2 * fifth (nearRate c d z D τ ρ κ) / κ^5) / n := by
  classical
  have hp0 := div_nonneg hc.le hn.le
  let J := Icc 1 n ×ˢ Icc 1 n
  let Q := fun x : ℕ × ℕ => fun s : Board n =>
    ∃ S A, (S.card = x.1 ∧ A.card = x.2) ∧ sizes n κ ε τ S A ∧ P S A s
  have upper (S : Finset (Fin n)) : S.card ≤ n :=
    (card_le_univ S).trans_eq (Fintype.card_fin n)
  refine (KSRect.union_bound hp0 hp.le J Q ?_).trans ?_
  · rintro s ⟨S,A,g,p⟩
    have kp : 0 < S.card := Nat.cast_pos.mp ((mul_pos hκ hn).trans_le g.2.1)
    exact ⟨(S.card,A.card),mem_product.mpr ⟨mem_Icc.mpr ⟨kp,upper _⟩,
      mem_Icc.mpr ⟨kp.trans_le g.2.2.2.1,upper _⟩⟩,S,A,⟨rfl,rfl⟩,g,p⟩
  let M := 2 * fifth (nearRate c d z D τ ρ κ) / κ^5
  have card : J.card = n*n := by simp [J,card_product,Nat.card_Icc]
  have eq : M/n = ∑ _x ∈ J, M/(n:ℝ)^3 := by
    rw [sum_const,card,nsmul_eq_mul,Nat.cast_mul]
    field_simp
  rw [eq]
  apply sum_le_sum
  rintro ⟨k,a⟩ hka
  obtain ⟨hk,ha⟩ := mem_product.mp hka
  let B := (univ : Finset (Fin n)).powersetCard k ×ˢ
    (univ : Finset (Fin n)).powersetCard a
  let F := fun (x : Finset (Fin n) × Finset (Fin n)) s =>
    sizes n κ ε τ x.1 x.2 ∧ P x.1 x.2 s
  refine (KSRect.union_bound hp0 hp.le B F ?_).trans ?_
  · rintro s ⟨S,A,⟨r,t⟩,g,p⟩
    exact ⟨(S,A),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,r⟩,
      mem_powersetCard.mpr ⟨subset_univ _,t⟩⟩,g,p⟩
  have bs : B.card = n.choose k * n.choose a := by
    simp [B,card_product,card_powersetCard]
  by_cases ex : ∃ x ∈ B, sizes n κ ε τ x.1 x.2
  swap
  · have zero : ∑ x ∈ B, mass (c/n) (F x) = 0 := by
      apply sum_eq_zero
      intro x hx
      have h : ¬sizes n κ ε τ x.1 x.2 := fun g => ex ⟨x,hx,g⟩
      simp [F,mass,h]
    rw [zero]
    have nn := fifth_lower (by unfold nearRate; positivity) hr 0
    have : 0 ≤ fifth (nearRate c d z D τ ρ κ) := by simpa using nn
    unfold M
    positivity
  obtain ⟨⟨S,A⟩,hx,g⟩ := ex
  have ek : S.card = k := (mem_powersetCard.mp (mem_product.mp hx).1).2
  have ea : A.card = a := (mem_powersetCard.mp (mem_product.mp hx).2).2
  subst k a
  obtain ⟨_,low,_,le,_,high⟩ := g
  refine le_trans ?_ (label_est hn hκ low (upper S) (upper A) le high hρ.le hc hz hr)
  rw [← Nat.cast_mul,← bs,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  rintro ⟨T,U⟩ htu
  have ht : T.card = S.card := (mem_powersetCard.mp (mem_product.mp htu).1).2
  have hu : U.card = A.card := (mem_powersetCard.mp (mem_product.mp htu).2).2
  by_cases good : sizes n κ ε τ T U
  swap
  · have zero : mass (c/n) (F (T,U)) = 0 := by simp [F,mass,good]
    rw [zero]
    unfold nearFront phi
    positivity
  have scale : Real.exp z * (c/n)*T.card ≤ z^2 := by
    have h := mul_le_mul_of_nonneg_left good.2.2.1
      (show 0 ≤ Real.exp z * (c/n) by positivity)
    exact h.trans ((le_of_eq (by field_simp : Real.exp z * (c/n)*(ε*n) =
      Real.exp z*c*ε)).trans he)
  refine (mass_mono hp0 hp.le (B := P T U) (fun s h => h.2)).trans ((fixed T U good).trans ?_)
  have uppermass := near_mass (τ:=τ) (ρ:=ρ) hp0 hp.le hz hz' hD hd scale
    good.2.2.2.1 good.2.2.2.2.1
  rw [← ht,← hu,← card_product]
  exact mul_le_mul_of_nonneg_right uppermass (Real.exp_pos _).le
theorem near_union {c d : ℝ} (hc : 0 < c) (hr : c^2 * Real.exp d < 1) :
    ∃ ε₀ > (0:ℝ), ∃ τ > (0:ℝ), ∀ κ > (0:ℝ), ∃ ρ > (0:ℝ),
    ∀ P : ∀ n, Finset (Fin n) → Finset (Fin n) → Board n → Prop,
    (∀ᶠ n : ℕ in atTop, ∀ S A, sizes n κ ε₀ τ S A →
      mass (c/n) (P n S A) ≤
        mass (c/n) (fun s => rowsAndCols S A τ ρ (net s)) * Real.exp (S.card*d)) →
    Tendsto (fun n : ℕ => mass (c/n) (fun s : Board n =>
      ∃ S A, sizes n κ ε₀ τ S A ∧ P n S A s)) atTop (𝓝 0) := by
  let f (z : ℝ) := c^2 * Real.exp (d + 10*z)
  have cont : Continuous f := by unfold f; fun_prop
  have pick : ∀ᶠ z : ℝ in 𝓝[>] 0, f z < 1 :=
    (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa [f] using hr : f 0 < 1))
  have small : ∀ᶠ z : ℝ in 𝓝[>] 0, z ≤ 1 :=
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,hz,hz',hzr⟩ := (eventually_mem_nhdsWithin.and (small.and pick)).exists
  change 0 < z at hz
  let D := 1/z^3
  have hd : 0 < D := by unfold D; positivity
  have hD : Real.exp (-D) ≤ z^3 := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp D)) (by positivity))
    unfold D
    exact le_of_eq (by field_simp)
  let ε := z^2/(Real.exp z*c)
  have he : Real.exp z * c * ε ≤ z^2 := by unfold ε; exact le_of_eq (by field_simp)
  have hL : 0 < levy c z := by unfold levy; positivity
  let τ := z/(D+levy c z)
  refine ⟨ε,by unfold ε; positivity,τ,by unfold τ; positivity,?_⟩
  intro κ hκ
  let ρ := κ*z
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hr' : nearRate c d z D τ ρ κ < 1 := by
    have eq : (D+levy c z)*τ = z := by unfold τ; field_simp
    have e : ρ/κ = z := by unfold ρ; field_simp
    unfold nearRate
    rw [show d+8*z+D*τ+(levy c z*τ+ρ/κ) = d+10*z by linarith]
    exact hzr
  refine ⟨ρ,hρ,?_⟩
  intro P bound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (KSApprox.tendsto_rate (2 * fifth (nearRate c d z D τ ρ κ) / κ^5)) ?_ ?_
  · filter_upwards [valid hc.le] with n hn
    rw [← avg_ind]
    exact le_trans (avg_const (V := Fin n × Fin n) (c/n) 0).symm.le
      (avg_mono hn.2.1 hn.2.2.le fun _ => (ind_bounds _).1)
  · filter_upwards [bound,valid hc.le] with n hb hn
    exact near_union_at hc hn.1 hn.2.2 hz hz' hD hd.le he hρ hκ hr' _ hb

#print axioms near_union
end
end ULocal
