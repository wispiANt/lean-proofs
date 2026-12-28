module

public import FixedProof.Scores.ExN

@[expose] public section

/-! # Lemma 45 for shifted feasible families -/

open Finset
open scoped BigOperators Classical

namespace Last

variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- the numbers of a family -/
theorem Cut.nums (c : Cut r n t u d m K h η F) (hη : 5 * r ^ 2 * η ≤ 1) {L : ℕ} (hL : 1 ≤ L) (hLm : 12 * r ^ 3 * L ≤ m) {D δ ρ : ℝ} (hD1 : 1 ≤ D)
    (hD : avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)| ^ 12) ≤ D ^ 12) (hQ : normSq (cvec r m d K L F) ≤ D ^ 2) (hρ : 0 < ρ) (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 100)
    (hh : h ≤ δ) (d1 : D * Real.log m ≤ δ * √m) (d2 : L * D * Real.log m ≤ δ * m)
    (h0 : avg n m (fun σ => ((cutoff r m d K L F σ : ℝ) - lin (cvec r m d K L F) (chain m d σ K)) ^ 2) ≤ δ * D ^ 2)
    (hT : avg n m (fun σ => min |(cutoff r m d K L F σ : ℝ) - partnerMean r m d K L F (atCut r m d K L F σ)| 1) ≤ δ) :
    Nums (IU n m) (OV n m) (famT n m (BL r L) L F) r (BL r L) L K ((d : ℤ) - K) (RR r L) (cvec r m d K L F) D δ ρ := by
  have hn : NumO r (IU n m).card (OV n m).card (BL r L) L K ((d : ℤ) - K) (p1 r) (RR r L) := (c.numO hη hL hLm).1
  have hUV := (c.numO hη hL hLm).2
  have hmn : m ≤ n := by have := c.hdm; omega
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast c.hr
  have r0 : (0 : ℝ) < r := by linarith
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLm' : 12 * (r : ℝ) ^ 3 * L ≤ m := by exact_mod_cast hLm
  have r9 : (9 : ℝ) * r ≤ r ^ 3 := by nlinarith [mul_le_mul r3 r3 (by norm_num) (by linarith)]
  have r3L : (r : ℝ) ^ 3 ≤ r ^ 3 * L := le_mul_of_one_le_right (by positivity) L1
  have m2 : (300 : ℝ) ≤ m := by linarith
  have m0 : (0 : ℝ) < m := by linarith
  have m1 : 1 < m := by exact_mod_cast (by linarith : (1 : ℝ) < m)
  have η1 : η ≤ 1 / 100 := by nlinarith [c.hη, c.hh.trans_le c.hhη]
  have hN := c.hN
  have Nm : (0.99 : ℝ) * m ≤ (n - m : ℕ) := by rw [Nat.cast_sub hmn]; nlinarith
  have N1 : 1 < n - m := by exact_mod_cast (by linarith : (1 : ℝ) < (n - m : ℕ))
  have cU : (IU n m).card = m := card_IU hmn
  have cV : (OV n m).card = n - m := card_OV hmn
  have hB : (0 : ℤ) ≤ BL r L := hn.LB.1
  have r1 : 1 ≤ r := by have := c.hr; omega
  have BLr : ((BL r L : ℤ) : ℝ) = (r - 1) * L := by unfold BL; push_cast [Nat.cast_sub r1]; ring
  have B1 : (1 : ℤ) ≤ BL r L := by
    have : (1 : ℝ) ≤ (BL r L : ℤ) := by rw [BLr]; nlinarith
    exact_mod_cast this
  have nest : Nest (OV n m) (BL r L) L (famT n m (BL r L) L F) := famT_nest c.shifted hB (by positivity)
  have pc : Centred m (cvec r m d K L F) := proj_centred (by omega) (by omega)
  have sub : ∀ I : Finset (Fin n), ∑ x ∈ I, cvec r m d K L F x ^ 2 ≤ D ^ 2 := fun I =>
    (sum_le_sum_of_subset_of_nonneg (subset_univ I) fun _ _ _ => sq_nonneg _).trans hQ
  have U0 : 0 < (IU n m).card := by rw [cU]; omega
  have mom := c.bridge hη hL hLm fun T _ _ _ _ => |(T : ℝ)| ^ 12
  rw [mom] at hD
  have g1 : avg n m (fun σ => min |(cutoff r m d K L F σ : ℝ) - partnerMean r m d K L F (atCut r m d K L F σ)| 1) = _ :=
    c.bridge hη hL hLm fun T X Y _ _ => min |(T : ℝ) - FF r (IU n m) (OV n m) (famT n m (BL r L) L F) K ((d : ℤ) - K) (BL r L) L X Y| 1
  have g2 : avg n m (fun σ => ((cutoff r m d K L F σ : ℝ) - lin (cvec r m d K L F) (chain m d σ K)) ^ 2) = _ :=
    (congrArg (avg n m) (funext fun σ => by rw [lin_parts (m := m) (cvec r m d K L F)])).trans (c.bridge hη hL hLm fun T _ _ X Y => ((T : ℝ) - zs (cvec r m d K L F) X Y) ^ 2)
  rw [g1] at hT
  rw [g2] at h0
  have l1 : 1 ≤ Real.log m := by rw [Real.le_log_iff_exp_le m0]; linarith [Real.exp_one_lt_d9]
  have Lδ : (L : ℝ) ≤ δ * m := by
    refine le_trans ?_ d2
    have : 1 ≤ D * Real.log m := one_le_mul_of_one_le_of_one_le hD1 l1
    calc (L : ℝ) ≤ L * (D * Real.log m) := le_mul_of_one_le_right (by positivity) this
      _ = _ := by ring
  have cb : ((BL r L : ℤ) : ℝ) ≤ r * L := by rw [BLr]; linarith
  have B0 : (0 : ℝ) ≤ (BL r L : ℤ) := Int.cast_nonneg hB
  have rL3 : 9 * ((r : ℝ) * L) ≤ r ^ 3 * L := by have := mul_le_mul_of_nonneg_right r9 (by linarith : (0 : ℝ) ≤ L); linarith
  have hBm : 2 * ((BL r L : ℤ) : ℝ) ≤ m := by linarith
  -- the linear coefficients
  obtain ⟨ρ', -, -, -, -, -, t1, t2⟩ := c.row_shares hη
  have rh : (r : ℝ) * h ≤ 1 / 100 := (mul_le_mul_of_nonneg_left c.hhη r0.le).trans c.hη
  have h4 : 4 * (r : ℝ) * h ≤ 1 := by linarith
  have θa : ∀ {M : ℝ}, 0.99 * m ≤ M → 4 * (r : ℝ) * h + 4 * ((BL r L : ℤ) : ℝ) / M ≤ 14 * r * δ := by
    intro M hM
    have rδ : 0 ≤ (r : ℝ) * δ := by positivity
    have a1 : 4 * ((BL r L : ℤ) : ℝ) / M ≤ 5 * (r * δ) := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : (r : ℝ) * L ≤ r * (δ * m) := mul_le_mul_of_nonneg_left Lδ r0.le
      have h2 : (r * δ) * (0.99 * m) ≤ (r * δ) * M := mul_le_mul_of_nonneg_left hM rδ
      have : 0 ≤ (r * δ) * m := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4 * (r : ℝ))
    linarith
  have b1 := hn.k2
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have cm := hn.cmp U0 (by rw [cV]; omega)
  have cb1 := cm.b1
  have cb2 := cm.b2
  rw [cU] at cb1
  rw [cV] at cb2
  have hp := hn.hp
  have pm : 0 ≤ p1 r * (m : ℝ) := by positivity
  have pN : 0 ≤ p1 r * ((n - m : ℕ) : ℝ) := by positivity
  have N0 : (0 : ℝ) < (n - m : ℕ) := by linarith
  have dK : (d : ℝ) - K = (((d : ℤ) - K : ℤ) : ℝ) := by push_cast; ring
  rw [dK] at t2
  have e0 : (0 : ℝ) ≤ (((d : ℤ) - K : ℤ) : ℝ) := by rw [← dK]; have : (K : ℝ) ≤ d := by exact_mod_cast c.hKd
                                                    linarith
  have θ1 := (th_num r3 h4 B0 K0 m0 (by push_cast at cb1; linarith) t1).1.trans (θa (by linarith))
  have θ2 := (th_num r3 h4 B0 e0 N0 (by linarith) t2).2.trans (θa Nm)
  exact
    { H := ⟨nest, hn, hUV, U0, hD1, hD, ⟨pc.1, pc.2, sub _, sub _⟩, hn.siz U0 hUV, B1⟩
      m2 := by rw [cU]; exact m2
      mr := by rw [cU]; linarith
      mN := by rw [cU, cV]; exact Nm
      δ0 := δ0
      δ1 := δ1
      hρ := hρ
      hB := by exact_mod_cast cb
      hBm := by rw [cU]; exact hBm
      d1 := by rw [cU]; exact d1
      d2 := by rw [cU]; exact_mod_cast d2
      hW := h0
      hT := hT
      θ1 := by rw [cU]; exact θ1
      θ2 := by rw [cV]; exact θ2 }

/-- **Lemma 45** with explicit constants -/
theorem Cut.lemma45_explicit (c : Cut r n t u d m K h η F) (hη : 5 * r ^ 2 * η ≤ 1) {L : ℕ} (hL : 1 ≤ L) (hLm : 12 * r ^ 3 * L ≤ m) {D δ ρ : ℝ} (hD1 : 1 ≤ D)
    (hD : avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)| ^ 12) ≤ D ^ 12) (hQ : normSq (cvec r m d K L F) ≤ D ^ 2) (hρ : 0 < ρ) (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 100)
    (hh : h ≤ δ) (d1 : D * Real.log m ≤ δ * √m) (d2 : L * D * Real.log m ≤ δ * m)
    (h0 : avg n m (fun σ => ((cutoff r m d K L F σ : ℝ) - lin (cvec r m d K L F) (chain m d σ K)) ^ 2) ≤ δ * D ^ 2)
    (hT : avg n m (fun σ => min |(cutoff r m d K L F σ : ℝ) - partnerMean r m d K L F (atCut r m d K L F σ)| 1) ≤ δ) :
    ∑ x, Sc.dz (cvec r m d K L F x) ≤ (576 * r * e45 r δ ρ + 192 * δ) * D ^ 2 := by
  have N := c.nums hη hL hLm hD1 hD hQ hρ δ0 δ1 hh d1 d2 h0 hT
  have hmn : m ≤ n := by have := c.hdm; omega
  have cU : (IU n m).card = m := card_IU hmn
  obtain ⟨-, -, -, -, -, k3, k3', -, -, k2', -, -⟩ := N.ints
  obtain ⟨T1, g1, g2, gt, E1⟩ := N.inside
  obtain ⟨T2, g3, g4, gt', E2'⟩ := N.outside
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast c.hr
  have m2 := N.m2
  have mr := N.mr
  have mN := N.mN
  have k2 : ((IU n m).card : ℝ) / (16 * r) ≤ ks r (IU n m).card := (floor_bounds (by linarith) (by linarith)).2.1
  have l1 : 1 ≤ Real.log (IU n m).card := by rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have hd := N.H.hc
  have d1' := N.d1
  set M : ℝ := ((IU n m).card : ℝ)
  have ρe : 0 ≤ e45 r δ ρ := by unfold e45; positivity
  have big : 32 * D ^ 2 ≤ 0.99 * M ∧ D ^ 2 ≤ δ * (0.99 * M) := by
    have D0 : 0 ≤ D := by linarith
    have : D ≤ δ * √M := (le_mul_of_one_le_right D0 l1).trans d1'
    have := pow_le_pow_left₀ D0 this 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at this
    have h1 : δ ^ 2 * M ≤ δ * (1 / 100 * M) := by rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right δ1 (by linarith)) δ0.le
    have h2 : δ * M ≤ 1 / 100 * M := mul_le_mul_of_nonneg_right δ1 (by linarith)
    have h3 : 0 ≤ δ * M := by positivity
    constructor <;> linarith
  have oUi : Function.Injective fun x : Fin (IU n m).card => ((oU hmn x : Fin n)) := fun _ _ q => (oU hmn).injective (Subtype.ext q)
  have oVi : Function.Injective fun x : Fin (OV n m).card => ((oV hmn x : Fin n)) := fun _ _ q => (oV hmn).injective (Subtype.ext q)
  have ds1 := at_dis g1 g2 gt
  have ds2 := at_dis g3 g4 gt'
  have S1 := side45 (r := r) (m := m) (I := IU n m) (.inl rfl) k3 (i := fun s => (oU hmn (at' _ _ 0 g1 s) : Fin n)) (j := fun s => (oU hmn (at' _ _ T1 g2 s) : Fin n))
    (fun s => (oU hmn _).2) (fun s => (oU hmn _).2) (fun a b q => ds1.ii (oUi q)) (fun a b q => ds1.jj (oUi q)) (fun a b q => ds1.ij a b (oUi q)) (δ := δ) r3 hD1 hd.cU hd.qU
    (by linarith [big.1]) (by refine big.2.trans (mul_le_mul_of_nonneg_left (by linarith) δ0.le)) k2 ρe
    (E1.trans (le_of_eq (avg_E2 hmn _ _ fun σ => rfl).symm))
  have S2 := side45 (r := r) (m := m) (I := OV n m) (.inr rfl) k3' (i := fun s => (oV hmn (at' _ _ 0 g3 s) : Fin n)) (j := fun s => (oV hmn (at' _ _ T2 g4 s) : Fin n))
    (fun s => (oV hmn _).2) (fun s => (oV hmn _).2) (fun a b q => ds2.ii (oVi q)) (fun a b q => ds2.jj (oVi q)) (fun a b q => ds2.ij a b (oVi q)) (δ := δ) r3 hD1 hd.cV hd.qV
    (by linarith [big.1]) (by refine big.2.trans (mul_le_mul_of_nonneg_left mN δ0.le)) k2' ρe
    (E2'.trans (le_of_eq (avg_E2 hmn _ _ fun σ => rfl).symm))
  have : ∑ x, Sc.dz (cvec r m d K L F x) = ∑ x ∈ IU n m, Sc.dz (cvec r m d K L F x) + ∑ x ∈ OV n m, Sc.dz (cvec r m d K L F x) := (sum_add_sum_compl _ _).symm
  rw [this]; linarith

/-- **Lemma 45.** If `T - F(X_T)` is small in probability, the scores are close to the integers in square mean. `D` bounds the twelfth moment of the cutoff and `‖c⁰‖`. -/
theorem lemma45 {r : ℕ} (hr : 3 ≤ r) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F →
    5 * r ^ 2 * η ≤ 1 → ∀ {L : ℕ}, 1 ≤ L → 12 * r ^ 3 * L ≤ m → ∀ {D : ℝ}, 1 ≤ D →
    avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)| ^ 12) ≤ D ^ 12 → normSq (cvec r m d K L F) ≤ D ^ 2 →
    h ≤ δ → D * Real.log m ≤ δ * √m → L * D * Real.log m ≤ δ * m →
    avg n m (fun σ => ((cutoff r m d K L F σ : ℝ) - lin (cvec r m d K L F) (chain m d σ K)) ^ 2) ≤ δ * D ^ 2 →
    avg n m (fun σ => min |(cutoff r m d K L F σ : ℝ) - partnerMean r m d K L F (atCut r m d K L F σ)| 1) ≤ δ →
    ∑ x, Sc.dz (cvec r m d K L F x) ≤ ε * D ^ 2 := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  -- first `ρ`, then `δ`
  set ρ : ℝ := √(8 * (576 * r) / ε) with hρ
  have ρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have ρ2 : 576 * r * (4 / ρ ^ 2) = ε / 2 := by rw [hρ, Real.sq_sqrt (by positivity)]; field_simp; ring
  have lim : Filter.Tendsto (fun δ : ℝ => 576 * r * (28 * δ + 2 ^ 9 * (r : ℝ) ^ 2 * √δ + 2 ^ 24 * (r : ℝ) ^ 6 * δ + 2 ^ 22 * (ρ + 1) * (r : ℝ) ^ 5 * δ) + 192 * δ) (nhds 0) (nhds 0) := by
    have : Continuous (fun δ : ℝ => 576 * r * (28 * δ + 2 ^ 9 * (r : ℝ) ^ 2 * √δ + 2 ^ 24 * (r : ℝ) ^ 6 * δ + 2 ^ 22 * (ρ + 1) * (r : ℝ) ^ 5 * δ) + 192 * δ) := by fun_prop
    have h := this.tendsto 0
    simpa using h
  have ev := (lim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).eventually (gt_mem_nhds (by positivity : 0 < ε / 2))
  obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := ((ev.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 100))).and self_mem_nhdsWithin).exists
  refine ⟨δ, h3, fun c hη L hL hLm D hD1 hD hQ hh d1 d2 h0 hT => ?_⟩
  refine (c.lemma45_explicit hη hL hLm hD1 hD hQ ρ0 h3 h2.2 hh d1 d2 h0 hT).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg D))
  unfold e45
  linarith

end Last
