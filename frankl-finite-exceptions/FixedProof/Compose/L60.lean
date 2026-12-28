module

public import FixedProof.Compose.SlackAssemble
public import FixedProof.Compose.SlackLayers
public import FixedProof.Compose.GaussianPartner

@[expose] public section

open Finset
open scoped BigOperators Pointwise Classical

namespace Last

open Last.Comp Last.Sc

noncomputable def slackMajorantRate (r : ℕ) (a : ℝ) : ℝ :=
  ((2 : ℕ) : ℝ) * a * ((r : ℝ) - 1) ^ 2

noncomputable def slackPartnerScale (r : ℕ) (Q : ℝ) : ℝ :=
  √(((r : ℝ) - ((2 : ℕ) : ℝ)) / (r * (r - 1)) * Q)

noncomputable def slackLayerError (r m L : ℕ) (A S h ε U₄ G J C C₀ M₁ M₂ k a Q : ℝ) : ℝ :=
  let d := slackMajorantRate r a
  let s := 1 + ((2 : ℕ) : ℝ) * d * (slackPartnerScale r Q) ^ 2
  let q := d / (((r : ℝ) - 1) ^ 2 * s)
  let b := ((r : ℝ) - 1) * (√s)⁻¹
  let D := ((2 : ℕ) : ℝ) * a + k * (((2 : ℕ) : ℝ) * d + b * (((2 : ℕ) : ℝ) * q))
  C * ((r * cst r (((6 : ℕ) : ℝ) * A) + r * (((6 : ℕ) : ℝ) * A)) *
      (Rr S h √m + (√m + ((r - 1) * L : ℕ)) * ε)) / r +
    √√U₄ * √(D ^ 2 * (((2 : ℕ) : ℝ) * G + ((8 : ℕ) : ℝ) * (√√J * √G))) +
    ((40 : ℕ) : ℝ) * r * (((2 : ℕ) : ℝ) * C₀ + ((16 : ℕ) : ℝ)) * (S ^ 2 / m) *
      (((2 : ℕ) : ℝ) * (M₁ / √m) * √(m * Q) + ((8 : ℕ) : ℝ) * (M₂ / (√(m : ℝ)) ^ 2) * (m * Q))

set_option maxHeartbeats 1000000 in
/-- Proposition 60 with finite errors for the long-clip test. The Gaussian
majorant is used both in the composition and in the signed-slack estimate. -/
theorem proposition60 {r : ℕ} {A C₀ A₀ lo hi : ℝ}
    (hl : 0 < lo) (hlh : lo ≤ hi) :
    ∃ k C M₁ M₂ B₁ B₂ B₃ : ℝ, 0 < k ∧ 0 < C ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 ≤ B₃ ∧
    ∀ {a : ℝ}, lo ≤ a → a ≤ hi → ∀ {n m d K L t u : ℕ} {S h ε U₄ : ℝ} {c : Fin n → ℝ}
    (U : Long r n t u d m K L c S h A) (f : Test n m d K ((r - 1) * L) L)
    (h2t : 2 ≤ t)
    (hQ : 2 * slackMajorantRate r a * (slackPartnerScale r (normSq c / m)) ^ (2 : ℕ) ≤ 1)
    (g : ℝ → ℝ) (hA₀ : 0 ≤ A₀) (cap : ∀ x, g x ≤ A₀)
    (support : ∀ x, 2 < |x| → g x = 0)
    {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2)
    (hU : avg n m (fun σ => (f.cut σ : ℝ) ^ (4 : ℕ)) ≤ U₄)
    (hmom : ∀ i < r, dmean n m t u (fun _ _ => 1)
      (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ (16 : ℕ)) ≤ A * S ^ (16 : ℕ))
    (hε : dmean n m t u (fun H R => by classical
      exact if f.NoPartition r rep H R then 0 else 1) (fun _ => 1) ≤ ε)
    {h₀ η : ℝ} {F : Finset (Finset (Fin n))} (c₀ : Cut r n t u d m K h₀ η F)
    {p₁ : ℝ} {R : ℤ}
    (hn : NumO r (IU n m).card (OV n m).card ((r - 1) * L : ℕ) L K ((d : ℤ) - K) p₁ R)
    (hA : (((r - 1) * L : ℕ) : ℝ) ≤ m / (64 * r))
    (hC₀ : 0 ≤ C₀)
    (hM2 : avg n m (fun σ => |(f.cut σ : ℝ)| ^ (2 : ℕ)) ≤ C₀ * S ^ (2 : ℕ))
    (hM5 : avg n m (fun σ => |(f.cut σ : ℝ)| ^ (5 : ℕ)) ≤ C₀ * S ^ (5 : ℕ))
    (hUV : (IU n m).card ≤ 2 * (OV n m).card)
    {D εpart εrow β : ℝ}
    (hD1 : 1 ≤ D) (hDM : D ≤ (IU n m).card)
    (hD : E2 (IU n m) (OV n m) (fun w w' =>
      |(co f.onOrders K ((d : ℤ) - K) ((r - 1) * L : ℕ) L w w' : ℝ)| ^ (12 : ℕ)) ≤ D ^ (12 : ℕ))
    (ε0 : 0 ≤ εpart)
    (Good : Finset (Fin n) → Finset (Fin n) → Prop)
    (hrow : let X := XT (U := IU n m) (V := OV n m) f.onOrders K ((d : ℤ) - K) ((r - 1) * L : ℕ) L
            let Y := YT (U := IU n m) (V := OV n m) f.onOrders K ((d : ℤ) - K) ((r - 1) * L : ℕ) L
            E2 (IU n m) (OV n m) (fun w w' => ii (¬ Good (X w w') (Y w w'))) ≤ εrow)
    (hcross : let B := (((r - 1) * L : ℕ) : ℤ)
              let X := XT (U := IU n m) (V := OV n m) f.onOrders K ((d : ℤ) - K) B L
              let Y := YT (U := IU n m) (V := OV n m) f.onOrders K ((d : ℤ) - K) B L
              let T := co (U := IU n m) (V := OV n m) f.onOrders K ((d : ℤ) - K) B L
              ∀ (w : Od (IU n m)) (w' : Od (OV n m)), Good (X w w') (Y w w') →
                ∀ c c' : ℕ, c + c' = r - 3 → ∀ z : ℤ, |z| ≤ (c + 1) * B →
                  E2 (IU n m \ X w w') (OV n m \ Y w w')
                    (fun v v' => ii (Pre f.onOrders K ((d : ℤ) - K) c z v v' ∧
                      Suf f.onOrders K ((d : ℤ) - K) c' (-T w w' + 1 - z) v v')) ≤ εpart)
    {εj : ℤ → ℝ}
    (near : ∀ j, |j| ≤ (((r - 1) * L : ℕ) : ℤ) →
      Near (IU n m) (OV n m) r |j| K ((d : ℤ) - K) (εj j))
    (hβ : 0 < β)
    (hβ1 : ∀ j : ℤ, |j| ≤ (((r - 1) * L : ℕ) : ℤ) → 1 ≤ β * ((K : ℝ) + j))
    (hβ2 : ∀ j : ℤ, |j| ≤ (((r - 1) * L : ℕ) : ℤ) → 1 ≤ β * ((OV n m).card - ((d : ℝ) - K - j))),
      let I := IU n m
      let V := OV n m
      let B := (((r - 1) * L : ℕ) : ℤ)
      let e := (d : ℤ) - K
      let ds := fun x => c x / √m
      let Q := normSq c / m
      let X := XT (U := I) (V := V) f.onOrders K e B L
      let Y := YT (U := I) (V := V) f.onOrders K e B L
      let T := co (U := I) (V := V) f.onOrders K e B L
      let E := slackLayerError r m L A S h ε U₄
        (designationGap m A (A * h) 1 (fun _ => 0) c) (scoreEight m c) C C₀ M₁ M₂ k a Q
      E2 I V (fun w w' => gd ds g (X w w') (Y w w') *
        |(T w w' : ℝ) - FF r I V f.onOrders K e B L (X w w') (Y w w')|) ≤
        (A₀ * Real.exp (4 * slackMajorantRate r a)) *
          (-MM I V f.onOrders K e B L (gd ds fun x => Real.exp (-a * x ^ (2 : ℕ))) / k + E / k +
            2 * positiveSlackError r I.card B L R p₁ D εpart εrow +
            signedSlackError I V f.onOrders K e B L r D β p₁ B₁ B₂ B₃ (A / √m) Q εj) := by
  by_cases hr₃ : 3 ≤ r
  swap
  · refine ⟨1, 1, 0, 0, 0, 0, 0, zero_lt_one, zero_lt_one, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, ?_⟩
    intro a hla hah n m d K L t u S h ε U₄ c U
    exact (hr₃ U.frame.hr).elim
  let b := (r : ℝ) - 1
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr₃
  have r0 : (0 : ℝ) < r := by linarith
  have b0 : 0 < b := by dsimp [b]; linarith
  have b1 : 1 ≤ b := by dsimp [b]; linarith
  let q := b / (r : ℝ)
  have q0 : 0 < q := div_pos b0 r0
  let upper := 2 * hi * b ^ 2
  have hiU : hi ≤ upper := by
    have hi0 := hl.le.trans hlh
    have bb : 1 ≤ b ^ 2 := one_le_pow₀ b1
    dsimp [upper]
    nlinarith [mul_nonneg hi0 (sub_nonneg.mpr bb)]
  have loU := hlh.trans hiU
  obtain ⟨k, C, M₁, M₂, hk, hC, hM₁, hM₂, comp⟩ :=
    gaussian_slack_layers (A := A) (C₀ := C₀) (Qmax := max A 0) hr₃ (mul_pos hl q0)
      (mul_le_mul_of_nonneg_right loU q0.le) (le_max_right _ _) b0.le
  obtain ⟨B₁, B₂, B₃, hB₁, hB₂, hB₃, tame⟩ := gaussian_tame_uniform hl loU
  refine ⟨k, C, M₁, M₂, B₁, B₂, B₃, hk, hC, hM₁, hM₂, hB₁, hB₂, hB₃, ?_⟩
  intro a hla hah n m d K L t u S h ε U₄ c U f h2t hQ g hA₀ cap support
    rep hrep hrep2 hU hmom hε h₀ η F c₀ p₁ R hn hA hC₀ hM2 hM5 hUV D εpart εrow β
    hD1 hDM hD ε0 Good hrow hcross εj near hβ hβ1 hβ2
  have ha := hl.trans_le hla
  let Q := normSq c / m
  let a₁ := slackMajorantRate r a
  let s := 1 + 2 * a₁ * (Sc.sg r Q) ^ 2
  let a₂ := a₁ / (b ^ 2 * s)
  have a₁₀ : 0 < a₁ := by dsimp [a₁, slackMajorantRate]; positivity
  have s1 : 1 ≤ s := by dsimp [s]; linarith [mul_nonneg a₁₀.le (sq_nonneg (Sc.sg r Q))]
  let v := b * (√s)⁻¹
  have v0 : 0 ≤ v := by dsimp [v]; exact mul_nonneg b0.le (by positivity)
  have vb : v ≤ b := by
    have hs : 1 ≤ √s := by simpa using Real.sqrt_le_sqrt s1
    exact mul_le_of_le_one_right b0.le (inv_le_one_of_one_le₀ hs)
  have hq' : 2 * (2 * a * ((r : ℝ) - 1) ^ 2) * (Sc.sg r Q) ^ 2 ≤ 1 := by
    simpa only [Q, slackMajorantRate, slackPartnerScale, Sc.sg, Nat.cast_ofNat] using hQ
  have rates : a ≤ a₁ ∧ a ≤ a₂ := by
    simpa only [a₁, a₂, slackMajorantRate, Nat.cast_ofNat, s, b] using
      gaussian_partner_rate hr₃ ha.le hq'
  have a₁U : a₁ ≤ upper := by
    change 2 * a * b ^ 2 ≤ 2 * hi * b ^ 2
    gcongr
  have a₂U : a₂ ≤ upper := by
    have den : 1 ≤ b ^ 2 * s := by
      calc
        1 ≤ b ^ 2 := one_le_pow₀ b1
        _ ≤ b ^ 2 * s := le_mul_of_one_le_right (sq_nonneg _) s1
    exact (div_le_self a₁₀.le den).trans a₁U
  have mN : 0 < m := by have := U.frame.hm; have := U.frame.ht; omega
  have mr : (0 : ℝ) < m := by exact_mod_cast mN
  have AQ : Q ≤ max A 0 := by
    refine le_trans ((div_le_iff₀ mr).2 ?_) (le_max_left _ _)
    exact U.cq.trans (mul_le_mul_of_nonneg_left U.hSm (by linarith [U.A1]))
  have comp := comp (mul_le_mul_of_nonneg_right hla q0.le)
    (mul_le_mul_of_nonneg_right rates.1 q0.le) (mul_le_mul_of_nonneg_right rates.2 q0.le)
    (mul_le_mul_of_nonneg_right a₁U q0.le) (mul_le_mul_of_nonneg_right a₂U q0.le)
    v0 vb U f h2t AQ hrep hrep2 hU hmom hε c₀ hn.toNum hA hC₀ hM2 hM5
  obtain ⟨dg, d₂g, tame⟩ := tame (hla.trans rates.1) a₁U
  let I := IU n m
  let V := OV n m
  let B := (((r - 1) * L : ℕ) : ℤ)
  let e := (d : ℤ) - K
  let ds := fun x => c x / √m
  let ψ := fun x : ℝ => Real.exp (-a₁ * x ^ 2)
  let φ₂ := fun x : ℝ => Real.exp (-a * x ^ 2)
  let u := fun x => ψ x + (r - 1) * Pop (-(1 / ((r : ℝ) - 1))) (Sc.sg r Q) ψ x
  let E := slackLayerError r m L A S h ε U₄
    (designationGap m A (A * h) 1 (fun _ => 0) c) (scoreEight m c) C C₀ M₁ M₂ k a Q
  have P0 : 0 < √(m : ℝ) := Real.sqrt_pos.mpr mr
  have liftScalar (a' y : ℝ) : scalarGaussian r (a' * q) y = Real.exp (-a' * y ^ 2) := by
    have eq : -(a' * q) * ((r : ℝ) / ((r : ℝ) - 1)) = -a' := by
      change -(a' * (b / r)) * (r / b) = -a'
      field_simp [b0.ne', r0.ne']
    rw [scalarGaussian, eq]
  have rates_eq (a' : ℝ) : a' * q * ((r : ℝ) / ((r : ℝ) - 1)) = a' := by
    change a' * (b / r) * (r / b) = a'
    field_simp [b0.ne', r0.ne']
  have datum (y : ℝ) : u y = Real.exp (-a₁ * y ^ 2) + v * Real.exp (-a₂ * y ^ 2) := by
    dsimp [u, ψ]
    rw [gaussian_pop U.frame.hr a₁₀.le]
    change _ + b * ((√s)⁻¹ * _) = _ + (b * (√s)⁻¹) * _
    ring
  have mQ : (m : ℝ) * Q = normSq c := by dsimp [Q]; field_simp
  have comp' : (r : ℝ) * MM I V f.onOrders K e B L (gd ds fun x => φ₂ x - k * u x) ≤ r * E := by
    dsimp only at comp
    simp only [liftScalar, rates_eq] at comp
    have test_eq : (fun y => Real.exp (-a * y ^ 2) -
      k * (Real.exp (-a₁ * y ^ 2) + v * Real.exp (-a₂ * y ^ 2))) =
          (fun y => φ₂ y - k * u y) := by
      funext y
      rw [datum]
    rw [test_eq] at comp
    unfold E slackLayerError
    dsimp only
    rw [mQ, mul_add, mul_add, mul_div_cancel₀ _ r0.ne']
    simpa only [slackPartnerScale, Sc.sg, Nat.cast_ofNat, a₁, s, a₂, b, v] using comp
  have layer : MM I V f.onOrders K e B L (gd ds φ₂) -
      k * MM I V f.onOrders K e B L (gd ds u) ≤ E := by
    rw [MM_test_sub] at comp'
    exact le_of_mul_le_mul_left comp' r0
  have cI : ∑ x ∈ I, ds x = 0 := by
    change ∑ x ∈ I, c x / √(m : ℝ) = 0
    rw [← sum_div, show ∑ x ∈ I, c x = 0 from U.cen.1, zero_div]
  have cV : ∑ x ∈ V, ds x = 0 := by
    change ∑ x ∈ V, c x / √(m : ℝ) = 0
    rw [← sum_div, show ∑ x ∈ V, c x = 0 from U.cen.2, zero_div]
  have bd x : |ds x| ≤ A / √m := by
    change |c x / √(m : ℝ)| ≤ _
    rw [abs_div, abs_of_pos P0]
    gcongr
    exact U.cb x
  have en : ∑ x ∈ I, ds x ^ 2 + ∑ x ∈ V, ds x ^ 2 = Q := by
    change (∑ x ∈ I, (c x / √(m : ℝ)) ^ 2) + (∑ x ∈ Iᶜ, (c x / √(m : ℝ)) ^ 2) = _
    simp only [div_pow, ← sum_div, ← add_div, sum_add_sum_compl, Real.sq_sqrt mr.le]
    rfl
  have IV0 : 0 < I.card := by rw [card_IU (by have := c₀.hdm; omega)]; exact mN
  have A0 : 0 ≤ A / √(m : ℝ) := div_nonneg (by linarith [U.A1]) P0.le
  have hβ2' : ∀ j : ℤ, |j| ≤ B → 1 ≤ β * (V.card - (e - j)) := by
    intro j hj
    simpa only [e, Int.cast_sub, Int.cast_natCast] using hβ2 j hj
  exact compact_slack_rank_bound (f.onOrders_nest) hn hUV IV0
    hD1 hDM hD ε0 Good hrow hcross near cI cV A0 (fun x _ => bd x) (fun x _ => bd x) en
    hβ (fun j hj => hβ1 j hj) hβ2' a₁₀ g φ₂ hA₀ cap support hk tame layer

end Last
