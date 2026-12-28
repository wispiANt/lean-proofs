module

public import FixedProof.GaussianSlackAtZero
public import FixedProof.Proposition60CentralSlack
public import FixedProof.SlackErrorBudget
public import FixedProof.SlackLayerBudget
public import FixedProof.ZeroTiltNumerics

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

open Last.Sc

set_option maxHeartbeats 1400000 in
/-- Assemble the three finite Proposition 60 errors and the Gaussian
rank-zero replacement on a small normalized scale at the actual cut. -/
theorem proposition60_errors_at_cut {r : ℕ} {A C₀ : ℝ}
    (hr : 3 ≤ r) (A1 : 1 ≤ A) (C00 : 0 ≤ C₀) :
    ∃ k H Cₑ z₀ : ℝ, 0 < k ∧ 0 < H ∧ 0 < Cₑ ∧ 0 < z₀ ∧ z₀ ≤ 1 ∧
    ∀ {n m d K L t u : ℕ} {S h η z εpart εrow U₄ : ℝ} {F : Finset (Finset (Fin n))} {c : Fin n → ℝ}
    (cut : Cut r n t u d m K h η F)
    (U : Long r n t u d m K L c S h A) (f : Test n m d K ((r - 1) * L) L)
    (ht : 2 ≤ t) {rep : Finset ℕ} (repS : rep ⊆ range r) (rep2 : rep.card = 2)
    (U0 : 0 ≤ U₄) (hU : avg n m (fun σ => (f.cut σ : ℝ) ^ 4) ≤ U₄) (Umax : U₄ ≤ (A * S) ^ 4)
    (hmom : ∀ i < r, dmean n m t u (fun _ _ => 1)
      (fun σ => (f.rowCut (repN t u rep i) σ : ℝ) ^ 16) ≤ A * S ^ 16)
    (exc : dmean n m t u (fun H R => if f.NoPartition r rep H R then 0 else 1)
      (fun _ => 1) ≤ εpart)
    (num : NumO r (IU n m).card (OV n m).card ((r - 1) * L : ℕ) L K ((d : ℤ) - K) (1 / (4 * r))
      (2 * (r : ℤ) * ((r - 1) * L : ℕ) + r + 3))
    (fit : (((r - 1) * L : ℕ) : ℝ) ≤ m / (64 * r))
    (m2 : avg n m (fun σ => |(f.cut σ : ℝ)| ^ 2) ≤ C₀ * S ^ 2)
    (m5 : avg n m (fun σ => |(f.cut σ : ℝ)| ^ 5) ≤ C₀ * S ^ 5)
    {D : ℝ} (D1 : 1 ≤ D)
    (sc : h * S ^ 2 ≤ 1) (smallH : h ≤ 1 / 1000) (smallEta : 2 * (r : ℝ) * η ≤ 1 / 8)
    (bigM : (1000 : ℝ) ≤ m) (smallClip : (1000 : ℝ) * (((r - 1) * L : ℕ) : ℝ) ≤ m)
    (zpos : 0 ≤ z) (zsmall : z ≤ z₀)
    (hs : h * S ≤ z) (sp : S / √(m : ℝ) ≤ z) (ip : 2 / √(m : ℝ) ≤ z)
    (hD : h * D ≤ z) (DP : D / √(m : ℝ) ≤ z)
    (ep0 : 0 ≤ εpart) (er0 : 0 ≤ εrow)
    (ep : εpart ≤ z / (m : ℝ) ^ 2) (eps : √εpart ≤ z / (m : ℝ))
    (er : εrow ≤ z / (m : ℝ))
    (Good : Finset (Fin n) → Finset (Fin n) → Prop) ,
      let I := IU n m
      let O := OV n m
      let B := (r - 1) * L
      let e := (d : ℤ) - K
      let X := XT (U := I) (V := O) f.onOrders K e B L
      let Y := YT (U := I) (V := O) f.onOrders K e B L
      let T := co (U := I) (V := O) f.onOrders K e B L
      E2 I O (fun w v => |(T w v : ℝ)| ^ 12) ≤ D ^ 12 →
      E2 I O (fun w v => ii (¬ Good (X w v) (Y w v))) ≤ εrow →
      (∀ (w : Od I) (v : Od O), Good (X w v) (Y w v) →
        ∀ b b' : ℕ, b + b' = r - 3 → ∀ j : ℤ, |j| ≤ (b + 1) * B →
          E2 (I \ X w v) (O \ Y w v)
            (fun u u' => ii (Pre f.onOrders K e b j u u' ∧
              Suf f.onOrders K e b' (-T w v + 1 - j) u u')) ≤ εpart) →
      E2 I O (fun w v => if |lin c (X w v ∪ Y w v) / √(m : ℝ)| ≤ 1 then
        |(T w v : ℝ) - FF r I O f.onOrders K e B L (X w v) (Y w v)| else 0) ≤
        H * (-(curvedCutMeans cut f c).2 / k + Cₑ * z) := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  let p := 1 / (4 * (r : ℝ))
  have p0 : 0 < p := by dsimp [p]; positivity
  let W := 1000 * A + (1 + 1024 * ((2 : ℝ) + ((16 : ℕ).factorial : ℝ)) * Real.exp 4) * A
  have W1 : 1 ≤ W := by
    have a := mul_nonneg (show 0 ≤ 1 + 1024 * ((2 : ℝ) + ((16 : ℕ).factorial : ℝ)) * Real.exp 4 by positivity)
      (show 0 ≤ A by linarith)
    dsimp only [W]
    linarith only [A1, a]
  have W0 : 0 ≤ W := by linarith
  obtain ⟨k, C, M₁, M₂, B₁, B₂, B₃, k0, C0, M10, M20, B10, B20, B30, comp⟩ :=
    proposition60_central_slack_at_cut (A := A) hr C00
  obtain ⟨K₁, K₂, K10, K20, rankzero⟩ := gaussian_slack_mean_at_zero hr
  let L₀ := 24 * (r : ℝ) + k * (48 * r * ((r : ℝ) - 1) ^ 2 + 48 * r * ((r : ℝ) - 1))
  let L₁ := 6 * |C * ((r : ℝ) * Comp.cst r (6 * A) + r * (6 * A)) / r| +
    24 * L₀ * W ^ 3 + 40 * (r : ℝ) * (2 * C₀ + 16) * (2 * M₁ + 8 * M₂)
  let L₂ := 40 * (r : ℝ) * (2 * C₀ + 16) * (2 * K₁ + 8 * K₂)
  let V := 4 * (r : ℝ) + 4
  let L₃ := 2 ^ 23 * (r : ℝ) ^ 4 / p ^ 6 + 96 * (r : ℝ) ^ 2 * V * (1 + 2 * V) / p ^ 4 + V ^ 2 + r * V
  let L₄ := 128 * (r : ℝ) * (4 * r) * (5 * B₁ + 10 * B₂) +
    2048 * r / p ^ 4 + 3072 * r * (2 * B₁ * √(4 * r)) / p ^ 2 +
    ((r : ℝ) - 1) * (3 * (32 * ((68 * B₂ + 8 * B₃) * A + 12 * (B₁ + B₂)) +
      64 * 12 * (B₁ + B₂)))
  let H := Real.exp (96 * (r : ℝ) * ((r : ℝ) - 1) ^ 2)
  let Cₑ := 1 + ((L₁ + L₂) / k + L₄) * W + 2 * L₃
  let z₀ := min 1 (1 / (1 + W + 48 * r * ((r : ℝ) - 1) ^ 2 * W ^ 2))
  have A0 : 0 < A := by linarith
  have rminus : 0 ≤ (r : ℝ) - 1 := by linarith
  have Cₑ0 : 0 < Cₑ := by dsimp [Cₑ, L₁, L₂, L₃, L₄, L₀, V]; positivity
  refine ⟨k, H, Cₑ, z₀, k0, Real.exp_pos _, Cₑ0, lt_min one_pos (by positivity),
    min_le_left _ _, ?_⟩
  intro n m d K L t u S h η z εpart εrow U₄ F c cut U f ht rep repS rep2 U0 hU Umax hmom exc num
    fit m2 m5 D D1 sc smallH smallEta bigM smallClip zpos zsmall hs sp ip hD DP ep0 er0 ep eps er Good
    I O B e X Y T mD hrow hcross
  let P := √(m : ℝ)
  let Q := normSq c / m
  let a := 2 * lam r n m
  have z1 : z ≤ 1 := zsmall.trans (min_le_left _ _)
  have P0 : 0 < P := cut.P0
  have P1 : 1 ≤ P := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ m by exact_mod_cast cut.m0)
  have P2 : P ^ 2 = (m : ℝ) := Real.sq_sqrt cut.m0'.le
  have h0 := cut.hh.le
  have S0 : 0 ≤ S := by linarith only [U.hS]
  have q0 : 0 ≤ Q := by dsimp [Q]; unfold normSq; positivity
  have a0 : 0 < a := by dsimp [a]; linarith only [cut.lam_pos]
  have a12 : a ≤ 12 * (r : ℝ) := by dsimp [a]; linarith only [cut.lam_le]
  have cq : normSq c ≤ A * S ^ 2 := U.cq
  have AW : A ≤ W := by
    dsimp only [W]
    have K0 : (0 : ℝ) ≤ 1024 * ((2 : ℝ) + ((16 : ℕ).factorial : ℝ)) * Real.exp 4 := by positivity
    nlinarith only [mul_nonneg K0 A0.le, A0]
  have nw : normSq c ≤ (W * S) ^ 2 := by
    have p := pow_le_pow_left₀ A0.le AW 2
    nlinarith only [cq, mul_le_mul_of_nonneg_right p (sq_nonneg S),
      mul_nonneg (mul_nonneg A0.le (sub_nonneg.mpr A1)) (sq_nonneg S)]
  have qs : √Q ≤ W * z := by
    dsimp only [Q]
    rw [Real.sqrt_div (show 0 ≤ normSq c by unfold normSq; positivity)]
    refine ((div_le_div_of_nonneg_right ((Real.sqrt_le_left (by positivity)).mpr nw) P0.le)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left sp W0
  have zbound := (le_div_iff₀ (show 0 < 1 + W + 48 * r * ((r : ℝ) - 1) ^ 2 * W ^ 2 by positivity)).mp
    (zsmall.trans (min_le_right _ _))
  have Wz : W * z ≤ 1 := by
    have a := mul_nonneg (show 0 ≤ 48 * (r : ℝ) * ((r : ℝ) - 1) ^ 2 * W ^ 2 by positivity) zpos
    nlinarith only [a, zbound, zpos]
  have hQ : 2 * slackMajorantRate r a * (slackPartnerScale r Q) ^ 2 ≤ 1 := by
    have frac : ((r : ℝ) - 2) / (r * ((r : ℝ) - 1)) ≤ 1 := by
      have rsub : (0 : ℝ) < r - 1 := by linarith only [r3]
      apply (div_le_one (mul_pos r0 rsub)).mpr
      nlinarith only [r3, sq_nonneg ((r : ℝ) - 1)]
    have frac0 : 0 ≤ ((r : ℝ) - 2) / (r * ((r : ℝ) - 1)) :=
      div_nonneg (by linarith) (by positivity)
    have qW : Q ≤ W ^ 2 * z := by
      have t := (Real.sqrt_le_left (show 0 ≤ W * z by positivity)).mp qs
      nlinarith only [t, mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zpos z1) (sq_nonneg W)]
    unfold slackMajorantRate slackPartnerScale
    norm_num
    rw [Real.sq_sqrt (by positivity)]
    have axis := mul_le_of_le_one_left q0 frac
    have scale := mul_le_mul a12 (axis.trans qW) (by positivity)
      (show 0 ≤ 12 * (r : ℝ) by positivity)
    have le := mul_le_mul_of_nonneg_left scale (show 0 ≤ 4 * ((r : ℝ) - 1) ^ 2 by positivity)
    nlinarith only [le, zbound, mul_nonneg W0 zpos, zpos]
  have Dm : D ≤ (I.card : ℝ) := by
    rw [card_IU cut.mn]
    have d := (div_le_iff₀ P0).mp (DP.trans z1)
    rw [one_mul] at d
    exact d.trans (by rw [← P2]; nlinarith only [sq_nonneg (P - 1), P1])
  have hv : (m : ℝ) ≤ 2 * (n - m : ℕ) := by
    rw [cut.N_cast]
    have v := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - η by linarith only [cut.η1]) cut.m0'.le
    linarith only [v, cut.hN]
  have hv' : m ≤ 2 * (n - m) := by exact_mod_cast hv
  obtain ⟨b0, near, b1, b2⟩ := cut.composition_near_at_cut smallH smallEta bigM fit smallClip
  have main := comp cut U f ht repS rep2 hU hmom exc num fit m2 m5 D1 Dm ep0 Good
    hQ hv' mD hrow hcross near b0 b1 b2
  have label := rankzero cut U.frame f num.toNum fit U.hS C00 m2 m5 U.cen
  have qnorm : (m : ℝ) * Q = normSq c := by dsimp [Q]; field_simp [cut.m0'.ne']
  have qadj := slack_rank_replacement_budget P0 S0 q0 K10 K20
    (W := 40 * (r : ℝ) * (2 * C₀ + 16)) (by positivity) (show 0 ≤ W * z by positivity) Wz
    (sp.trans (le_mul_of_one_le_left zpos W1)) qs
  rw [P2, qnorm] at qadj
  change |MM I O f.onOrders K e B L (gd (fun x => c x / P) (fun y => Real.exp (-a * y ^ 2))) -
    (curvedCutMeans cut f c).2| ≤ 40 * (r : ℝ) * (2 * C₀ + 16) * (S ^ 2 / m) *
      (2 * (K₁ / P) * √(normSq c) + 8 * (K₂ / P ^ 2) * normSq c) at label
  rw [P2] at label
  -- Allow all normalized terms the common factor W in the final budget.
  have bw : (B : ℝ) ≤ m := fit.trans (div_le_self cut.m0'.le (by linarith))
  have bLn : L ≤ B := by
    change L ≤ (r - 1) * L
    simpa only [one_mul] using Nat.mul_le_mul_right L (show 1 ≤ r - 1 by omega)
  have bL : (L : ℝ) ≤ B := Nat.cast_le.mpr bLn
  let R : ℤ := 2 * (r : ℤ) * (B : ℤ) + r + 3
  have rpos : 0 ≤ R := by dsimp [R]; positivity
  have Rm : (R : ℝ) ≤ V * m := by
    have rm : (R : ℝ) = 2 * (r : ℝ) * B + r + 3 := by dsimp [R]; push_cast; rfl
    rw [rm]
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast cut.m0
    have q := mul_le_mul_of_nonneg_left bw (show 0 ≤ 2 * (r : ℝ) by positivity)
    have s := mul_le_mul_of_nonneg_left m1 (show 0 ≤ (r : ℝ) + 3 by positivity)
    dsimp [V]
    nlinarith only [q, s, mul_nonneg r0.le cut.m0'.le, cut.m0'.le]
  have bV : (B : ℝ) ≤ V * m := bw.trans (le_mul_of_one_le_left cut.m0'.le (by dsimp [V]; linarith))
  have pos := positive_slack_scale_bound (r := r) (m := m) (B := (B : ℤ)) (L := (L : ℤ))
    (W := V) cut.m0 p0 (by linarith only [D1])
    (by dsimp [V]; positivity) zpos z1 (by positivity) (by positivity)
    rpos (by simpa only [Int.cast_natCast] using bV)
    (by simpa only [Int.cast_natCast] using bL.trans bV) Rm DP ep0 er0 ep eps er
  have Icard : I.card = m := card_IU cut.mn
  have I0 : 0 < I.card := by rw [Icard]; exact cut.m0
  have zs : 0 ≤ W * z := by positivity
  have zw : z ≤ W * z := le_mul_of_one_le_left zpos W1
  have sgn := signed_slack_scale_bound f.onOrders_nest num.toNum D1 mD I0 p0 h0 A0.le q0 B10 B20 B30
    zs Wz qs (by rw [Icard]; exact DP.trans zw) (hD.trans zw)
  rw [Icard] at sgn
  have pad : (P + (B : ℝ)) * εpart ≤ W * z := by
    have Pm : P ≤ (m : ℝ) := by rw [← P2]; nlinarith only [P1, sq_nonneg (P - 1)]
    have t := mul_le_mul (add_le_add Pm bw) ep ep0 (by positivity : 0 ≤ (m : ℝ) + m)
    have w : ((m : ℝ) + m) * (z / (m : ℝ) ^ 2) ≤ z := by
      have d : 2 / (m : ℝ) ≤ 1 := (div_le_one cut.m0').mpr (by linarith only [bigM])
      rw [show ((m : ℝ) + m) * (z / (m : ℝ) ^ 2) = z * (2 / (m : ℝ)) by field_simp <;> ring]
      exact mul_le_of_le_one_right zpos d
    exact t.trans (w.trans zw)
  obtain ⟨W', eW, g0, gmax, j0, jmax⟩ := zero_tilt_score_errors A1 S0 h0 cut.m0 zs cq sc (sp.trans zw)
  change W' = W at eW
  subst W'
  have Umax' : U₄ ≤ (W * S) ^ 4 := Umax.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right AW S0) 4)
  have lay := slack_layer_scale_bound (A := A) hr cut.m0 W1 S0 h0 ep0 zs Wz C0.le C00 M10 M20 k0.le
    a0 a12 q0 U0 Umax' g0 gmax j0 jmax sc (hs.trans zw) (sp.trans zw) (ip.trans zw) qs pad
  have Cnew : (L₁ + L₂) / k * (W * z) + 2 * L₃ * z + L₄ * (W * z) ≤ Cₑ * z := by
    dsimp [Cₑ]
    nlinarith only [zpos]
  let G := gd (fun x => c x / P) (fun y => Real.exp (-a * y ^ 2))
  let M := MM I O f.onOrders K e B L G
  let E := slackLayerError r m L A S h εpart U₄ (designationGap m A (A * h) 1 (fun _ => 0) c)
    (scoreEight m c) C C₀ M₁ M₂ k a Q
  let posError := 2 * positiveSlackError r I.card B L R p D εpart εrow
  let signedError := signedSlackError I O f.onOrders K e B L r D (4 * (r : ℝ) / m) p B₁ B₂ B₃ (A / P) Q
    (rankDensityError m h)
  let error := posError + signedError
  let slack := E2 I O (fun w v => if |lin c (X w v ∪ Y w v) / P| ≤ 1 then
    |(T w v : ℝ) - FF r I O f.onOrders K e B L (X w v) (Y w v)| else 0)
  change slack ≤ Real.exp (4 * slackMajorantRate r a) * (-M / k + E / k + posError + signedError) at main
  rw [add_assoc (-M / k + E / k) posError signedError] at main
  change slack ≤ Real.exp (4 * slackMajorantRate r a) * (-M / k + E / k + error) at main
  have Pos : 2 * positiveSlackError r I.card B L R p D εpart εrow ≤ 2 * (L₃ * z) := by
    rw [Icard]
    exact mul_le_mul_of_nonneg_left pos (by norm_num)
  have err := add_le_add Pos sgn
  have lab : (curvedCutMeans cut f c).2 - M ≤ L₂ * (W * z) := by
    calc
      _ = -(M - (curvedCutMeans cut f c).2) := by ring
      _ ≤ |M - (curvedCutMeans cut f c).2| := neg_le_abs _
      _ ≤ _ := label.trans qadj
  have lay' : E ≤ L₁ * (W * z) := lay
  have e' : -M + E ≤ -(curvedCutMeans cut f c).2 + (L₁ + L₂) * (W * z) := by
    linarith only [lab, lay']
  have bound' : -M / k + E / k + error ≤ -(curvedCutMeans cut f c).2 / k + Cₑ * z := by
    have e'' := div_le_div_of_nonneg_right e' k0.le
    change error ≤ 2 * (L₃ * z) + L₄ * (W * z) at err
    simp only [add_div] at e''
    nlinarith only [e'', err, Cnew, show (L₁ + L₂) * (W * z) / k = (L₁ + L₂) / k * (W * z) by ring]
  have fac : Real.exp (4 * slackMajorantRate r a) ≤ H := by
    apply Real.exp_le_exp.mpr
    dsimp [H, slackMajorantRate]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right a12 (sq_nonneg ((r : ℝ) - 1))]
  have slack0 : 0 ≤ slack := by
    apply E2_nonneg
    intro w v
    split_ifs <;> positivity
  have rhs0 : 0 ≤ -(curvedCutMeans cut f c).2 / k + Cₑ * z := by
    by_contra! contra
    have neg := mul_neg_of_pos_of_neg (Real.exp_pos (4 * slackMajorantRate r a)) (lt_of_le_of_lt bound' contra)
    linarith only [slack0, main, neg]
  exact main.trans ((mul_le_mul_of_nonneg_left bound' (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right fac rhs0))

end Last
