module

public import Joined.Tree.BoundedTail

@[expose] public section

namespace WindowTree

private theorem compare_rank_powers {x y A p L : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hA : 0 ≤ A) (hp : 0 ≤ p) (hL : 0 < L) (hxy : x ≤ L*y) :
    A/y^p ≤ L^p * (A/x^p) := by
  rw [← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hx _)]
  have h := Real.rpow_le_rpow hx.le hxy hp
  rw [Real.mul_rpow hL.le hy.le] at h
  nlinarith only [mul_le_mul_of_nonneg_left h hA]

/-- The full scalar improvement p ↦ 5p/4 in §26.3(iv), with the
three ranks and the degree-one exponent from the recurrence. The
last term is the positive-tail contribution bounded at the new power. -/
theorem repartition_improve_power_uniform (d : ℕ → ℝ) (p A C F E : ℝ) (b : ℕ)
    (hp : 1 ≤ p) (hA : 0 ≤ A) (hC : 0 ≤ C) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hb : 0 < b) (hcoef : ((b : ℝ)⁻¹)^2 * (2 : ℝ)^(5*p/4 : ℝ) ≤ 1/2)
    (hd : ∀ k, 0 ≤ d k) (hpoly : ∀ k, d k ≤ A / ((k : ℝ)+1)^p)
    (hrec : ∀ k : ℕ, 5 ≤ k →
      d k ≤ C*(d (k-1)*d (k/2-1))^(5/8 : ℝ) +
        (b : ℝ)⁻¹ * Real.sqrt (d k*d (k/2)) +
        F*(d (k/(8*b)))^2 + E/((k : ℝ)+1)^(5*p/4 : ℝ)) :
    let v := 5*p/4
    let B := C*((2 : ℝ)^p*A*((3 : ℝ)^p*A))^(5/8 : ℝ) + F*((8*b : ℝ)^p*A)^2 + E
    let A' := 4*B+A*(5 : ℝ)^v
    0 ≤ A' ∧ ∀ k, d k ≤ A'/((k : ℝ)+1)^v := by
  let v := 5*p/4
  let L := (8*b : ℝ)
  let B := C*((2 : ℝ)^p*A*((3 : ℝ)^p*A))^(5/8 : ℝ) + F*(L^p*A)^2 + E
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBounds (k : ℕ) (hk : 5 ≤ k) :
      d k ≤ ((b : ℝ)⁻¹)^2*d (k/2) + 2*B/((k : ℝ)+1)^v := by
    let x := (k : ℝ)+1
    have hx : 1 ≤ x := by dsimp [x]; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    have hxpos : 0 < x := by linarith
    have hp' : 0 ≤ p := by linarith
    have h₁ : d (k-1) ≤ ((2 : ℝ)^p*A)/x^p := by
      refine (hpoly _).trans ?_
      rw [mul_div_assoc]
      apply compare_rank_powers hxpos (by positivity) hA hp' (by norm_num)
      dsimp [x]
      exact_mod_cast (show k+1 ≤ 2*((k-1)+1) by omega)
    have h₂ : d (k/2-1) ≤ ((3 : ℝ)^p*A)/x^p := by
      refine (hpoly _).trans ?_
      rw [mul_div_assoc]
      apply compare_rank_powers hxpos (by positivity) hA hp' (by norm_num)
      dsimp [x]
      exact_mod_cast (show k+1 ≤ 3*((k/2-1)+1) by omega)
    have h₃ : d (k/(8*b)) ≤ (L^p*A)/x^p := by
      refine (hpoly _).trans ?_
      rw [mul_div_assoc]
      apply compare_rank_powers hxpos (by positivity) hA hp' (by dsimp [L]; positivity)
      dsimp [x,L]
      have hNat : k+1 ≤ (8*b)*(k/(8*b)+1) := by
        have hmod := Nat.mod_lt k (show 0 < 8*b by positivity)
        have h := Nat.div_add_mod k (8*b)
        rw [Nat.mul_add, Nat.mul_one]
        omega
      exact_mod_cast hNat
    have hpair : (d (k-1)*d (k/2-1))^(5/8 : ℝ) ≤
        ((2 : ℝ)^p*A*((3 : ℝ)^p*A))^(5/8 : ℝ)/x^v := by
      refine (Real.rpow_le_rpow (mul_nonneg (hd _) (hd _)) (mul_le_mul h₁ h₂ (hd _) (by positivity))
        (by norm_num : (0 : ℝ) ≤ 5/8)).trans_eq ?_
      rw [div_mul_div_comm, Real.div_rpow (by positivity) (by positivity), ← sq, ← Real.rpow_mul_natCast hxpos.le]
      congr 1
      rw [← Real.rpow_mul hxpos.le]
      congr 1
      dsimp [v]
      ring
    have hsmall : (d (k/(8*b)))^2 ≤ (L^p*A)^2/x^v := by
      refine (pow_le_pow_left₀ (hd _) h₃ 2).trans ?_
      rw [div_pow, ← Real.rpow_mul_natCast hxpos.le]
      apply div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos hxpos v)
      exact Real.rpow_le_rpow_of_exponent_le hx (by dsimp [v]; linarith)
    have hraw := hrec k hk
    change d k ≤ _ + _ + _ + E/x^v at hraw
    have hcombined : d k ≤ B/x^v + (b : ℝ)⁻¹*Real.sqrt (d k*d (k/2)) := by
      dsimp [B]
      rw [add_div, add_div, mul_div_assoc, mul_div_assoc]
      linarith only [hraw, mul_le_mul_of_nonneg_left hpair hC,
        mul_le_mul_of_nonneg_left hsmall hF]
    have habs := absorb_repartition_term (hd k) (hd (k/2)) hb' hcombined
    rw [← mul_div_assoc] at habs
    exact habs
  let A' := 4*B + A*(5 : ℝ)^v
  have hA' : 0 ≤ A' := by dsimp [A']; positivity
  refine ⟨hA',?_⟩
  have hbudget : 2*(2*B) ≤ A' := by
    dsimp [A']
    linarith only [show 0 ≤ A*(5 : ℝ)^v by positivity]
  exact bounded_tail_bootstrap d v (((b : ℝ)⁻¹)^2) (2*B) A' hv (sq_nonneg _) hA' hcoef
    hbudget 5 (by decide) (by
      intro k hk
      have hx : (1 : ℝ) ≤ (k : ℝ)+1 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
      have hx' : (k : ℝ)+1 ≤ 5 := by exact_mod_cast (show k+1 ≤ 5 by omega)
      have h₁ := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (k : ℝ)+1) hx' hv
      have hd' := (hpoly k).trans (div_le_self hA (Real.one_le_rpow hx (by linarith)))
      refine hd'.trans ?_
      apply (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) v)).mpr
      dsimp [A']
      linarith only [mul_le_mul_of_nonneg_left h₁ hA, hB]) hBounds

/-- Package the uniform improvement as an existential bound. -/
theorem repartition_improve_power (d : ℕ → ℝ) (p A C F E : ℝ) (b : ℕ)
    (hp : 1 ≤ p) (hA : 0 ≤ A) (hC : 0 ≤ C) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hb : 0 < b) (hcoef : ((b : ℝ)⁻¹)^2 * (2 : ℝ)^(5*p/4 : ℝ) ≤ 1/2)
    (hd : ∀ k, 0 ≤ d k) (hpoly : ∀ k, d k ≤ A / ((k : ℝ)+1)^p)
    (hrec : ∀ k : ℕ, 5 ≤ k →
      d k ≤ C*(d (k-1)*d (k/2-1))^(5/8 : ℝ) +
        (b : ℝ)⁻¹ * Real.sqrt (d k*d (k/2)) +
        F*(d (k/(8*b)))^2 + E/((k : ℝ)+1)^(5*p/4 : ℝ)) :
    ∃ A' : ℝ, 0 ≤ A' ∧ ∀ k, d k ≤ A'/((k : ℝ)+1)^(5*p/4 : ℝ) := by
  have h := repartition_improve_power_uniform d p A C F E b hp hA hC hF hE hb hcoef hd hpoly hrec
  exact ⟨_,h.1,h.2⟩

end WindowTree

namespace WindowTree

private theorem positive_tail_polynomial (rate v : ℝ) (hrate : 0 < rate) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, Real.exp (-rate*k) ≤ D/((k : ℝ)+1)^v := by
  let j := ⌈v⌉₊
  let D := (j.factorial : ℝ) * Real.exp rate / rate^j
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro k
  let x := (k : ℝ)+1
  have hx : 1 ≤ x := by dsimp [x]; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hx' : 0 < x := by linarith
  have hj : v ≤ j := Nat.le_ceil v
  refine le_trans ?_ (div_le_div_of_nonneg_left (by dsimp [D]; positivity)
    (Real.rpow_pos_of_pos hx' v) (Real.rpow_le_rpow_of_exponent_le hx hj))
  rw [Real.rpow_natCast]
  apply (le_div_iff₀ (pow_pos hx' _)).mpr
  have hfac : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have h := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (x := rate*x) (by positivity) j)
  have he := mul_le_mul_of_nonneg_right h (Real.exp_pos (-rate*k)).le
  rw [mul_pow, mul_assoc, mul_right_comm (Real.exp (rate*x)) _, ← Real.exp_add,
    show rate*x + -rate*(k : ℝ) = rate by dsimp [x]; ring] at he
  dsimp [D]
  apply (le_div_iff₀ (pow_pos hrate _)).mpr
  nlinarith only [he]

private theorem exists_real_lt_pow {a : ℝ} (ha : 1 < a) (x : ℝ) : ∃ n : ℕ, x < a^n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (x/(a-1))
  refine ⟨n,?_⟩
  have hh := (div_lt_iff₀ (sub_pos.mpr ha)).mp hn
  have hpow := one_add_mul_le_pow (show (-2 : ℝ) ≤ a-1 by linarith) n
  rw [show (1 : ℝ)+(a-1) = a by ring] at hpow
  linarith only [hh,hpow]

/-- Iterate the bounded-width repartition recurrence to obtain every
polynomial power. At each round the number of descendants is a fixed
power of two chosen for that round's improved exponent. -/
theorem repartition_all_powers (d : ℕ → ℝ) (A C : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hd : ∀ k, 0 ≤ d k) (hpoly : ∀ k, d k ≤ A / ((k : ℝ)+1))
    (hrec : ∀ a : ℕ, ∃ F rate : ℝ, 0 ≤ F ∧ 0 < rate ∧
      ∀ k : ℕ, 5 ≤ k →
        let b : ℕ := 2^a
        d k ≤ C*(d (k-1)*d (k/2-1))^(5/8 : ℝ) +
          (b : ℝ)⁻¹ * Real.sqrt (d k*d (k/2)) +
          F*(d (k/(8*b)))^2 + F*Real.exp (-rate*k)) :
    ∀ p : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ k, d k ≤ B/((k : ℝ)+1)^p := by
  have hIter (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ k, d k ≤ B/((k : ℝ)+1)^((5/4 : ℝ)^n) := by
    induction n with
    | zero => exact ⟨A,hA,by simpa only [pow_zero, Real.rpow_one] using hpoly⟩
    | succ n ih =>
      obtain ⟨B,hB,hpoly'⟩ := ih
      let p := (5/4 : ℝ)^n
      have hp : 1 ≤ p := one_le_pow₀ (by norm_num)
      obtain ⟨a,ha⟩ := exists_real_lt_pow (show (1 : ℝ) < 2 by norm_num) (2*(2 : ℝ)^(5*p/4 : ℝ))
      let b : ℕ := 2^a
      have hb : 0 < b := by dsimp [b]; positivity
      have hbR : (0 : ℝ) < b := by exact_mod_cast hb
      have hab : (2 : ℝ)*2^(5*p/4 : ℝ) ≤ b := by
        dsimp [b]
        exact le_of_lt (by exact_mod_cast ha)
      have hcoef : ((b : ℝ)⁻¹)^2*(2 : ℝ)^(5*p/4 : ℝ) ≤ 1/2 := by
        rw [inv_pow, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        rw [mul_comm _ (2 : ℝ), one_mul]
        exact hab.trans (by
          have h : (1 : ℝ) ≤ b := by exact_mod_cast hb
          nlinarith only [mul_le_mul_of_nonneg_right h hbR.le])
      obtain ⟨F,rate,hF,hrate,hr⟩ := hrec a
      obtain ⟨E,hE,he⟩ := positive_tail_polynomial rate (5*p/4) hrate
      obtain ⟨D,hD,hout⟩ := repartition_improve_power d p B C F (F*E) b hp hB hC hF
        (mul_nonneg hF hE) hb hcoef hd hpoly' (fun k hk => by
          have h := hr k hk
          have he' := mul_le_mul_of_nonneg_left (he k) hF
          rw [← mul_div_assoc] at he'
          linarith only [h,he'])
      refine ⟨D,hD,?_⟩
      rw [pow_succ, show (5/4 : ℝ)^n*(5/4) = 5*p/4 by dsimp [p]; ring]
      exact hout
  intro p
  obtain ⟨n,hn⟩ := exists_real_lt_pow (show (1 : ℝ) < 5/4 by norm_num) p
  obtain ⟨B,hB,h⟩ := hIter n
  refine ⟨B,hB,fun k => (h k).trans ?_⟩
  have hx : (1 : ℝ) ≤ (k : ℝ)+1 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg _]
  exact div_le_div_of_nonneg_left hB (Real.rpow_pos_of_pos (by positivity) p)
    (Real.rpow_le_rpow_of_exponent_le hx hn.le)

end WindowTree
