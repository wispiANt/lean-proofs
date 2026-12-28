module

public import StarProof.Low.Cross

@[expose] public section

open Finset
namespace Low

theorem ch_mono {P Q : ℝ → ℝ} : ∀ {l : List ℝ}, l.IsChain (· ≤ ·) → (∀ x ∈ l, x < 1) →
    (∀ x ∈ l, 0 ≤ P x ∧ P x ≤ Q x) → ch P l ≤ ch Q l
  | [], _, _, _ => le_rfl
  | [θ], _, h1, h2 => Real.rpow_le_rpow (h2 θ (by simp)).1 (h2 θ (by simp)).2 (by linarith [h1 θ (by simp)])
  | θ :: θ' :: l, hc, h1, h2 => by
    obtain ⟨a, b⟩ := List.isChain_cons_cons.mp hc
    have p := h2 θ (by simp)
    refine mul_le_mul (Real.rpow_le_rpow p.1 p.2 (by linarith)) (ch_mono b (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      fun x hx => h2 x (List.mem_cons_of_mem _ hx)) ?_ (Real.rpow_nonneg (p.1.trans p.2) _)
    exact ch_nonneg _ fun x hx => (h2 x (List.mem_cons_of_mem _ hx)).1
where
  ch_nonneg {P : ℝ → ℝ} : ∀ l : List ℝ, (∀ x ∈ l, 0 ≤ P x) → 0 ≤ ch P l
  | [], _ => zero_le_one
  | [θ], h => Real.rpow_nonneg (h θ (by simp)) _
  | θ :: θ' :: l, h => mul_nonneg (Real.rpow_nonneg (h θ (by simp)) _)
      (ch_nonneg (θ' :: l) fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem ch_rpow {P : ℝ → ℝ} (hP : ∀ x, 0 < P x) (τ : ℝ) : ∀ l : List ℝ, ch (fun x => P x ^ τ) l = ch P l ^ τ
  | [] => (Real.one_rpow τ).symm
  | [θ] => by simp only [ch]; rw [← Real.rpow_mul (hP θ).le, ← Real.rpow_mul (hP θ).le, mul_comm]
  | θ :: θ' :: l => by
    simp only [ch]
    rw [ch_rpow hP τ (θ' :: l), Real.mul_rpow (Real.rpow_nonneg (hP θ).le _) (ch_pos hP _).le,
      ← Real.rpow_mul (hP θ).le, ← Real.rpow_mul (hP θ).le, mul_comm τ]

theorem ch_mul {P Q : ℝ → ℝ} (hP : ∀ x, 0 < P x) (hQ : ∀ x, 0 < Q x) :
    ∀ l : List ℝ, ch (fun x => P x * Q x) l = ch P l * ch Q l
  | [] => (one_mul 1).symm
  | [θ] => by simp only [ch]; rw [Real.mul_rpow (hP θ).le (hQ θ).le]
  | θ :: θ' :: l => by
    simp only [ch]
    rw [ch_mul hP hQ (θ' :: l), Real.mul_rpow (hP θ).le (hQ θ).le]; ring

/-- `A^σ B^τ + c ≤ (A + c)^σ (B + c)^τ` for `σ + τ = 1` -/
theorem interp {A B c σ τ : ℝ} (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (h : σ + τ = 1) :
    A^σ * B^τ + c ≤ (A+c)^σ * (B+c)^τ := by
  have h1 := Real.geom_mean_le_arith_mean2_weighted hσ hτ (div_nonneg hA.le (by linarith : 0 ≤ A+c))
    (div_nonneg hB.le (by linarith : 0 ≤ B+c)) h
  have h2 := Real.geom_mean_le_arith_mean2_weighted hσ hτ (div_nonneg hc.le (by linarith : 0 ≤ A+c))
    (div_nonneg hc.le (by linarith : 0 ≤ B+c)) h
  have p1 : 0 < (A+c)^σ := Real.rpow_pos_of_pos (by linarith) _
  have p2 : 0 < (B+c)^τ := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.div_rpow hA.le (by linarith), Real.div_rpow hB.le (by linarith), div_mul_div_comm] at h1
  rw [Real.div_rpow hc.le (by linarith), Real.div_rpow hc.le (by linarith), div_mul_div_comm,
    ← Real.rpow_add hc, h, Real.rpow_one] at h2
  have h3 : σ * (A/(A+c)) + τ * (B/(B+c)) + (σ * (c/(A+c)) + τ * (c/(B+c))) = 1 := by
    have : A + c ≠ 0 := by linarith
    have : B + c ≠ 0 := by linarith
    field_simp; linear_combination (A+c)*(B+c)*h
  have h4 := (add_le_add h1 h2).trans_eq h3
  rw [← add_div, div_le_one (mul_pos p1 p2)] at h4
  exact h4

/-- `A^τ + B^τ ≤ (A + B)^τ` for `τ ≥ 1` -/
theorem superadd {A B τ : ℝ} (hA : 0 < A) (hB : 0 < B) (hτ : 1 ≤ τ) : A^τ + B^τ ≤ (A+B)^τ := by
  have h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x^τ ≤ x := fun x h0 h1 => by
    simpa using Real.rpow_le_rpow_of_exponent_ge' h0 h1 zero_le_one hτ
  have hs : 0 < A + B := by linarith
  have h1 := h (A/(A+B)) (by positivity) ((div_le_one hs).mpr (by linarith))
  have h2 := h (B/(A+B)) (by positivity) ((div_le_one hs).mpr (by linarith))
  have h3 : A/(A+B) + B/(A+B) = 1 := by rw [← add_div, div_self hs.ne']
  rw [Real.div_rpow hA.le hs.le] at h1
  rw [Real.div_rpow hB.le hs.le] at h2
  have h4 := (add_le_add h1 h2).trans_eq h3
  rw [← add_div, div_le_one (Real.rpow_pos_of_pos hs _)] at h4
  exact h4

theorem two_points {lam w U1 U2 : ℝ} {K0 : ℕ} {ρ : ℝ → ℝ} {l : List ℝ} (hc : l.IsChain (· ≤ ·)) (hl : ∀ x ∈ l, x < 1)
    (hρ0 : ∀ x, 0 < ρ x) (hρ1 : ∀ x, ρ x ≤ 1) (hU1 : 0 < U1) (h12 : U1 < U2) (hw : w * U2 = K0)
    (h1 : ch (fun x => Real.exp (-(lam*U1)) + ρ x ^ K0) l < Real.exp (-U1))
    (h2 : ch (fun x => Real.exp (-(lam*U2)) + ρ x ^ K0) l < Real.exp (-U2))
    {U : ℝ} {K : ℕ} (hU : U1 ≤ U) (hK : K0 ≤ K) (hKU : w * U ≤ K) :
    ch (fun x => Real.exp (-(lam*U)) + ρ x ^ K) l < Real.exp (-U) := by
  have hpos : ∀ (V : ℝ) (k : ℕ) x, 0 < Real.exp (-(lam*V)) + ρ x ^ k := fun V k x =>
    add_pos (Real.exp_pos _) (pow_pos (hρ0 x) _)
  have hU2 : 0 < U2 := hU1.trans h12
  rcases le_total U U2 with h | h
  · -- interpolation
    set τ := (U - U1)/(U2 - U1) with hτ
    have hd : 0 < U2 - U1 := by linarith
    have t0 : 0 ≤ τ := div_nonneg (by linarith) hd.le
    have t1 : 0 ≤ 1 - τ := by rw [sub_nonneg, hτ, div_le_one hd]; linarith
    have eU : U = (1-τ)*U1 + τ*U2 := by rw [hτ]; field_simp; ring
    have h3 : ch (fun x => Real.exp (-(lam*U)) + ρ x ^ K) l ≤
        ch (fun x => (Real.exp (-(lam*U1)) + ρ x ^ K0)^(1-τ) * (Real.exp (-(lam*U2)) + ρ x ^ K0)^τ) l := by
      refine ch_mono hc hl fun x _ => ⟨(hpos _ _ x).le, ?_⟩
      have h4 := interp (Real.exp_pos (-(lam*U1))) (Real.exp_pos (-(lam*U2))) (pow_pos (hρ0 x) K0) t1 t0 (by ring)
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at h4
      refine le_trans (add_le_add (le_of_eq ?_) (pow_le_pow_of_le_one (hρ0 x).le (hρ1 x) hK)) h4
      congr 1; rw [eU]; ring
    rw [ch_mul (fun x => Real.rpow_pos_of_pos (hpos _ _ x) _) (fun x => Real.rpow_pos_of_pos (hpos _ _ x) _),
      ch_rpow (hpos U1 K0), ch_rpow (hpos U2 K0)] at h3
    refine h3.trans_lt ?_
    have p1 := ch_pos (hpos U1 K0) l
    have p2 := ch_pos (hpos U2 K0) l
    have e : Real.exp (-U) = Real.exp (-U1)^(1-τ) * Real.exp (-U2)^τ := by
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]; congr 1; rw [eU]; ring
    rw [e]
    rcases t0.eq_or_lt with h0 | h0
    · rw [← h0]; simpa using h1
    · exact mul_lt_mul' (Real.rpow_le_rpow p1.le h1.le t1) (Real.rpow_lt_rpow p2.le h2 h0)
        (Real.rpow_nonneg p2.le _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  · set τ := U / U2 with hτ
    have t1 : 1 ≤ τ := (one_le_div hU2).mpr h
    have eU : U = U2 * τ := by rw [hτ]; field_simp
    have h3 : ch (fun x => Real.exp (-(lam*U)) + ρ x ^ K) l ≤
        ch (fun x => (Real.exp (-(lam*U2)) + ρ x ^ K0)^τ) l := by
      refine ch_mono hc hl fun x _ => ⟨(hpos _ _ x).le, ?_⟩
      refine le_trans (add_le_add (le_of_eq ?_) ?_) (superadd (Real.exp_pos _) (pow_pos (hρ0 x) K0) t1)
      · rw [← Real.exp_mul]; congr 1; rw [eU]; ring
      · rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (hρ0 x).le]
        refine Real.rpow_le_rpow_of_exponent_ge (hρ0 x) (hρ1 x) ?_
        rw [← hw]; refine le_trans (le_of_eq ?_) hKU; rw [eU]; ring
    rw [ch_rpow (hpos U2 K0)] at h3
    refine h3.trans_lt ?_
    have e : Real.exp (-U) = Real.exp (-U2)^τ := by rw [← Real.exp_mul]; congr 1; rw [eU]; ring
    rw [e]
    exact Real.rpow_lt_rpow (ch_pos (hpos U2 K0) l).le h2 (by linarith)

/-- **lower bound for the event**, once the mesh has been checked -/
theorem event_lower {ι : Type*} [DecidableEq ι] {s : Finset ι} {z k : ℕ} {d : ι → ℕ} {g : ι → Finset ℕ → ℝ}
    (h : Adm s z k d g) (hk : 0 < k) {lam U p : ℝ} {E ρ : ℝ → ℝ} {θ : ℝ} {l : List ℝ}
    (hc : (θ :: l).IsChain (· ≤ ·)) (h0 : 0 < θ) (hl : ∀ x ∈ θ :: l, x < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : ((∑ i ∈ s, d i : ℕ):ℝ) ≤ p * ((z+k:ℕ):ℝ))
    (hρ0 : ∀ x, 0 < ρ x) (hE : ∀ x ∈ θ :: l, 1 ≤ E x ∧ 1 + p * (E x - 1) ≤ ρ x * E x ^ x)
    (hlt : ch (fun x => Real.exp (-(lam*U)) + ρ x ^ (z+1)) (θ :: l) < Real.exp (-U))
    (hU : Real.exp (-U) ≤ ZZ s z k d g) : Real.exp (-(lam*U)) ≤ PP s z k d g := by
  by_contra hn
  push Not at hn
  refine absurd (main_lower (P := fun x => Real.exp (-(lam*U)) + ρ x ^ (z+1))
    (fun x => add_pos (Real.exp_pos _) (pow_pos (hρ0 x) _)) h hc h0 hl fun x hx => ?_) (not_le.mpr (hlt.trans_le hU))
  obtain ⟨e1, e2⟩ := hE x hx
  have e0 : 0 < E x := by linarith
  have h1 : 0 < 1 + p * (E x - 1) := by have := mul_nonneg hp0 (sub_nonneg.mpr e1); linarith
  refine (i1_bound (L := Real.log (E x)) (B := Real.log (1 + p * (E x - 1))) (Real.log_nonneg e1) (hl x hx) h hk hp0 hp1 hp
    (by rw [Real.exp_log e0, Real.exp_log h1])).trans (add_le_add hn.le ?_)
  have e3 : Real.exp (-((z+1:ℕ) * (Real.log (E x) * x - Real.log (1 + p * (E x - 1))))) =
      ((1 + p * (E x - 1)) / E x ^ x)^(z+1) := by
    rw [show -(((z+1:ℕ):ℝ) * (Real.log (E x) * x - Real.log (1 + p * (E x - 1)))) =
      ((z+1:ℕ):ℝ) * (Real.log (1 + p * (E x - 1)) - Real.log (E x) * x) by ring, Real.exp_nat_mul, Real.exp_sub,
      Real.exp_log h1, ← Real.rpow_def_of_pos e0]
  rw [e3]
  have h2 : 0 < E x ^ x := Real.rpow_pos_of_pos e0 _
  exact pow_le_pow_left₀ (div_nonneg h1.le h2.le) ((div_le_iff₀ h2).mpr e2) _

end Low
