module

public import FixedProof.Step.Move

@[expose] public section

/-! Proposition 36, one small slab: the start at the new width. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

namespace Cut

theorem inv_m_le (c : Cut r n t u d m K h η F) : 1 / (m : ℝ) ≤ HH h m ^ 2 := by
  have := pow_le_pow_left₀ (by have := c.P0; positivity) c.P_le_HH 2
  rwa [div_pow, one_pow, Real.sq_sqrt c.m0'.le] at this

/-- the index of the new width -/
theorem pure_shift (c : Cut r n t u d m K h η F) {i l : ℕ} (hi : 2 * ((r * i : ℕ) : ℝ) ≤ m) :
    r * i ≤ m ∧ m - r * i + r * l = t + r * (K - i + l) ∧ ((K - i + l : ℕ) : ℝ) = K - (((r * i : ℕ) : ℝ) - (r * l : ℕ)) / r := by
  have r3 := c.r3; have m0 := c.m0'; have hh := c.hh; have η1 := c.η1
  have r0 : (0 : ℝ) < r := by linarith
  have rη : r * h ≤ 1 / 100 := (mul_le_mul_of_nonneg_left c.hhη r0.le).trans c.hη
  have t1 : (t : ℝ) ≤ m / 50 := by
    calc (t : ℝ) ≤ (1 + η) * (r * h) * m := c.t_le
      _ ≤ (1 + 1) * (1 / 100) * m := by gcongr; linarith
      _ = _ := by ring
  have h1 : ((r * i : ℕ) : ℝ) ≤ (r * K : ℕ) := by have := c.hmr; push_cast at *; linarith
  have h2 : r * i ≤ r * K := by exact_mod_cast h1
  have h3 : i ≤ K := Nat.le_of_mul_le_mul_left h2 (by have := c.hr; omega)
  have hm := c.hm
  refine ⟨by omega, ?_, ?_⟩
  · obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le' h3
    rw [Nat.add_sub_cancel, hm]; rw [mul_add, mul_add]; omega
  · push_cast [Nat.cast_sub h3]; field_simp; ring

/-- dropping the smaller slab and fewer than `r` labels of the other -/
theorem drop_small (hr : 0 < r) {a b : ℕ} {κ S : ℝ} (hmin : (a : ℝ) ≤ κ * S ^ 2 ∨ (b : ℝ) ≤ κ * S ^ 2) (hrS : (r : ℝ) ≤ κ * S ^ 2) :
    ∃ i l : ℕ, (r * i = 0 ∨ r * l = 0) ∧ r * i ≤ a ∧ r * l ≤ b ∧ ((a - r * i : ℕ) : ℝ) ≤ κ * S ^ 2 ∧ ((b - r * l : ℕ) : ℝ) ≤ κ * S ^ 2 := by
  have h1 : ∀ x : ℕ, r * (x / r) ≤ x ∧ x - r * (x / r) ≤ r := fun x => by
    have := Nat.div_add_mod x r; have := Nat.mod_lt x hr; omega
  have h0 : (0 : ℝ) ≤ κ * S ^ 2 := le_trans (by positivity) hrS
  rcases hmin with h | h
  · refine ⟨0, b / r, .inl (by simp), by simp, (h1 b).1, by simpa using h, le_trans (by exact_mod_cast (h1 b).2) hrS⟩
  · refine ⟨a / r, 0, .inr (by simp), (h1 a).1, by simp, le_trans (by exact_mod_cast (h1 a).2) hrS, by simpa using h⟩

set_option maxHeartbeats 1600000 in
/-- Proposition 36 for large `S`, (ii) and (iii): if one slab has at most `κ S²` labels, then some `p'_y`, `y ≤ S / 4`, is small at a new width. -/
theorem big_case (c : Cut r n t u d m K h η F) (hs : 1000000 * r * η ≤ 1) {S A a b : ℕ} {C₁ e κ δ : ℝ} (hS : 16 ≤ S) (hA : 1 ≤ A) (hC : 1 ≤ C₁)
    (δ0 : 0 < δ) (ha : a ≤ m) (hb : m + b ≤ n) (hab : (a : ℝ) + b ≤ C₁ * (S : ℝ) ^ 2)
    (hmin : (a : ℝ) ≤ κ * (S : ℝ) ^ 2 ∨ (b : ℝ) ≤ κ * (S : ℝ) ^ 2) (hrS : (r : ℝ) ≤ κ * (S : ℝ) ^ 2)
    (hSH : (S : ℝ) * HH h m * (1000 * C₁ * A) ≤ 1) (hAC : 64 * C₁ ≤ δ * (A : ℝ) ^ 2)
    (bad : ∀ j : ℤ, |j| ≤ (A * S : ℕ) → ∀ θ : ℝ, 0 < θ →
      pr n d (fun X => (X ∩ inside n m).card = rank K j ∧ Bad r m K a b F θ X) ≤ weight n d m K * (e * (S : ℝ) ^ 2 / θ ^ 2))
    (move : ∀ m' K' : ℕ, m' = t + r * K' → |(m' : ℝ) - m| ≤ C₁ * (S : ℝ) ^ 2 → ∃ η', Cut r n t u d m' K' h η' F ∧ 1000000 * r * η' ≤ 1 ∧
      weight n d m K ≤ 48 * Real.exp (2000 * r ^ 2) * weight n d m' K' ∧ HH h m' ≤ 2 * HH h m)
    (he : 3 * A * (1024 * e + 32768 * Real.exp (2000 * r ^ 2) * κ) * (768 * Real.exp (2000 * r ^ 2) ^ 2) < δ) :
    ∃ m' K' y : ℕ, m' = t + r * K' ∧ |(m' : ℝ) - m| ≤ C₁ * (S : ℝ) ^ 2 ∧ 4 * y ≤ S ∧ acc m' d F (K' + y) ≤ δ := by
  classical
  have r3 := c.r3; have m0 := c.m0'; have H0 := c.HH0; have W0 := c.W0; have hmn := c.mn; have hh := c.hh
  have S1 : (16 : ℝ) ≤ S := by exact_mod_cast hS
  have A1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (2000 * (r : ℝ) ^ 2) := ⟨_, rfl⟩
  have E1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  rw [← hE] at he move
  obtain ⟨x, hx⟩ : ∃ x, x = (S : ℝ) * HH h m := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  rw [← hx] at hSH
  have x1 : x * C₁ ≤ 1 / 1000 := by nlinarith [mul_pos x0 (by linarith : 0 < C₁)]
  have x2 : x * A ≤ 1 / 1000 := by nlinarith [mul_pos x0 (by linarith : (0 : ℝ) < A)]
  have x3 : x ≤ 1 / 1000 := by nlinarith
  have Cm : 1000 * (C₁ * (S : ℝ) ^ 2) ≤ m := by
    have h1 : C₁ * (S : ℝ) ^ 2 * (1 / m) ≤ C₁ * (S : ℝ) ^ 2 * HH h m ^ 2 := by gcongr; exact c.inv_m_le
    have h2 : C₁ * (S : ℝ) ^ 2 * HH h m ^ 2 = x * C₁ * x := by rw [hx]; ring
    rw [h2, mul_one_div, div_le_iff₀ m0] at h1
    have h3 : x * C₁ * x ≤ 1 / 1000 * 1 := by gcongr; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 m0.le
    linarith
  obtain ⟨i, l, il, ia, lb, q1, q2⟩ := drop_small (by have := c.hr; omega) hmin hrS
  have ia' : ((r * i : ℕ) : ℝ) ≤ a := by exact_mod_cast ia
  have lb' : ((r * l : ℕ) : ℝ) ≤ b := by exact_mod_cast lb
  have a0 : (0 : ℝ) ≤ a := by positivity
  have b0 : (0 : ℝ) ≤ b := by positivity
  obtain ⟨p1, p2, p3⟩ := c.pure_shift (i := i) (l := l) (by linarith)
  obtain ⟨a', ha'⟩ : ∃ a', a' = r * i := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = r * l := ⟨_, rfl⟩
  rw [← ha'] at il ia q1 p1 p2 p3 ia'; rw [← hb'] at il lb q2 p2 p3 lb'
  obtain ⟨m', hm'⟩ : ∃ m', m' = m - a' + b' := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K', K' = K - i + l := ⟨_, rfl⟩
  rw [← hm', ← hK'] at p2; rw [← hK'] at p3
  have a0' : (0 : ℝ) ≤ a' := by positivity
  have b0' : (0 : ℝ) ≤ b' := by positivity
  have dm : |(m' : ℝ) - m| ≤ C₁ * (S : ℝ) ^ 2 := by
    have : (m' : ℝ) - m = b' - a' := by rw [hm']; push_cast [Nat.cast_sub p1]; ring
    rw [this, abs_le]; constructor <;> linarith
  obtain ⟨η', c', hs', w', H'⟩ := move m' K' p2 dm
  by_contra hno
  push Not at hno
  have hacc : ∀ y : ℕ, 4 * y ≤ S → δ < acc m' d F (K' + y) := fun y hy => hno m' K' y p2 dm hy
  obtain ⟨Y, hY⟩ : ∃ Y, Y = S / 8 := ⟨_, rfl⟩
  have Y1 : (S : ℝ) ≤ 16 * Y := by exact_mod_cast (by omega : S ≤ 16 * Y)
  have Y2 : (S : ℝ) ≤ 8 * (Y + 1) := by exact_mod_cast (by omega : S ≤ 8 * (Y + 1))
  have Y3 : 8 * (Y : ℝ) ≤ S := by exact_mod_cast (by omega : 8 * Y ≤ S)
  have Y0 : (0 : ℝ) < Y := by linarith
  have H0' := c'.HH0; have m0' := c'.m0'
  have SH' : (S : ℝ) * HH h m' ≤ 2 * x := by rw [hx]; nlinarith
  have MH : ((A * S : ℕ) : ℝ) * HH h m ≤ 1 := by push_cast; rw [mul_assoc, ← hx]; linarith
  have h_H' := c'.h_le_HH
  obtain ⟨g1, _, _⟩ := c.rank_down hs MH
  obtain ⟨β, hβ⟩ : ∃ β, β = weight n d m K * (1024 * e + 32768 * E * κ) := ⟨_, rfl⟩
  have S2 : (0 : ℝ) < S := by linarith
  have ab' : (a' : ℝ) + b' ≤ C₁ * (S : ℝ) ^ 2 := by linarith
  have cmp := c'.compare hs' (m₀ := m) (K₀ := K) (a := a') (b := b') (M := A * S) il p1 hm' (by omega) p3 (fun X => X ∈ F) (Icc Y (2 * Y))
    (z := S / 4) (D := A * S / 2) (lam := δ) (β := β) (fun y hy => ?_) ?_ (by positivity) ?_ ?_ ?_ (fun y hy => ?_) fun j hj => ?_
  · -- conclusion
    have cnt : (Y + 1 : ℝ) * (weight n d m K / (48 * E ^ 2)) ≤ ∑ y ∈ Icc Y (2 * Y), weight n d m' (K' + y) := by
      have : ∀ y ∈ Icc Y (2 * Y), weight n d m K / (48 * E ^ 2) ≤ weight n d m' (K' + y) := fun y hy => by
        have hy2 : (y : ℝ) ≤ S := by exact_mod_cast (by have := mem_Icc.mp hy; omega : y ≤ S)
        have yH : (y : ℝ) * HH h m' ≤ 1 := by
          calc _ ≤ (S : ℝ) * HH h m' := by gcongr
            _ ≤ 1 := by linarith
        have g := (c'.rank_down hs' yH).2.2.2.2.2.2.1
        rw [Real.exp_neg, ← hE, inv_mul_le_iff₀ (by linarith)] at g
        rw [div_le_iff₀ (by positivity)]
        calc _ ≤ 48 * E * weight n d m' K' := w'
          _ ≤ 48 * E * (E * weight n d m' (K' + y)) := by gcongr
          _ = _ := by ring
      have := card_nsmul_le_sum _ _ _ this
      rw [Nat.card_Icc, nsmul_eq_mul] at this
      have e1 : ((2 * Y + 1 - Y : ℕ) : ℝ) = Y + 1 := by exact_mod_cast (by omega : 2 * Y + 1 - Y = Y + 1)
      rwa [e1] at this
    have t1 : δ / 2 * (S / 8 * (weight n d m K / (48 * E ^ 2))) ≤ (2 * (A * S : ℕ) + 1) * β :=
      le_trans (by gcongr; refine le_trans ?_ cnt; gcongr; linarith) cmp
    have e0 : 0 ≤ β := by
      have := (pr_nonneg _).trans (bad 0 (by rw [abs_zero]; positivity) 1 one_pos)
      have e0 : 0 ≤ e := by
        have h1 : 0 ≤ e * (S : ℝ) ^ 2 / 1 ^ 2 := nonneg_of_mul_nonneg_right this W0
        rw [one_pow, div_one] at h1; exact nonneg_of_mul_nonneg_left h1 (by positivity)
      have k0 : 0 ≤ κ := nonneg_of_mul_nonneg_left (le_trans (by positivity) hrS) (by positivity : (0 : ℝ) < (S : ℝ) ^ 2)
      rw [hβ]; positivity
    have t2 : (2 * ((A * S : ℕ) : ℝ) + 1) * β ≤ 3 * A * S * β := by
      gcongr; push_cast; nlinarith
    have t3 : δ / 2 * (S / 8 * (weight n d m K / (48 * E ^ 2))) = S * weight n d m K * (δ / (768 * E ^ 2)) := by field_simp; norm_num
    have t4 : 3 * A * S * β = S * weight n d m K * (3 * A * (1024 * e + 32768 * E * κ)) := by rw [hβ]; ring
    rw [t3] at t1; rw [t4] at t2
    have t5 := le_of_mul_le_mul_left (t1.trans t2) (by positivity)
    rw [div_le_iff₀ (by positivity)] at t5
    linarith
  · have : 8 * y ≤ 2 * S := by have := mem_Icc.mp hy; omega
    have : 8 * (y : ℝ) ≤ 2 * S := by exact_mod_cast this
    linarith
  · calc (S : ℝ) / 4 * HH h m' = S * HH h m' / 4 := by ring
      _ ≤ 1 := by linarith
  · push_cast; nlinarith
  · calc _ ≤ C₁ * (S : ℝ) ^ 2 * (2 * HH h m' + 2 * (S / 4) * HH h m' ^ 2) := by
          have : 2 * ((S : ℝ) / 4) / m' ≤ 2 * (S / 4) * HH h m' ^ 2 := by rw [div_eq_mul_one_div]; gcongr; exact c'.inv_m_le
          gcongr
      _ = C₁ * S * (2 * (S * HH h m') + (S * HH h m') * (S * HH h m') / 2) := by ring
      _ ≤ C₁ * S * (2 * (2 * x) + (2 * x) * 1 / 2) := by gcongr; linarith
      _ = x * C₁ * S * 5 := by ring
      _ ≤ 1 / 1000 * S * 5 := by gcongr
      _ ≤ _ := by nlinarith
  · rw [div_le_iff₀ (by positivity)]
    calc _ ≤ 4 * (C₁ * (S : ℝ) ^ 2) := by gcongr
      _ = 64 * C₁ * (S ^ 2 / 16) := by ring
      _ ≤ δ * (A : ℝ) ^ 2 * (S ^ 2 / 16) := by gcongr
      _ ≤ _ := by have : 0 ≤ δ * (A : ℝ) ^ 2 * (S : ℝ) ^ 2 := by positivity
                  nlinarith
  · have hy2 : 4 * y ≤ S := by have := mem_Icc.mp hy; omega
    have hy3 : (y : ℝ) ≤ S := by exact_mod_cast (by omega : y ≤ S)
    have yH : (y : ℝ) * HH h m' ≤ 1 := by
      calc _ ≤ (S : ℝ) * HH h m' := by gcongr
        _ ≤ 1 := by linarith
    obtain ⟨_, g2, g3, _⟩ := c'.rank_down hs' yH
    have := c'.hdm
    rw [pr_rank_mem c'.mn g2 g3 (by omega), mul_comm]
    exact mul_le_mul_of_nonneg_left (hacc y hy2).le (weight_nonneg _ _ _ _)
  · -- one old offset
    obtain ⟨z1, z2, z3, z4, _, z6⟩ := c.rank_weight hs MH hj
    let Q₁ : Finset (Fin n) := seg n (m - a) (m - a')
    let Q₂ : Finset (Fin n) := seg n (m + b') (m + b)
    have cQ₁ : Q₁.card = a - a' := by simp only [Q₁]; rw [card_seg'' (by omega)]; omega
    have cQ₂ : Q₂.card = b - b' := by simp only [Q₂]; rw [card_seg'' (by omega)]; omega
    have z1' : ((rank K j : ℕ) : ℝ) = K + j := by exact_mod_cast z1
    have jM : |(j : ℝ)| ≤ (A * S : ℕ) := by exact_mod_cast hj
    have dev : ∀ R : Finset (Fin n), (R ⊆ inside n m ∨ R ⊆ (inside n m)ᶜ) → (R.card : ℝ) ≤ κ * (S : ℝ) ^ 2 → (R.card : ℝ) ≤ C₁ * (S : ℝ) ^ 2 →
        pr n d (fun X => (X ∩ inside n m).card = rank K j ∧ (Y : ℝ) / 4 ≤ |((X ∩ R).card : ℝ) - R.card / r|) ≤ weight n d m K * (E * (16384 * κ)) := fun R hR hc hc' => by
      refine (c.slab_dev hR (y := (A * S : ℕ)) (by positivity) (by rw [z1', add_sub_cancel_left]; exact jM) z2 z3 z4 ?_).trans ?_
      · calc _ ≤ C₁ * (S : ℝ) ^ 2 * (2 * HH h m + 2 * (A * S : ℕ) * HH h m ^ 2) := by
              have : 2 * ((A * S : ℕ) : ℝ) / m ≤ 2 * (A * S : ℕ) * HH h m ^ 2 := by rw [div_eq_mul_one_div]; gcongr; exact c.inv_m_le
              gcongr; exact c.h_le_HH
          _ = C₁ * S * (2 * x + 2 * (x * A) * x) := by rw [hx]; push_cast; ring
          _ ≤ C₁ * S * (2 * x + 2 * (1 / 1000) * x) := by gcongr
          _ = x * C₁ * S * (2 + 2 / 1000) := by ring
          _ ≤ 1 / 1000 * S * (2 + 2 / 1000) := by gcongr
          _ ≤ _ := by linarith
      · have : 4 * (R.card : ℝ) / (Y / 4) ^ 2 ≤ 16384 * κ := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : (S : ℝ) ^ 2 ≤ (16 * Y) ^ 2 := by gcongr
          have k0 : 0 ≤ κ := nonneg_of_mul_nonneg_left (le_trans (by positivity) hrS) (by positivity : (0 : ℝ) < (S : ℝ) ^ 2)
          calc _ ≤ 4 * (κ * (S : ℝ) ^ 2) := by gcongr
            _ ≤ 4 * (κ * (16 * Y) ^ 2) := by gcongr
            _ = _ := by ring
        calc _ ≤ (E * weight n d m K) * (16384 * κ) := by rw [hE]; gcongr
          _ = _ := by ring
    have d1 := dev Q₁ (.inl (seg_in (by omega))) (by rw [cQ₁]; exact q1) (by rw [cQ₁, Nat.cast_sub ia]; linarith)
    have d2 := dev Q₂ (.inr (seg_out (by omega))) (by rw [cQ₂]; exact q2) (by rw [cQ₂, Nat.cast_sub lb]; linarith)
    have b1 := bad j hj (Y / 2) (by positivity)
    have b2 : e * (S : ℝ) ^ 2 / (Y / 2) ^ 2 ≤ 1024 * e := by
      have e0 : 0 ≤ e := by
        have := (pr_nonneg _).trans (bad 0 (by rw [abs_zero]; positivity) 1 one_pos)
        have h1 : 0 ≤ e * (S : ℝ) ^ 2 / 1 ^ 2 := nonneg_of_mul_nonneg_right this W0
        rw [one_pow, div_one] at h1; exact nonneg_of_mul_nonneg_left h1 (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have h1 : (S : ℝ) ^ 2 ≤ (16 * Y) ^ 2 := by gcongr
      calc _ ≤ e * (16 * Y) ^ 2 := by gcongr
        _ = _ := by ring
    have tot : β = weight n d m K * (1024 * e) + (weight n d m K * (E * (16384 * κ)) + weight n d m K * (E * (16384 * κ))) := by rw [hβ]; ring
    rw [tot]
    refine le_trans (le_trans (pr_mono fun X _ hX => ?_) (pr_or _ _)) (add_le_add (b1.trans (by gcongr)) ((pr_or _ _).trans (add_le_add d1 d2)))
    obtain ⟨h1, ⟨y, hy, h2⟩, h3⟩ := hX
    by_cases h4 : (Y : ℝ) / 4 ≤ |((X ∩ Q₁).card : ℝ) - Q₁.card / r|
    · exact .inr (.inl ⟨h1, h4⟩)
    by_cases h5 : (Y : ℝ) / 4 ≤ |((X ∩ Q₂).card : ℝ) - Q₂.card / r|
    · exact .inr (.inr ⟨h1, h5⟩)
    push Not at h4 h5
    refine .inl ⟨h1, .inl ⟨h3, ?_⟩⟩
    have e1 := inside_shift (m := m) il p1 X
    rw [← hm', h2, h1, z1'] at e1
    push_cast at e1; rw [p3] at e1
    have yY : (Y : ℝ) ≤ y := by exact_mod_cast (mem_Icc.mp hy).1
    have s1 : ((X ∩ seg n (m - a) m).card : ℝ) = (X ∩ Q₁).card + (X ∩ seg n (m - a') m).card := by
      rw [← Nat.cast_add, ← card_union_of_disjoint]
      · congr 2; ext z; simp only [Q₁, mem_inter, mem_union, mem_seg]
        constructor
        · rintro ⟨u1, u2, u3⟩; by_cases h : z.val < m - a' <;> [exact .inl ⟨u1, u2, h⟩; exact .inr ⟨u1, by omega, u3⟩]
        · rintro (⟨u1, u2, u3⟩ | ⟨u1, u2, u3⟩) <;> exact ⟨u1, by omega, by omega⟩
      · rw [disjoint_left]; intro z u1 u2
        have := mem_seg.mp (mem_inter.mp u1).2; have := mem_seg.mp (mem_inter.mp u2).2; omega
    have s2 : ((X ∩ seg n m (m + b)).card : ℝ) = (X ∩ Q₂).card + (X ∩ seg n m (m + b')).card := by
      rw [← Nat.cast_add, ← card_union_of_disjoint]
      · congr 2; ext z; simp only [Q₂, mem_inter, mem_union, mem_seg]
        constructor
        · rintro ⟨u1, u2, u3⟩; by_cases h : z.val < m + b' <;> [exact .inr ⟨u1, u2, h⟩; exact .inl ⟨u1, by omega, u3⟩]
        · rintro (⟨u1, u2, u3⟩ | ⟨u1, u2, u3⟩) <;> exact ⟨u1, by omega, by omega⟩
      · rw [disjoint_left]; intro z u1 u2
        have := mem_seg.mp (mem_inter.mp u1).2; have := mem_seg.mp (mem_inter.mp u2).2; omega
    rw [cQ₁, Nat.cast_sub ia, sub_div] at h4; rw [cQ₂, Nat.cast_sub lb, sub_div] at h5
    rw [lin_slab p1] at e1
    rw [lin_slab ha, s1, s2, h1, z1', sub_div]
    rw [sub_div] at e1
    have := abs_lt.mp h4; have := abs_lt.mp h5
    linarith

end Cut
end Last
