module

public import FixedProof.Step.Bad

@[expose] public section

/-! Proposition 36, two large slabs are impossible for large `S`. -/
open Finset
open scoped BigOperators Pointwise

namespace Last

/-- iterated exchange of labels of `P` for labels of `Q` -/
theorem pr_exchange_iter {n d : ℕ} {P Q : Finset (Fin n)} (G : ℕ → Finset (Fin n) → Prop) {s : ℕ} {α β : ℝ}
    (h1 : ∀ i < s, ∀ X, X.card = d → G i X → α ≤ ((X ∩ P).card : ℝ) * (Q \ X).card)
    (h2 : ∀ i < s, ∀ X, X.card = d → G i X → ∀ x ∈ P, ∀ y ∈ Q, x ∈ X → y ∉ X → G (i + 1) (insert y (X.erase x)))
    (h3 : ∀ i < s, ∀ X, X.card = d → G (i + 1) X → ((P \ X).card : ℝ) * (X ∩ Q).card ≤ β) (hα : 0 ≤ α) (hβ : 0 < β) :
    (α / β) ^ s * pr n d (G 0) ≤ pr n d (G s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have a := ih (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega)) fun i hi => h3 i (by omega)
    have b := pr_exchange (h1 s (by omega)) (h2 s (by omega)) (h3 s (by omega))
    calc (α / β) ^ (s + 1) * pr n d (G 0) = α / β * ((α / β) ^ s * pr n d (G 0)) := by ring
      _ ≤ α / β * pr n d (G s) := by gcongr
      _ ≤ _ := by rw [div_mul_eq_mul_div, div_le_iff₀ hβ]; linarith

/-- a power close to one -/
theorem pow_ge_exp {x y : ℝ} {s : ℕ} (hy : 0 ≤ y) (hy1 : y ≤ 1 / 2) (hx : 1 - y ≤ x) : Real.exp (-(2 * y * s)) ≤ x ^ s := by
  have h1 : Real.exp (-(2 * y)) ≤ 1 - y := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  calc _ = Real.exp (-(2 * y)) ^ s := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := by gcongr; exact h1.trans hx

/-- the ratio of the numbers of exchanges -/
theorem ratio_ge {a b R q M S κ : ℝ} (hR : 3 ≤ R) (hq : q = 1 / R) (hS : 0 < S) (hM : 0 < M) (hκ : 0 < κ) (ha : κ * S ^ 2 ≤ a) (hb : κ * S ^ 2 ≤ b)
    (hbig : 24 * R * M ≤ κ * S) :
    (0 < a * q - 3 * (M * S) ∧ 0 < b * (1 - q) - 3 * (M * S)) ∧ 0 < (a * q - 3 * (M * S)) * (b * (1 - q) - 3 * (M * S)) ∧ 0 < (a * (1 - q) + 3 * (M * S)) * (b * q + 3 * (M * S)) ∧
      1 - 12 * R * M / (κ * S) ≤ (a * q - 3 * (M * S)) * (b * (1 - q) - 3 * (M * S)) / ((a * (1 - q) + 3 * (M * S)) * (b * q + 3 * (M * S))) := by
  have R0 : 0 < R := by linarith
  have q0 : 0 < q := by rw [hq]; positivity
  have qR : q * R = 1 := by rw [hq]; field_simp
  have q1 : q ≤ 1 - q := by nlinarith
  obtain ⟨y, hy⟩ : ∃ y, y = 3 * R * M / (κ * S) := ⟨_, rfl⟩
  have k0 : 0 < κ * S := by positivity
  have y0 : 0 < y := by rw [hy]; positivity
  have y1 : y ≤ 1 / 8 := by rw [hy, div_le_iff₀ k0]; linarith
  have e : ∀ {c}, κ * S ^ 2 ≤ c → 3 * (M * S) ≤ y * (c * q) := fun {c} hc => by
    have h1 : y * (κ * S ^ 2 * q) = 3 * (M * S) := by rw [hy]; field_simp; linear_combination qR
    rw [← h1]; gcongr
  have ea := e ha; have eb := e hb
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have aq : 0 < a * q := by positivity
  have bq : 0 < b * q := by positivity
  have aq' : a * q ≤ a * (1 - q) := by gcongr
  have bq' : b * q ≤ b * (1 - q) := by gcongr
  have f1 : (1 - y) * (a * q) ≤ a * q - 3 * (M * S) := by linarith
  have f2 : (1 - y) * (b * (1 - q)) ≤ b * (1 - q) - 3 * (M * S) := by nlinarith
  have f3 : a * (1 - q) + 3 * (M * S) ≤ (1 + y) * (a * (1 - q)) := by nlinarith
  have f4 : b * q + 3 * (M * S) ≤ (1 + y) * (b * q) := by linarith
  have g1 : 0 < (1 - y) * (a * q) := mul_pos (by linarith) aq
  have g2 : 0 < (1 - y) * (b * (1 - q)) := mul_pos (by linarith) (by linarith)
  have p1 : 0 < a * (1 - q) + 3 * (M * S) := by
    have : 0 < M * S := by positivity
    linarith
  have p2 : 0 < b * q + 3 * (M * S) := by positivity
  refine ⟨⟨by linarith, by linarith⟩, mul_pos (by linarith) (by linarith), mul_pos p1 p2, ?_⟩
  rw [le_div_iff₀ (mul_pos p1 p2), show 12 * R * M / (κ * S) = 4 * y by rw [hy]; ring]
  have X0 : 0 < a * b * (q * (1 - q)) := by
    have : 0 < 1 - q := by linarith
    positivity
  have n1 : 0 ≤ a * (1 - q) := by linarith
  have n2 : 0 ≤ a * q - 3 * (M * S) := by linarith
  calc (1 - 4 * y) * ((a * (1 - q) + 3 * (M * S)) * (b * q + 3 * (M * S)))
      ≤ (1 - 4 * y) * (((1 + y) * (a * (1 - q))) * ((1 + y) * (b * q))) := by gcongr; linarith
    _ = (1 - 4 * y) * (1 + y) ^ 2 * (a * b * (q * (1 - q))) := by ring
    _ ≤ (1 - y) ^ 2 * (a * b * (q * (1 - q))) := by gcongr; nlinarith [mul_pos y0 y0, mul_pos (mul_pos y0 y0) y0]
    _ = ((1 - y) * (a * q)) * ((1 - y) * (b * (1 - q))) := by ring
    _ ≤ _ := by gcongr

variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

set_option maxHeartbeats 1000000 in
/-- Two slabs with at least `κ S²` labels each are incompatible with (11.1). `M` is a large constant, `e` the error in (11.1). -/
theorem Cut.two_slabs (c : Cut r n t u d m K h η F) (hs : 1000000 * r * η ≤ 1) {S M a b : ℕ} {κ C₁ e : ℝ} (hS : 1 ≤ S) (hM : 1 ≤ M) (κ0 : 0 < κ)
    (ha : a ≤ m) (hb : m + b ≤ n) (hab : (a : ℝ) + b ≤ C₁ * (S : ℝ) ^ 2) (ha' : κ * (S : ℝ) ^ 2 ≤ a) (hb' : κ * (S : ℝ) ^ 2 ≤ b)
    (hbig : 96 * r * (M : ℝ) ≤ κ * S) (hMC : 1024 * C₁ ≤ (M : ℝ) ^ 2)
    (hSH : (S : ℝ) * HH h m * (64 * C₁ * M + 12 * M) ≤ 1)
    (bad : ∀ j : ℤ, |j| ≤ (12 * M * S : ℕ) → ∀ θ : ℝ, 0 < θ →
      pr n d (fun X => (X ∩ inside n m).card = rank K j ∧ Bad r m K a b F θ X) ≤ weight n d m K * (e * (S : ℝ) ^ 2 / θ ^ 2))
    (he : e < Real.exp (-(2000 * r ^ 2)) * Real.exp (-(1000 * r * (M : ℝ) ^ 2 / κ)) / 16) : False := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, N = M * S := ⟨_, rfl⟩
  have NR : (N : ℝ) = M * S := by rw [hN]; push_cast; rfl
  have S1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have N1 : (1 : ℝ) ≤ N := by rw [NR]; nlinarith
  have r3 := c.r3; have H0 := c.HH0; have W0 := c.W0; have hmn := c.mn; have m0 := c.m0'; have hh := c.hh
  have r0 : (0 : ℝ) < r := by linarith
  have C0 : 0 < C₁ := by
    have : 0 < C₁ * (S : ℝ) ^ 2 := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) ha') (by linarith [show (0 : ℝ) ≤ b by positivity] : (a : ℝ) ≤ _)
    exact pos_of_mul_pos_left this (by positivity)
  have q1 : S * HH h m * (64 * C₁ * M) ≤ 1 := le_trans (by gcongr; linarith) hSH
  have q0 : 0 < 64 * C₁ * (M : ℝ) := by positivity
  have q2 : S * HH h m * (12 * M) ≤ 1 := le_trans (by gcongr; linarith) hSH
  obtain ⟨⟨u1, u2⟩, u3, u4, u5⟩ := ratio_ge (a := a) (b := b) (R := r) (q := 1 / r) (M := M) (S := S) (κ := κ) r3 rfl (by linarith) (by linarith) κ0 ha' hb' (by nlinarith)
  rw [← NR] at u1 u2 u3 u4 u5
  let P : Finset (Fin n) := seg n (m - a) m
  let Q : Finset (Fin n) := seg n m (m + b)
  have cP : P.card = a := by simp only [P]; rw [card_seg'' hmn]; omega
  have cQ : Q.card = b := by simp only [Q]; rw [card_seg'' hb]; omega
  have rk : ∀ i : ℕ, i ≤ 12 * N → (i : ℝ) * HH h m ≤ 1 := fun i hi => by
    calc (i : ℝ) * HH h m ≤ (12 * N : ℕ) * HH h m := by gcongr
      _ = S * HH h m * (12 * M) := by push_cast; rw [NR]; ring
      _ ≤ 1 := q2
  let G : ℕ → Finset (Fin n) → Prop := fun i X => (X ∩ inside n m).card + (N + i) = K ∧ X ∈ F ∧
    |((X ∩ P).card : ℝ) + i - a / r| ≤ N / 4 ∧ |((X ∩ Q).card : ℝ) - i - b / r| ≤ N / 4
  have it := pr_exchange_iter (d := d) (P := P) (Q := Q) G (s := 2 * N) (α := (a * (1 / r) - 3 * N) * (b * (1 - 1 / r) - 3 * N))
    (β := (a * (1 - 1 / r) + 3 * N) * (b * (1 / r) + 3 * N)) (fun i hi X _ hG => ?_) (fun i hi X _ hG x hx y hy hxX hyX => ?_) (fun i hi X _ hG => ?_) u3.le u4
  · -- the start
    obtain ⟨g1, g2, g3, g4, g5, _⟩ := c.rank_down hs (rk N (by omega))
    have hp1 : K - N ≤ m := by omega
    have hp2 : K - N ≤ d := by omega
    set w := weight n d m (K - N)
    set cc := Real.exp (-(2000 * (r : ℝ) ^ 2))
    have dev : ∀ R : Finset (Fin n), (R ⊆ inside n m ∨ R ⊆ (inside n m)ᶜ) → (R.card : ℝ) ≤ C₁ * (S : ℝ) ^ 2 →
        pr n d (fun X => (X ∩ inside n m).card = K - N ∧ (N : ℝ) / 4 ≤ |((X ∩ R).card : ℝ) - R.card / r|) ≤ w * (4 * R.card / (N / 4) ^ 2) := fun R hR hc => by
      refine c.slab_dev hR (y := N) (by positivity) ?_ hp1 hp2 g4 ?_
      · rw [Nat.cast_sub g1, sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
      · have h1 : 1 / (m : ℝ) ≤ HH h m ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) c.P_le_HH 2
          rwa [div_pow, one_pow, Real.sq_sqrt m0.le] at this
        have h2 : 2 * h + 2 * N / m ≤ 4 * HH h m := by
          have : 2 * (N : ℝ) / m ≤ 2 * HH h m := by
            calc 2 * (N : ℝ) / m = 2 * N * (1 / m) := by ring
              _ ≤ 2 * N * HH h m ^ 2 := by gcongr
              _ = 2 * (N * HH h m) * HH h m := by ring
              _ ≤ 2 * 1 * HH h m := by gcongr; exact rk N (by omega)
              _ = _ := by ring
          linarith [c.h_le_HH]
        calc _ ≤ C₁ * (S : ℝ) ^ 2 * (4 * HH h m) := by gcongr
          _ = S * (S * HH h m * (64 * C₁ * 1)) / 16 := by ring
          _ ≤ S * (S * HH h m * (64 * C₁ * M)) / 16 := by gcongr
          _ ≤ S * 1 / 16 := by gcongr
          _ ≤ _ := by rw [NR]; nlinarith
    have dP := dev P (.inl (seg_in le_rfl)) (by rw [cP]; linarith [show (0 : ℝ) ≤ b by positivity])
    have dQ := dev Q (.inr (seg_out le_rfl)) (by rw [cQ]; linarith [show (0 : ℝ) ≤ a by positivity])
    rw [cP] at dP; rw [cQ] at dQ
    have b0 := bad (-(N : ℤ)) (by rw [abs_neg, Nat.abs_cast, mul_assoc, ← hN]; push_cast; linarith [show (0 : ℤ) ≤ N by positivity]) (N / 2) (by positivity)
    have b1 := bad (-((3 * N : ℕ) : ℤ)) (by rw [abs_neg, Nat.abs_cast, mul_assoc, ← hN]; push_cast; linarith [show (0 : ℤ) ≤ N by positivity]) (N / 2) (by positivity)
    rw [rank_neg] at b0 b1
    have eN : e * (S : ℝ) ^ 2 / (N / 2) ^ 2 = 4 * e / M ^ 2 := by rw [NR]; field_simp; norm_num
    rw [eN] at b0 b1
    have all := pr_rank_all (n := n) (d := d) hmn hp1 hp2 g4
    have cover : w ≤ pr n d (G 0) + weight n d m K * (4 * e / M ^ 2) + (w * (4 * a / (N / 4) ^ 2) + w * (4 * b / (N / 4) ^ 2)) := by
      refine all.symm.trans_le ?_
      refine le_trans (le_trans (pr_mono fun X _ hX => ?_) (pr_or (fun X => G 0 X ∨ ((X ∩ inside n m).card = K - N ∧ Bad r m K a b F (N / 2) X)) _)) (add_le_add ((pr_or _ _).trans (add_le_add le_rfl b0)) ((pr_or _ _).trans (add_le_add dP dQ)))
      by_cases h1 : (N : ℝ) / 4 ≤ |((X ∩ P).card : ℝ) - a / r|
      · exact .inr (.inl ⟨hX, h1⟩)
      by_cases h2 : (N : ℝ) / 4 ≤ |((X ∩ Q).card : ℝ) - b / r|
      · exact .inr (.inr ⟨hX, h2⟩)
      push Not at h1 h2
      refine .inl ?_
      by_cases hF : X ∈ F
      · exact .inl ⟨by omega, hF, by rw [Nat.cast_zero, add_zero]; exact h1.le, by rw [Nat.cast_zero, sub_zero]; exact h2.le⟩
      · refine .inr ⟨hX, .inr ⟨hF, ?_⟩⟩
        rw [lin_slab ha, hX, Nat.cast_sub g1, sub_div]
        have := abs_lt.mp h1; have := abs_lt.mp h2
        simp only [P, Q] at *; linarith
    have fin : pr n d (G (2 * N)) ≤ weight n d m K * (4 * e / M ^ 2) := by
      refine (pr_mono fun X _ hX => ?_).trans b1
      obtain ⟨x1, x2, x3, x4⟩ := hX
      have x5 : (X ∩ inside n m).card = K - 3 * N := by omega
      refine ⟨x5, .inl ⟨x2, ?_⟩⟩
      have x6 : ((X ∩ inside n m).card : ℝ) + (N + 2 * N) = K := by exact_mod_cast x1
      rw [lin_slab ha, sub_div]
      have := abs_le.mp x3; have := abs_le.mp x4
      push_cast at *
      simp only [P, Q] at *; linarith
    have small : 4 * (a : ℝ) / (N / 4) ^ 2 + 4 * b / (N / 4) ^ 2 ≤ 1 / 16 := by
      rw [← add_div, div_le_iff₀ (by positivity), NR]
      nlinarith [sq_nonneg (S : ℝ)]
    have e1 : 0 ≤ e := by
      by_contra hneg; push Not at hneg
      have : weight n d m K * (4 * e / M ^ 2) < 0 := mul_neg_of_pos_of_neg W0 (div_neg_of_neg_of_pos (by linarith) (by positivity))
      linarith [pr_nonneg (n := n) (d := d) (G (2 * N))]
    have e2 : 4 * e / (M : ℝ) ^ 2 ≤ 4 * e := div_le_self (by positivity) (one_le_pow₀ M1)
    have c0 : 0 < cc := Real.exp_pos _
    obtain ⟨X, hXe⟩ : ∃ X, X = Real.exp (-(1000 * r * (M : ℝ) ^ 2 / κ)) := ⟨_, rfl⟩
    have X0 : 0 < X := by rw [hXe]; exact Real.exp_pos _
    have X1 : X ≤ 1 := by rw [hXe]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    rw [← hXe] at he
    have pw : X ≤ ((a * (1 / r) - 3 * N) * (b * (1 - 1 / r) - 3 * N) / ((a * (1 - 1 / r) + 3 * N) * (b * (1 / r) + 3 * N))) ^ (2 * N) := by
      refine le_trans ?_ (pow_ge_exp (y := 12 * r * M / (κ * S)) (by positivity) ?_ u5)
      · rw [hXe]; refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        rw [show 2 * (12 * r * M / (κ * S)) * ((2 * N : ℕ) : ℝ) = 48 * r * (M : ℝ) ^ 2 / κ by push_cast; rw [NR]; field_simp; norm_num]
        gcongr; norm_num
      · rw [div_le_iff₀ (by positivity)]; nlinarith
    have pg : 0 ≤ pr n d (G 0) := pr_nonneg _
    have t1 : X * pr n d (G 0) ≤ weight n d m K * (4 * e) :=
      (mul_le_mul_of_nonneg_right pw pg).trans (it.trans (fin.trans (by gcongr)))
    have t2 : weight n d m K * (4 * e / M ^ 2) ≤ weight n d m K * (4 * e) := by gcongr
    have w0 : 0 ≤ w := weight_nonneg _ _ _ _
    have t3 : w * (4 * a / (N / 4) ^ 2) + w * (4 * b / (N / 4) ^ 2) ≤ w * (1 / 16) := by rw [← mul_add]; gcongr
    have t4 : weight n d m K * (4 * e) ≤ weight n d m K * (cc * X / 4) := by gcongr; linarith
    have t5 : weight n d m K * (cc * X / 4) ≤ cc * weight n d m K / 4 := by
      have : 0 < cc * weight n d m K := by positivity
      nlinarith
    have t6 : cc * weight n d m K / 2 ≤ pr n d (G 0) := by linarith
    have : X * (cc * weight n d m K / 2) ≤ weight n d m K * (cc * X / 4) := (mul_le_mul_of_nonneg_left t6 X0.le).trans (t1.trans t4)
    have : 0 < X * cc * weight n d m K := by positivity
    linarith
  · obtain ⟨_, _, x3, x4⟩ := hG
    have i1 : (i : ℝ) ≤ 2 * N := by exact_mod_cast hi.le
    have x5 := (abs_le.mp x3).1; have x6 := (abs_le.mp x4).2
    have x7 : ((Q \ X).card : ℝ) + (X ∩ Q).card = b := by
      have := card_sdiff_add_card_inter Q X; rw [cQ, inter_comm] at this; exact_mod_cast this
    refine mul_le_mul ?_ ?_ u2.le (by positivity)
    · rw [mul_one_div]; linarith
    · rw [mul_sub, mul_one, mul_one_div]; linarith
  · obtain ⟨x1, x2, x3, x4⟩ := hG
    have hx' := mem_seg.mp hx; have hy' := mem_seg.mp hy
    have k1 := exch_card (S := inside n m) hxX hyX
    have k2 := exch_card (S := P) hxX hyX
    have k3 := exch_card (S := Q) hxX hyX
    rw [ite_eq_left (mem_inside.mpr hx'.2), ite_eq_right (by rw [mem_inside]; omega)] at k1
    rw [ite_eq_left hx, ite_eq_right (by simp only [P, mem_seg]; omega)] at k2
    rw [ite_eq_right (by simp only [Q, mem_seg]; omega), ite_eq_left hy] at k3
    refine ⟨by omega, c.shifted X x2 x y (Fin.lt_def.mpr (by omega)) hxX hyX, ?_, ?_⟩
    · have : (((insert y (X.erase x)) ∩ P).card : ℝ) + 1 = (X ∩ P).card := by exact_mod_cast k2
      push_cast; convert x3 using 2; linarith
    · have : (((insert y (X.erase x)) ∩ Q).card : ℝ) = (X ∩ Q).card + 1 := by exact_mod_cast k3
      push_cast; convert x4 using 2; linarith
  · obtain ⟨_, _, x3, x4⟩ := hG
    have i1 : ((i + 1 : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast hi
    have x5 := (abs_le.mp x3).1; have x6 := (abs_le.mp x4).2
    have x7 : ((P \ X).card : ℝ) + (X ∩ P).card = a := by
      have := card_sdiff_add_card_inter P X; rw [cP, inter_comm] at this; exact_mod_cast this
    refine mul_le_mul ?_ ?_ (by positivity) ?_
    · rw [mul_sub, mul_one, mul_one_div]; linarith
    · rw [mul_one_div]; linarith
    · have : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one r0]; linarith
      have : 0 ≤ (a : ℝ) * (1 - 1 / r) := mul_nonneg (by positivity) (by linarith)
      positivity

end Last
