module

public import FixedProof.LargeT.RowCap
public import FixedProof.LargeT.Iterate
public import FixedProof.LargeT.Cor

@[expose] public section

open Finset
namespace LargeT
variable {r : ℕ} {c : ℝ} {n t d m j : ℕ} {ρ a b w : ℝ}

theorem dd_le_of_inter {X Y : Finset (Finset ℕ)} {x y : ℝ} (hx : (X.card : ℝ) - x ≤ (X ∩ Y).card)
    (hy : (Y.card : ℝ) - y ≤ (X ∩ Y).card) : dd X Y ≤ x + y := by
  have h1 : ((X \ Y).card : ℝ) + (X ∩ Y).card = X.card := by exact_mod_cast card_sdiff_add_card_inter X Y
  have h2 : ((Y \ X).card : ℝ) + (X ∩ Y).card = Y.card := by
    rw [inter_comm]; exact_mod_cast card_sdiff_add_card_inter Y X
  unfold dd; linarith

/-- the caps of a stopped template -/
theorem caps_of (P : Par r c n t d ρ a b w) {ε q : ℝ} (hε : 0 < ε) (hmn : m + 1 ≤ n)
    (hm : |((m + 1 : ℕ) : ℝ) - w| ≤ 2 * ε * t) {S : Fin r → Finset (Finset ℕ)} (hS : Tm t (m+1) S) {K : Fin r → ℕ}
    (h1 : ∀ i, ((S i).filter fun J => J.card = K i).Nonempty)
    (h2 : ∀ i, r * (((S i).filter fun J => J.card = K i).filter fun J => m ∈ J).card < ((S i).filter fun J => J.card = K i).card)
    (h3 : ∀ i, a * w - 5 * ε * t ≤ K i) (hO : (0:ℝ) < Om r n t d)
    (h4 : ∀ i, (((lift n d (m+1) (S i)).filter fun A => K i < sz (m+1) A).card : ℝ) ≤ q * (lift n d (m+1) (S i)).card)
    (hq0 : 0 ≤ q) (hq : r * q ≤ 1 / 4)
    (hP : (1 - q) * (Om r n t d : ℝ) ≤ ∏ i, ((lift n d (m+1) (S i)).card : ℝ)) :
    ∑ i, K i + t ≤ m + 1 ∧ (∀ i, |(K i : ℝ) - a * w| ≤ 5 * r * ε * t) ∧
    (1 - (r + 1) * q) * (Om r n t d : ℝ) ≤ ∏ i, ((ball n d (m+1) (K i)).card : ℝ) ∧
    ∀ i, dd (lift n d (m+1) (S i)) (ball n d (m+1) (K i)) ≤ (r + 3) * q * (ball n d (m+1) (K i)).card := by
  have hr := P.r3'
  have hr0 : (0:ℝ) < r := by linarith
  have ht0 : (0:ℝ) < t := by linarith [P.t1']
  have sumK : ∑ i, K i + t ≤ m + 1 := by
    by_contra hcon
    push Not at hcon
    have hR := last_shares (K := K) (R := fun i => (S i).filter fun J => J.card = K i) h1
      (fun i J hJ => ⟨mem_powerset.mp (hS.sub i (mem_filter.mp hJ).1), (mem_filter.mp hJ).2⟩)
      (fun i J hJ x hx hmJ => by
        obtain ⟨h5, h6⟩ := mem_filter.mp hJ
        refine mem_filter.mpr ⟨dom_move (hS.dom i) (hS.sub i) h5 hx hmJ, ?_⟩
        rw [card_insert_of_notMem (by simp [hmJ]), card_erase_of_mem hx, h6]
        have : 0 < J.card := card_pos.mpr ⟨x, hx⟩
        omega)
      (fun J hJ => hS.wit J fun i => (mem_filter.mp (hJ i)).1) hcon
    have : ∑ i : Fin r, ((((S i).filter fun J => J.card = K i).filter fun J => m ∈ J).card : ℝ) /
        ((S i).filter fun J => J.card = K i).card < ∑ _i : Fin r, 1 / (r:ℝ) := by
      refine sum_lt_sum_of_nonempty ⟨⟨0, by have := P.r3; omega⟩, mem_univ _⟩ fun i _ => ?_
      have p : (0:ℝ) < ((S i).filter fun J => J.card = K i).card := by exact_mod_cast card_pos.mpr (h1 i)
      rw [div_lt_div_iff₀ p hr0, one_mul, mul_comm]
      exact_mod_cast h2 i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hr0.ne'] at this
    linarith
  have hKs : ∀ i, |(K i : ℝ) - a * w| ≤ 5 * r * ε * t := fun i => by
    have hεt : 0 < ε * t := by positivity
    have h5 : (r - 1 : ℝ) * (a * w - 5 * ε * t) ≤ ∑ l ∈ univ.erase i, (K l : ℝ) := by
      have : ∑ _l ∈ univ.erase i, (a * w - 5 * ε * t) ≤ ∑ l ∈ univ.erase i, (K l : ℝ) := sum_le_sum fun l _ => h3 l
      rwa [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by have := P.r3; omega), Nat.cast_one] at this
    have h6 : (K i : ℝ) + ∑ l ∈ univ.erase i, (K l : ℝ) + t ≤ ((m + 1 : ℕ) : ℝ) := by
      rw [add_sum_erase univ (fun l => (K l : ℝ)) (mem_univ i)]; exact_mod_cast sumK
    have h7 := (abs_le.mp hm).2
    have h8 := P.raw
    have h9 : 3 * (ε * t) ≤ r * (ε * t) := by gcongr
    rw [abs_le]; constructor
    · linarith [h3 i]
    · linarith
  have hball := (ball_rows (d := d) hmn sumK).le'
  -- the part of the row inside the ball
  have inn : ∀ i, (1 - q) * ((lift n d (m+1) (S i)).card : ℝ) ≤ (lift n d (m+1) (S i) ∩ ball n d (m+1) (K i)).card := fun i => by
    have e : (lift n d (m+1) (S i) ∩ ball n d (m+1) (K i)) = (lift n d (m+1) (S i)).filter fun A => ¬ K i < sz (m+1) A := by
      ext A; simp only [mem_inter, mem_ball, mem_filter, not_lt]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (mem_lift.mp h.1).1, h.2⟩⟩
    have h5 : ((lift n d (m+1) (S i)).card : ℝ) = ((lift n d (m+1) (S i)).filter fun A => K i < sz (m+1) A).card +
        ((lift n d (m+1) (S i)).filter fun A => ¬ K i < sz (m+1) A).card := by
      exact_mod_cast (card_filter_add_card_filter_not _).symm
    rw [e]; linarith [h4 i]
  have hq1 : q ≤ 1 / 4 := by nlinarith
  have hp : (1 - (r + 1) * q) * (Om r n t d : ℝ) ≤ ∏ i, ((1 - q) * ((lift n d (m+1) (S i)).card : ℝ)) := by
    refine le_trans ?_ (prod_scale (x := q) (by linarith) (fun i => Nat.cast_nonneg (lift n d (m+1) (S i)).card) fun i => le_rfl)
    calc _ ≤ (1 - r * q) * ((1 - q) * (Om r n t d : ℝ)) := by
          have : 0 ≤ r * q * q * (Om r n t d : ℝ) := by positivity
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (by linarith)
  have hin : ∀ i, (1 - q) * ((lift n d (m+1) (S i)).card : ℝ) ≤ (ball n d (m+1) (K i)).card := fun i =>
    (inn i).trans (by exact_mod_cast card_le_card inter_subset_right)
  have hnn : ∀ i, 0 ≤ (1 - q) * ((lift n d (m+1) (S i)).card : ℝ) := fun i =>
    mul_nonneg (by linarith) (Nat.cast_nonneg _)
  refine ⟨sumK, hKs, hp.trans (prod_le_prod₀ (fun i _ => hnn i) fun i _ => hin i), fun i => ?_⟩
  have h5 := squeeze hO (by linarith : (r + 1) * q < 1) hnn hin hball hp i
  have h6 := hin i
  have hd := dd_le_of_inter (x := q * (lift n d (m+1) (S i)).card) (y := (r + 1) * q * (ball n d (m+1) (K i)).card)
    (by linarith [inn i]) (by linarith [inn i])
  refine hd.trans ?_
  have hB : (0:ℝ) ≤ (ball n d (m+1) (K i)).card := Nat.cast_nonneg _
  have hN : (0:ℝ) ≤ (lift n d (m+1) (S i)).card := Nat.cast_nonneg _
  have h7 : ((lift n d (m+1) (S i)).card : ℝ) ≤ 2 * (ball n d (m+1) (K i)).card := by nlinarith
  have h8 : q * ((lift n d (m+1) (S i)).card : ℝ) ≤ q * (2 * (ball n d (m+1) (K i)).card) := by gcongr
  linarith

set_option maxHeartbeats 1600000 in
/-- **Proposition 13** -/
theorem caps (r : ℕ) (hr : 3 ≤ r) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ Sm fun ε => ∃ T : ℕ,
    ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → T ≤ t → ∀ D : Fin r → Finset (Finset ℕ), Rows n t d D →
    (1 - ε) * (Om r n t d : ℝ) ≤ ∏ i, ((D i).card : ℝ) →
    ∃ (m : ℕ) (K : Fin r → ℕ), m ≤ n ∧ |(m:ℝ) - w| ≤ C * ε * t ∧ (∀ i, |(K i : ℝ) - a * w| ≤ C * ε * t) ∧
      ∑ i, K i + t = m ∧ (1 - C * ε) * (Om r n t d : ℝ) ≤ ∏ i, ((ball n d m (K i)).card : ℝ) ∧
      ∀ i, dd (D i) (ball n d m (K i)) ≤ C * ε * (ball n d m (K i)).card := by
  by_cases hc1 : c < 1
  swap
  · exact ⟨1, one_pos, Sm.pos.imp fun _ _ => ⟨0, fun n t d ρ a b w P => absurd P.c1 hc1⟩⟩
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨C₁, p1, hst⟩ := stop r hr hc
  obtain ⟨C₀, _, hcor⟩ := ball_cor r hc
  obtain ⟨C₂, h2⟩ : ∃ C₂ : ℝ, C₂ = r / c * (C₁ + 8) + C₁ := ⟨_, rfl⟩
  have p2 : 0 < C₂ := by rw [h2]; positivity
  have rc : 0 < r / c := by positivity
  refine ⟨5 * r + (r + 1) * C₂ + (r + 3) * C₂ + 4 * C₁, by positivity, ?_⟩
  refine ((((((((Sm.pos.and hst).and (hcor.scale (show (0:ℝ) < 5 * r by positivity))).and
    (Sm.lin (C₂ * 4 * (r + 1)) (show 0 < c / 8 by positivity))).and (Sm.lin (C₂ + 1) (show (0:ℝ) < 1 / 4 by norm_num))).and
    (Sm.lin 7 hc))).and (Sm.lin (10 * r) (show 0 < c by positivity)))).imp ?_
  rintro ε ⟨⟨⟨⟨⟨⟨hε, T₁, hst⟩, T₂, hcor⟩, e1⟩, e2⟩, e3⟩, e4⟩
  have C1ε : C₁ * ε ≤ C₂ * ε := by rw [h2, add_mul]; have : 0 ≤ r / c * (C₁ + 8) * ε := by positivity
                                   linarith
  have q0 : 0 ≤ C₂ * ε := by positivity
  have q1 : r * (C₂ * ε) ≤ 1 / 4 := by linarith
  obtain ⟨T₃, k3⟩ := loc r hc hε (by linarith)
  obtain ⟨T₄, k4⟩ := Om_pos r hc
  refine ⟨T₁ + T₂ + T₃ + T₄, fun n t d ρ a b w P ht D hD hO => ?_⟩
  obtain ⟨m, S, hmn, hm, hS, hSO, hSD, hsh⟩ := hst n t d ρ a b w P (by omega) D hD hO
  have O0 := k4 n t d ρ a b w P (by omega)
  have ht1 := P.t1'
  have ht0 : (0:ℝ) < t := by linarith
  have hP : (1 - C₂ * ε) * (Om r n t d : ℝ) ≤ ∏ i, ((lift n d (m+1) (S i)).card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) O0.le) hSO
  have hP2 : (Om r n t d : ℝ) ≤ 2 * ∏ i, ((lift n d (m+1) (S i)).card : ℝ) := by nlinarith
  obtain ⟨-, hB, -⟩ := k3 n t d ρ a b w P (by omega) _ (hS.rows hmn) hP2
  have npos : ∀ i, (0:ℝ) < (lift n d (m+1) (S i)).card := fun i => by
    have hp : 0 < ∏ i, ((lift n d (m+1) (S i)).card : ℝ) := by linarith
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun e => ?_
    rw [prod_eq_zero (mem_univ i) e.symm] at hp; exact hp.false
  have hεt : ε / t ≤ ε := div_le_self hε.le ht1
  have e5 : r / c * (C₁ + 8) * ε ≤ C₂ * ε := by
    rw [h2]; have : 0 ≤ C₁ * ε := by positivity
    linarith
  have hrow := fun i => row_cap P hε (by linarith : r / c * (C₁ + 8) * ε + ε < 1) (by linarith [P.alo]) hmn hm (hS.dom i)
    (hS.sub i) (npos i) ((hB i (m+1) hm).trans (mul_le_mul_of_nonneg_right hεt (npos i).le)) (hsh i)
  choose K g1 g2 g3 g4 using hrow
  obtain ⟨f1, f2, f3, f4⟩ := caps_of P (q := C₂ * ε) hε hmn hm hS g1 g2 g3 O0
    (fun i => (g4 i).trans (mul_le_mul_of_nonneg_right e5 (npos i).le)) q0 q1 hP
  have hεt0 : 0 < ε * t := by positivity
  have hm2 : |((m + 1 : ℕ) : ℝ) - w| ≤ 5 * r * ε * t := hm.trans (by nlinarith)
  have big : ∀ X : ℝ, 0 ≤ X → 0 ≤ ((r + 1) * C₂ + (r + 3) * C₂ + 4 * C₁) * ε * X := fun X hX => by positivity
  have cor := fun i => hcor n t d ρ a b w P (by omega) (m+1) (K i) hm2 (f2 i)
  have heq : ∑ i, K i + t = m + 1 := by
    by_contra hne
    have hlt : ∑ i, K i + t < m + 1 := lt_of_le_of_ne f1 hne
    let i₀ : Fin r := ⟨0, by omega⟩
    have hsum : ∑ i, Function.update K i₀ (K i₀ + 1) i + t ≤ m + 1 := by
      rw [← add_sum_erase univ _ (mem_univ i₀), Function.update_self,
        sum_congr rfl (g := K) (fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)])]
      rw [← add_sum_erase univ _ (mem_univ i₀)] at hlt
      have e : ∑ x ∈ univ.erase i₀, K x = (univ.erase i₀).sum K := rfl
      omega
    have h5 := (ball_rows (d := d) hmn hsum).le'
    rw [← mul_prod_erase univ _ (mem_univ i₀), Function.update_self,
      prod_congr (s₁ := univ.erase i₀) rfl (fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)])] at h5
    rw [← mul_prod_erase univ _ (mem_univ i₀)] at f3
    have hQ : 0 ≤ ∏ i ∈ univ.erase i₀, ((ball n d (m+1) (K i)).card : ℝ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
    have h6 := mul_le_mul_of_nonneg_right (cor i₀).2.2.2.2.1 hQ
    have h7 : (1 + c / 4) * ((1 - (r + 1) * (C₂ * ε)) * (Om r n t d : ℝ)) ≤ Om r n t d := by
      refine le_trans (mul_le_mul_of_nonneg_left f3 (by positivity)) (le_trans (le_of_eq ?_) (h6.trans h5))
      ring
    have h8 : (r + 1) * (C₂ * ε) ≤ c / 32 := by linarith
    have h9 : 1 < (1 + c / 4) * (1 - (r + 1) * (C₂ * ε)) := by nlinarith
    have h10 := mul_lt_mul_of_pos_right h9 O0
    linarith
  refine ⟨m + 1, K, hmn, hm2.trans ?_, fun i => (f2 i).trans ?_, heq, le_trans (mul_le_mul_of_nonneg_right ?_ O0.le) f3, fun i => ?_⟩
  · linarith [big t ht0.le]
  · linarith [big t ht0.le]
  · have : 0 ≤ (5 * r + (r + 3) * C₂ + 4 * C₁) * ε := by positivity
    linarith
  · have h5 := dd_tri (D i) (lift n d (m+1) (S i)) (ball n d (m+1) (K i))
    have h6 := hSD i
    have h7 := f4 i
    have hB0 : (0:ℝ) ≤ (ball n d (m+1) (K i)).card := Nat.cast_nonneg _
    have hD0 : (0:ℝ) ≤ (D i).card := Nat.cast_nonneg _
    have h8 := card_le_dd (D i) (ball n d (m+1) (K i))
    have e6 : C₁ * ε ≤ 1 / 4 := by linarith
    have e7 : (r + 3) * (C₂ * ε) ≤ 1 := by linarith
    have h9 : C₁ * ε * ((D i).card : ℝ) ≤ 1 / 4 * (D i).card := by gcongr
    have h10 : (r + 3) * (C₂ * ε) * ((ball n d (m+1) (K i)).card : ℝ) ≤ 1 * (ball n d (m+1) (K i)).card := by gcongr
    have h11 : ((D i).card : ℝ) ≤ 4 * (ball n d (m+1) (K i)).card := by linarith
    have h12 : C₁ * ε * ((D i).card : ℝ) ≤ C₁ * ε * (4 * (ball n d (m+1) (K i)).card) := by gcongr
    have : 0 ≤ (5 * r + (r + 1) * C₂) * ε * ((ball n d (m+1) (K i)).card : ℝ) := by positivity
    linarith

end LargeT
