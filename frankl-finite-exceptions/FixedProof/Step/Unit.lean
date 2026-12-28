module

public import FixedProof.Step.Bad

@[expose] public section

/-! Proposition 36 for bounded `S`: two nonempty slabs are impossible. -/
open Finset
open scoped BigOperators Pointwise

namespace Last

theorem choose_step {M p i : ℕ} (h : 4 * p ≤ 3 * M) : (M + i).choose p ≤ 4 ^ i * M.choose p := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : (M + i + 1).choose p * (M + i + 1 - p) = (M + i).choose p * (M + i + 1) := (Nat.choose_mul_succ_eq (M + i) p).symm
    have h1 : M + i + 1 ≤ 4 * (M + i + 1 - p) := by omega
    have h2 : 0 < M + i + 1 - p := by omega
    have h3 : (M + i + 1).choose p ≤ 4 * (M + i).choose p := by
      refine Nat.le_of_mul_le_mul_right ?_ h2
      calc _ = (M + i).choose p * (M + i + 1) := e
        _ ≤ (M + i).choose p * (4 * (M + i + 1 - p)) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    calc _ ≤ 4 * (M + i).choose p := h3
      _ ≤ 4 * (4 ^ i * M.choose p) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- one selected label in the inner slab and none in the outer one -/
theorem choose_ge {m N a b p k r : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) (hb : b ≤ N) (hp : 1 ≤ p) (h1 : 4 * p ≤ 3 * (m - a)) (h2 : 4 * k ≤ 3 * (N - b)) (h3 : m ≤ 2 * r * p) :
    m.choose p * N.choose k ≤ 2 * r * 4 ^ (a + b) * ((m - a).choose (p - 1) * (N - b).choose k) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + a := ⟨m - a, by omega⟩
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + b := ⟨N - b, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h1 h2 ⊢; rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  have g1 : (M + 1 + i).choose (q + 1) ≤ 4 ^ i * (M + 1).choose (q + 1) := choose_step (by omega)
  have g2 := choose_step (i := b) h2
  have g3 : (M + 1).choose (q + 1) ≤ 2 * r * M.choose q := by
    have e := Nat.add_one_mul_choose_eq M q
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos q)
    calc _ = (M + 1) * M.choose q := e.symm
      _ ≤ (2 * r * (q + 1)) * M.choose q := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * r * M.choose q * (q + 1) := by ring
  rw [show M + (i + 1) = M + 1 + i by ring]
  calc _ ≤ (4 ^ i * (2 * r * M.choose q)) * (4 ^ b * N'.choose k) := Nat.mul_le_mul (g1.trans (Nat.mul_le_mul_left _ g3)) g2
    _ = 2 * r * 4 ^ (i + b) * (M.choose q * N'.choose k) := by rw [pow_add]; ring
    _ ≤ _ := by gcongr <;> omega

variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- the number of the sets of rank `p` with the trace `{x₀}` on a set of labels -/
theorem card_trace {p a b : ℕ} (hmn : m ≤ n) (ha : 1 ≤ a) (ham : a ≤ m) (hb : m + b ≤ n) (hp : 1 ≤ p) (hpd : p ≤ d) (x₀ : Fin n) (hx : x₀.val + 1 = m) :
    (((m - a).choose (p - 1) * (n - m - b).choose (d - p) : ℕ) : ℝ) / n.choose d ≤
      pr n d (fun X => (X ∩ inside n m).card = p ∧ X ∩ seg n (m - a) m = {x₀} ∧ X ∩ seg n m (m + b) = ∅) := by
  classical
  unfold pr
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  have c1 : (seg n 0 (m - a)).card = m - a := by rw [card_seg'' (by omega)]; omega
  have c2 : (seg n (m + b) n).card = n - m - b := by rw [card_seg'' le_rfl]; omega
  rw [← c1, ← c2, ← card_powersetCard, ← card_powersetCard, ← card_product]
  have hx0 : x₀ ∈ seg n (m - a) m := by rw [mem_seg]; omega
  refine card_le_card_of_injOn (fun q => insert x₀ (q.1 ∪ q.2)) ?_ ?_
  · rintro ⟨A, B⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := h
    have mA : ∀ x ∈ A, x.val < m - a := fun x hx => (mem_seg.mp (a1 hx)).2
    have mB : ∀ x ∈ B, m + b ≤ x.val := fun x hx => (mem_seg.mp (b1 hx)).1
    have nA : x₀ ∉ A := fun h => by have := mA _ h; omega
    have nB : x₀ ∉ B := fun h => by have := mB _ h; omega
    have dAB : Disjoint A B := disjoint_left.mpr fun x h1 h2 => by have := mA _ h1; have := mB _ h2; omega
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem (by simp [nA, nB]), card_union_of_disjoint dAB]; omega
    · have : insert x₀ (A ∪ B) ∩ inside n m = insert x₀ A := by
        ext x; simp only [mem_inter, mem_insert, mem_union, mem_inside]
        constructor
        · rintro ⟨h | h | h, h'⟩ <;> [exact .inl h; exact .inr h; (have := mB _ h; omega)]
        · rintro (rfl | h) <;> [exact ⟨.inl rfl, by omega⟩; exact ⟨.inr (.inl h), by have := mA _ h; omega⟩]
      rw [this, card_insert_of_notMem nA]; omega
    · ext x; simp only [mem_inter, mem_insert, mem_union, mem_seg, mem_singleton]
      constructor
      · rintro ⟨h | h | h, h'⟩ <;> [exact h; (have := mA _ h; omega); (have := mB _ h; omega)]
      · rintro rfl; exact ⟨.inl rfl, by omega⟩
    · rw [eq_empty_iff_forall_notMem]; intro x; simp only [mem_inter, mem_insert, mem_union, mem_seg]
      rintro ⟨h | h | h, h'⟩ <;> [(rw [h] at h'; omega); (have := mA _ h; omega); (have := mB _ h; omega)]
  · rintro ⟨A, B⟩ h ⟨A', B'⟩ h' e
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h h' e
    have back : ∀ A B : Finset (Fin n), A ⊆ seg n 0 (m - a) → B ⊆ seg n (m + b) n →
        (insert x₀ (A ∪ B)).filter (fun x => x.val < m - a) = A ∧ (insert x₀ (A ∪ B)).filter (fun x => m + b ≤ x.val) = B := fun A B h1 h2 => by
      constructor <;> ext x <;> simp only [mem_filter, mem_insert, mem_union]
      · constructor
        · rintro ⟨h | h | h, h'⟩ <;> [(rw [h] at h'; omega); exact h; (have := mem_seg.mp (h2 h); omega)]
        · exact fun h => ⟨.inr (.inl h), (mem_seg.mp (h1 h)).2⟩
      · constructor
        · rintro ⟨h | h | h, h'⟩ <;> [(rw [h] at h'; omega); (have := mem_seg.mp (h1 h); omega); exact h]
        · exact fun h => ⟨.inr (.inr h), (mem_seg.mp (h2 h)).1⟩
    have r1 := back A B h.1.1 h.2.1
    have r2 := back A' B' h'.1.1 h'.2.1
    rw [Prod.mk.injEq]
    exact ⟨by rw [← r1.1, e, r2.1], by rw [← r1.2, e, r2.2]⟩

theorem Cut.sizes_R (c : Cut r n t u d m K h η F) {R : ℕ} (hR : (R : ℝ) * HH h m ≤ 1) : 100 * r * (R : ℝ) ≤ m := by
  have m0 := c.m0'; have H0 := c.HH0; have r3 := c.r3
  have p0 := c.P0
  have h1 : (R : ℝ) ≤ √(m : ℝ) := by
    have h2 : (R : ℝ) * (1 / √(m : ℝ)) ≤ 1 := le_trans (by gcongr; exact c.P_le_HH) hR
    rwa [mul_one_div, div_le_one p0] at h2
  have h3 : 100 * (r : ℝ) ≤ √(m : ℝ) := Real.le_sqrt_of_sq_le (by have := c.m_big; linarith)
  calc _ ≤ √(m : ℝ) * √(m : ℝ) := by gcongr
    _ = m := c.P_sq

set_option maxHeartbeats 1000000 in
/-- Two nonempty slabs are impossible if they have at most `R` labels and the errors in (11.1) are small compared with `4 ^ (-R)`. -/
theorem Cut.two_labels (c : Cut r n t u d m K h η F) (hs : 1000000 * r * η ≤ 1) {a b R : ℕ} {ν : ℤ} {e : ℝ} (ha : a ≤ m) (hb : m + b ≤ n)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hR : a + b ≤ R) (hν : ((a : ℝ) - b) / r = ν) (hRH : (R : ℝ) * HH h m ≤ 1)
    (bad : ∀ j : ℤ, |j| ≤ R → pr n d (fun X => (X ∩ inside n m).card = rank K j ∧ Bad r m K a b F 1 X) ≤ weight n d m K * e)
    (he : 4 * r * 4 ^ R * e < Real.exp (-(2000 * r ^ 2))) : False := by
  classical
  have r3 := c.r3; have W0 := c.W0; have m0 := c.m0'; have hmn := c.mn; have hh := c.hh; have N0 := c.N0'
  have r0 : (0 : ℝ) < r := by linarith
  have sz := c.sizes_R hRH
  have ab : (a : ℝ) + b ≤ R := by exact_mod_cast hR
  have a1 : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hν2 : (a : ℝ) - b = r * ν := by rw [← hν]; field_simp
  have ν1 : |(ν : ℝ)| ≤ R - 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have ν2 : |ν| ≤ R - 1 := by exact_mod_cast ν1
  obtain ⟨j, hj⟩ : ∃ j, j = 1 - ν := ⟨_, rfl⟩
  have j1 : |j| ≤ R := by rw [abs_le] at *; omega
  have j2 : |j - 1| ≤ R := by rw [abs_le] at *; omega
  obtain ⟨g1, g2, g3, g4, _⟩ := c.rank_down hs hRH
  have j1' := abs_le.mp j1; have j2' := abs_le.mp j2
  obtain ⟨p, hp⟩ : ∃ p, p = rank K j := ⟨_, rfl⟩
  have p1 : (p : ℤ) = K + j := by rw [hp]; unfold rank; omega
  have p1' : (p : ℝ) = K + j := by exact_mod_cast p1
  have R1 : (R : ℝ) ≤ m / (100 * r) := by rw [le_div_iff₀ (by positivity)]; linarith
  have R2 : (R : ℝ) ≤ m / 300 := R1.trans (by gcongr; linarith)
  have rη : r * h ≤ 1 / 100 := (mul_le_mul_of_nonneg_left c.hhη r0.le).trans c.hη
  have η1 := c.η1
  have rh0 : 0 < r * h := by positivity
  have t1 : (t : ℝ) ≤ m / 50 := by
    calc (t : ℝ) ≤ (1 + η) * (r * h) * m := c.t_le
      _ ≤ (1 + 1) * (1 / 100) * m := by gcongr; linarith
      _ = _ := by ring
  have t2 : (t : ℝ) + u ≤ (n - m) / 50 := by
    calc (t : ℝ) + u ≤ (1 + η) * (r * h) * (n - m) := c.tu_le
      _ ≤ (1 + 1) * (1 / 100) * (n - m) := by gcongr; linarith
      _ = _ := by ring
  have jR : |(j : ℝ)| ≤ R := by exact_mod_cast j1
  have jR' := abs_le.mp jR
  have hN := c.hN
  have K1 : (K : ℝ) ≤ m / 3 := by
    rw [c.Kr]; have : (m : ℝ) / r ≤ m / 3 := by gcongr
    have : (0 : ℝ) ≤ t / r := by positivity
    linarith
  have K2 : (49 / 50 : ℝ) * (m / r) ≤ K := by
    rw [c.Kr]; have : (t : ℝ) / r ≤ m / 50 / r := by gcongr
    have : (m : ℝ) / 50 / r = 1 / 50 * (m / r) := by ring
    linarith
  have K3 : (d : ℝ) - K ≤ (n - m) / 3 + (n - m) / 150 := by
    rw [c.dKr]; have : ((n : ℝ) - m) / r ≤ (n - m) / 3 := by gcongr
    have : ((t : ℝ) + u) / r ≤ (n - m) / 50 / 3 := by gcongr
    linarith
  have c1 : 4 * p ≤ 3 * (m - a) := by
    have : 4 * (p : ℝ) + 3 * a ≤ 3 * m := by rw [p1']; linarith [show (0 : ℝ) ≤ b by positivity]
    have : 4 * p + 3 * a ≤ 3 * m := by exact_mod_cast this
    omega
  have hpd : p ≤ d := by omega
  have NN := c.N_cast
  have c2 : 4 * (d - p) ≤ 3 * (n - m - b) := by
    have : 4 * ((d : ℝ) - p) + 3 * b ≤ 3 * (n - m) := by rw [p1']; nlinarith
    rw [← NN, ← Nat.cast_sub hpd] at this
    have : 4 * (d - p) + 3 * b ≤ 3 * (n - m) := by exact_mod_cast this
    omega
  have c3 : m ≤ 2 * r * p := by
    have h1 : (m : ℝ) / (100 * r) = 1 / 100 * (m / r) := by field_simp
    have h2 : (1 / 2 : ℝ) * (m / r) ≤ p := by
      have : (0 : ℝ) < m / r := by positivity
      rw [p1']; linarith
    have : (m : ℝ) ≤ 2 * r * p := by
      calc (m : ℝ) = 2 * r * (1 / 2 * (m / r)) := by field_simp
        _ ≤ _ := by gcongr
    exact_mod_cast this
  have hp0 : 1 ≤ p := by
    by_contra h0
    have : p = 0 := by omega
    rw [this, mul_zero] at c3; have := c.m0; omega
  obtain ⟨x₀, hx⟩ : ∃ x : Fin n, x.val + 1 = m := ⟨⟨m - 1, by omega⟩, by simp only; omega⟩
  obtain ⟨y₀, hy⟩ : ∃ y : Fin n, y.val = m := ⟨⟨m, by omega⟩, rfl⟩
  let G : Finset (Fin n) → Prop := fun X => (X ∩ inside n m).card = p ∧ X ∩ seg n (m - a) m = {x₀} ∧ X ∩ seg n m (m + b) = ∅
  have low := card_trace (d := d) hmn ha1 ha hb hp0 hpd x₀ hx
  have W : weight n d m p ≤ 2 * r * 4 ^ R * pr n d G := by
    have h1 := choose_ge (r := r) (N := n - m) (k := d - p) ha1 ha (by omega) hp0 c1 c2 c3
    unfold weight; rw [ite_eq_left hpd]
    calc _ ≤ ((2 * r * 4 ^ (a + b) * ((m - a).choose (p - 1) * (n - m - b).choose (d - p)) : ℕ) : ℝ) / n.choose d := by gcongr
      _ = 2 * r * 4 ^ (a + b) * ((((m - a).choose (p - 1) * (n - m - b).choose (d - p) : ℕ) : ℝ) / n.choose d) := by push_cast; ring
      _ ≤ 2 * r * 4 ^ R * pr n d G := by
          gcongr
          norm_num
  have x0P : x₀ ∈ seg n (m - a) m := by rw [mem_seg]; omega
  have y0Q : y₀ ∈ seg n m (m + b) := by rw [mem_seg]; omega
  have GX : ∀ X, G X → x₀ ∈ X ∧ y₀ ∉ X := fun X hX =>
    ⟨(mem_inter.mp (hX.2.1 ▸ mem_singleton_self x₀ : x₀ ∈ X ∩ seg n (m - a) m)).1, fun h => by
      have : y₀ ∈ X ∩ seg n m (m + b) := mem_inter.mpr ⟨h, y0Q⟩
      rw [hX.2.2] at this; simp at this⟩
  have acc : pr n d (fun X => G X ∧ X ∈ F) ≤ weight n d m K * e := by
    refine le_trans ?_ (bad (j - 1) j2)
    have := pr_exchange (d := d) (P := {x₀}) (Q := {y₀}) (G := fun X => G X ∧ X ∈ F)
      (G' := fun X => (X ∩ inside n m).card = rank K (j - 1) ∧ Bad r m K a b F 1 X) (α := 1) (β := 1) (fun X _ hX => ?_) (fun X _ hX x hx' y hy' hxX hyX => ?_) fun X _ _ => ?_
    · linarith
    · obtain ⟨h1, h2⟩ := GX X hX.1
      rw [inter_singleton_of_mem h1, sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr h2)]; simp
    · rw [mem_singleton] at hx' hy'; subst hx' hy'
      have k1 := exch_card (S := inside n m) hxX hyX
      have k2 := exch_card (S := seg n (m - a) m) hxX hyX
      have k3 := exch_card (S := seg n m (m + b)) hxX hyX
      rw [ite_eq_left (mem_inside.mpr (by omega)), ite_eq_right (by rw [mem_inside]; omega), hX.1.1] at k1
      rw [ite_eq_left x0P, ite_eq_right (by rw [mem_seg]; omega), hX.1.2.1, card_singleton] at k2
      rw [ite_eq_right (by rw [mem_seg]; omega), ite_eq_left y0Q, hX.1.2.2, card_empty] at k3
      refine ⟨by unfold rank; omega, .inl ⟨c.shifted X hX.2 x y (Fin.lt_def.mpr (by omega)) hxX hyX, ?_⟩⟩
      have k1' : (((insert y (X.erase x)) ∩ inside n m).card : ℝ) + 1 = p := by exact_mod_cast k1
      have k2' : (insert y (X.erase x) ∩ seg n (m - a) m).card = 0 := by omega
      have k3' : (insert y (X.erase x) ∩ seg n m (m + b)).card = 1 := by omega
      rw [lin_slab ha, k2', k3', hν]
      have : (j : ℝ) = 1 - ν := by exact_mod_cast hj
      push_cast; linarith
    · have h1 : (({x₀} \ X : Finset (Fin n)).card : ℝ) ≤ 1 := by exact_mod_cast (card_le_card sdiff_subset).trans_eq (card_singleton x₀)
      have h2 : ((X ∩ {y₀}).card : ℝ) ≤ 1 := by exact_mod_cast (card_le_card inter_subset_right).trans_eq (card_singleton y₀)
      nlinarith [show (0 : ℝ) ≤ (({x₀} \ X : Finset (Fin n)).card : ℝ) by positivity, show (0 : ℝ) ≤ ((X ∩ {y₀}).card : ℝ) by positivity]
  have tot : pr n d G ≤ weight n d m K * e + weight n d m K * e := by
    refine le_trans (le_trans (pr_mono fun X _ hX => ?_) (pr_or _ _)) (add_le_add acc (bad j j1))
    by_cases hF : X ∈ F
    · exact .inl ⟨hX, hF⟩
    · refine .inr ⟨hp ▸ hX.1, .inr ⟨hF, ?_⟩⟩
      rw [lin_slab ha, hX.2.1, hX.2.2, hν, hX.1, p1']
      have : (j : ℝ) = 1 - ν := by exact_mod_cast hj
      simp; linarith
  have lowW : Real.exp (-(2000 * r ^ 2)) * weight n d m K ≤ weight n d m p := by
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (abs_nonneg j)
    have iH : (i : ℝ) * HH h m ≤ 1 := le_trans (by have := c.HH0; gcongr; omega) hRH
    have gi := c.rank_down hs iH
    rcases abs_choice j with h | h
    · rw [show p = K + i by omega]; exact gi.2.2.2.2.2.2.1
    · rw [show p = K - i by omega]; exact gi.2.2.2.2.1
  have : 2 * r * 4 ^ R * pr n d G ≤ 2 * r * 4 ^ R * (weight n d m K * e + weight n d m K * e) := by gcongr
  nlinarith

end Last
