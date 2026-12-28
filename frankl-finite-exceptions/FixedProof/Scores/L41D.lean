module

public import FixedProof.Scores.L41C

@[expose] public section

/-! # Lemma 41 for shifted feasible families -/

open Finset
open scoped BigOperators Classical Pointwise

namespace Last

variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- the clip `b L` as an integer -/
def BL (r L : ℕ) : ℤ := (((r - 1) * L : ℕ) : ℤ)

/-- the row of rank `0` and the row at the cutoff, as a pair of orders -/
theorem Cut.bridge (c : Cut r n t u d m K h η F) (hη : 5 * r ^ 2 * η ≤ 1) {L : ℕ} (hL : 1 ≤ L) (hLm : 12 * r ^ 3 * L ≤ m)
    (G : ℤ → Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℝ) :
    avg n m (fun σ => G (cutoff r m d K L F σ) (atCut r m d K L F σ ∩ IU n m) (atCut r m d K L F σ ∩ OV n m) (chain m d σ K ∩ IU n m) (chain m d σ K ∩ OV n m)) =
      E2 (IU n m) (OV n m) fun w w' => G (co (famT n m (BL r L) L F) K ((d : ℤ) - K) (BL r L) L w w') (XT (famT n m (BL r L) L F) K ((d : ℤ) - K) (BL r L) L w w')
        (YT (famT n m (BL r L) L F) K ((d : ℤ) - K) (BL r L) L w w') (w.im (pI (IU n m) K 0)) (w'.im (pO (OV n m) ((d : ℤ) - K) 0)) := by
  have hn : NumO r (IU n m).card (OV n m).card (BL r L) L K ((d : ℤ) - K) (p1 r) (RR r L) := (c.numO hη hL hLm).1
  have hmn : m ≤ n := by have := c.hdm; omega
  have hB : (0 : ℤ) ≤ BL r L := by unfold BL; positivity
  have R0 : (0 : ℤ) ≤ RR r L := by unfold RR; positivity
  have hBL : (L : ℤ) ≤ BL r L := hn.LB.2
  have hK' : BL r L ≤ K := by
    have := hn.toNum.room.one (j := -BL r L) (l := 0) (by rw [abs_neg, abs_of_nonneg hB]; linarith) (by simpa using by linarith)
    linarith [this.1]
  have hK : (r - 1) * L ≤ K := by unfold BL at hK'; exact_mod_cast hK'
  have hd' : (K : ℤ) + L ≤ d := by have := hn.e1; linarith
  have hd : K + L ≤ d := by exact_mod_cast hd'
  refine avg_E2 hmn _ _ fun σ => ?_
  have T : cutoff r m d K L F σ.1 = co (famT n m (BL r L) L F) K ((d : ℤ) - K) (BL r L) L (wU hmn σ) (wV hmn σ) := cutoff_co (F := F) hmn σ hK hd
  obtain ⟨t1, t2⟩ := co_mem (f := famT n m (BL r L) L F) hn.toNum.room (wU hmn σ) (wV hmn σ)
  have k1 := chain_parts (K := K) (d := d) hmn σ (l := co (famT n m (BL r L) L F) K ((d : ℤ) - K) (BL r L) L (wU hmn σ) (wV hmn σ)) (by linarith) (by linarith)
  have k2 := chain_parts (K := K) (d := d) hmn σ (l := 0) (by linarith) (by linarith [(Nat.cast_nonneg L : (0 : ℤ) ≤ L)])
  have r0 : rank K 0 = K := by simp [rank]
  rw [r0] at k2
  unfold atCut
  rw [T, k1, k2]
  obtain ⟨p1, p2⟩ := union_parts (n := n) (m := m) (Od.im_sub (wU hmn σ) (pI _ K (co (famT n m (BL r L) L F) K ((d : ℤ) - K) (BL r L) L (wU hmn σ) (wV hmn σ))))
    (Od.im_sub (wV hmn σ) (pO _ ((d : ℤ) - K) (co (famT n m (BL r L) L F) K ((d : ℤ) - K) (BL r L) L (wU hmn σ) (wV hmn σ))))
  obtain ⟨p3, p4⟩ := union_parts (n := n) (m := m) (Od.im_sub (wU hmn σ) (pI _ K 0)) (Od.im_sub (wV hmn σ) (pO _ ((d : ℤ) - K) 0))
  rw [p1, p2, p3, p4]; rfl

theorem lin_parts (c : Fin n → ℝ) (X : Finset (Fin n)) : lin c X = zs c (X ∩ IU n m) (X ∩ OV n m) := by
  unfold lin zs
  rw [← sum_union (disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right disjoint_compl_right)), ← inter_union_distrib_left,
    union_compl, inter_univ]

/-- the vector `c⁰` of §9 for the cutoff -/
noncomputable def cvec (r m d K L : ℕ) (F : Finset (Finset (Fin n))) : Fin n → ℝ := proj m (fun σ => (cutoff r m d K L F σ : ℝ)) (start n m d K)

theorem num41 {r m D L a h B M E : ℝ} (hr : 3 ≤ r) (hm : 0 < m) (hD : 0 < D) (hL : 1 ≤ L) (ha : 0 ≤ a) (hh : 0 ≤ h) (B0 : 0 ≤ B) (hB : B ≤ r * L)
    (hM : 0.99 * m ≤ M) (hE : 0 ≤ E) :
    (1 + 1 / 10) * (11 / 20) ^ 2 * E + (1 + 1 / (1 / 10)) * ((r - 1) * a + 4 * (4 * r * h) * D + (r - 1) * (64 * D ^ 2 / ((1 / (4 * r)) ^ 4 * M))) ^ 2 +
      (1 + 1 / 10) * (43072 * r ^ 2 * D ^ 2 * (D + B) * (1 / ((1 / (4 * r)) ^ 4 * m) + 2 / (1 / (4 * r) * m))) ≤
    1 / 3 * E + 11 * (r * a + 16 * r * h * D + 2 ^ 15 * r ^ 5 * D ^ 2 / m) ^ 2 + 2 ^ 26 * r ^ 7 * D ^ 2 * (D + L) / m := by
  have r0 : 0 < r := by linarith
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have x1 : (r - 1) * (64 * D ^ 2 / ((1 / (4 * r)) ^ 4 * M)) ≤ 2 ^ 15 * r ^ 5 * D ^ 2 / m := by
    have e : (r - 1) * (64 * D ^ 2 / ((1 / (4 * r)) ^ 4 * M)) = (r - 1) * (16384 * r ^ 4 * D ^ 2) / M := by field_simp; ring
    rw [e, div_le_div_iff₀ M0 hm]
    have y : (r - 1) * (16384 * r ^ 4 * D ^ 2) ≤ r * (16384 * r ^ 4 * D ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc _ ≤ r * (16384 * r ^ 4 * D ^ 2) * m := mul_le_mul_of_nonneg_right y hm.le
      _ = 16384 * r ^ 5 * D ^ 2 * m := by ring
      _ ≤ 16384 * r ^ 5 * D ^ 2 * (2 * M) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have x2 : 1 / ((1 / (4 * r)) ^ 4 * m) + 2 / (1 / (4 * r) * m) ≤ 512 * r ^ 4 / m := by
    have e : 1 / ((1 / (4 * r)) ^ 4 * m) + 2 / (1 / (4 * r) * m) = (256 * r ^ 4 + 8 * r) / m := by field_simp; ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hm.le
    have : (27 : ℝ) ≤ r ^ 3 := by have := pow_le_pow_left₀ (by norm_num) hr 3; linarith
    nlinarith
  have x3 : D + B ≤ r * (D + L) := by nlinarith
  have DB : 0 ≤ D + B := by linarith
  have DL : 0 ≤ D + L := by linarith
  have z1 : (r - 1) * a + 4 * (4 * r * h) * D + (r - 1) * (64 * D ^ 2 / ((1 / (4 * r)) ^ 4 * M)) ≤ r * a + 16 * r * h * D + 2 ^ 15 * r ^ 5 * D ^ 2 / m := by
    nlinarith
  have z0 : 0 ≤ (r - 1) * a + 4 * (4 * r * h) * D + (r - 1) * (64 * D ^ 2 / ((1 / (4 * r)) ^ 4 * M)) := by
    have : 0 ≤ r - 1 := by linarith
    positivity
  have z2 := pow_le_pow_left₀ z0 z1 2
  have z3 : 43072 * r ^ 2 * D ^ 2 * (D + B) * (1 / ((1 / (4 * r)) ^ 4 * m) + 2 / (1 / (4 * r) * m)) ≤ 43072 * r ^ 2 * D ^ 2 * (r * (D + L)) * (512 * r ^ 4 / m) := by
    gcongr
  have z4 : 43072 * r ^ 2 * D ^ 2 * (r * (D + L)) * (512 * r ^ 4 / m) = 22052864 * (r ^ 7 * D ^ 2 * (D + L) / m) := by ring
  have z5 : 0 ≤ r ^ 7 * D ^ 2 * (D + L) / m := by positivity
  have z6 : 2 ^ 26 * r ^ 7 * D ^ 2 * (D + L) / m = 67108864 * (r ^ 7 * D ^ 2 * (D + L) / m) := by ring
  rw [z4] at z3
  rw [z6]
  norm_num at z2 z3 ⊢
  linarith

set_option maxHeartbeats 1000000 in
/-- **Lemma 41** for shifted feasible families. `D` bounds the twelfth moment of the cutoff and `‖c⁰‖`. -/
theorem Cut.lemma41 (c : Cut r n t u d m K h η F) (hη : 5 * r ^ 2 * η ≤ 1) {L : ℕ} (hL : 1 ≤ L) (hLm : 12 * r ^ 3 * L ≤ m) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)| ^ 12) ≤ D ^ 12) (hQ : normSq (cvec r m d K L F) ≤ D ^ 2) :
    avg n m (fun σ => (partnerMean r m d K L F (atCut r m d K L F σ) - lin (cvec r m d K L F) (atCut r m d K L F σ)) ^ 2) ≤
      1 / 3 * avg n m (fun σ => ((cutoff r m d K L F σ : ℝ) - lin (cvec r m d K L F) (atCut r m d K L F σ)) ^ 2) +
        11 * (r * |avg n m fun σ => (cutoff r m d K L F σ : ℝ)| + 16 * r * h * D + 2 ^ 15 * r ^ 5 * D ^ 2 / m) ^ 2 +
          2 ^ 26 * r ^ 7 * D ^ 2 * (D + L) / m := by
  have hn : NumO r (IU n m).card (OV n m).card (BL r L) L K ((d : ℤ) - K) (p1 r) (RR r L) := (c.numO hη hL hLm).1
  have hUV := (c.numO hη hL hLm).2
  have hmn : m ≤ n := by have := c.hdm; omega
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast c.hr
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLm' : 12 * (r : ℝ) ^ 3 * L ≤ m := by exact_mod_cast hLm
  have m2 : (300 : ℝ) ≤ m := by
    have : (3 : ℝ) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) r3 3
    nlinarith
  have m1 : 1 < m := by exact_mod_cast (by linarith : (1 : ℝ) < m)
  have rη := c.hη
  have η1 : η ≤ 1 / 100 := by nlinarith [c.hh.trans_le c.hhη]
  have hN := c.hN
  have Nm : (0.99 : ℝ) * m ≤ (n - m : ℕ) := by rw [Nat.cast_sub hmn]; nlinarith
  have N1 : 1 < n - m := by exact_mod_cast (by linarith : (1 : ℝ) < (n - m : ℕ))
  have cU : (IU n m).card = m := card_IU hmn
  have cV : (OV n m).card = n - m := card_OV hmn
  have hB : (0 : ℤ) ≤ BL r L := by unfold BL; positivity
  have nest : Nest (OV n m) (BL r L) L (famT n m (BL r L) L F) := famT_nest c.shifted hB (by positivity)
  have br := fun G => c.bridge hη hL hLm G
  set f := famT n m (BL r L) L F with hf
  set p := cvec r m d K L F with hp
  have pc : Centred m p := proj_centred (by omega) (by omega)
  have sub : ∀ I : Finset (Fin n), ∑ x ∈ I, p x ^ 2 ≤ D ^ 2 := fun I =>
    (sum_le_sum_of_subset_of_nonneg (subset_univ I) fun _ _ _ => sq_nonneg _).trans hQ
  have hd : Score (IU n m) (OV n m) p (D ^ 2) := ⟨pc.1, pc.2, sub _, sub _⟩
  have D0 : 0 < D := by linarith
  have hQD : √(D ^ 2) ≤ D := by rw [Real.sqrt_sq D0.le]
  obtain ⟨ρ, h0, h1, hk, hc, hc', t1, t2⟩ := c.row_shares hη
  have hKd := c.hKd
  have eN : ((d : ℤ) - K).toNat = d - K := by omega
  have hz := hn.siz (by rw [cU]; omega) hUV
  have cs1 : (start n m d K ∩ inside n m).card = K ∧ (start n m d K \ inside n m).card = d - K ∧ 0 < K ∧ K < m ∧ 0 < d - K ∧ d - K < n - m := by
    have hβ := hz.hβ
    have z : |(0 : ℤ)| ≤ BL r L := by simpa using hB
    have pos : ∀ x : ℝ, 1 ≤ 2 / (p1 r * (IU n m).card) * x → 0 < x := fun x hx => by
      by_contra hc; have := mul_nonpos_of_nonneg_of_nonpos hβ.le (not_lt.1 hc); linarith
    have k1 := pos _ (hz.b1 0 z)
    have k2 := pos _ (hz.b2 0 z)
    have k3 := pos _ (hz.b3 0 z)
    have k4 := pos _ (hz.b4 0 z)
    rw [cU] at k2; rw [cV] at k4
    have cd : ((d - K : ℕ) : ℝ) = d - K := Nat.cast_sub hKd
    push_cast at k1 k2 k3 k4
    have j1 : 0 < K := by exact_mod_cast (by linarith : (0 : ℝ) < K)
    have j2 : K < m := by exact_mod_cast (by linarith : (K : ℝ) < m)
    have j3 : 0 < d - K := by exact_mod_cast (by rw [cd]; linarith : (0 : ℝ) < (d - K : ℕ))
    have j4 : d - K < n - m := by exact_mod_cast (by rw [cd]; linarith : ((d - K : ℕ) : ℝ) < (n - m : ℕ))
    have i1 : (start n m d K ∩ inside n m).card = K := by rw [start_inter, if_pos hKd, card_inside (by omega)]; omega
    have i2 : (start n m d K \ inside n m).card = d - K := by rw [start_sdiff, card_seg' (by omega)]; omega
    exact ⟨i1, i2, j1, j2, j3, j4⟩
  obtain ⟨s1, s2, K0, Km, d0, dN⟩ := cs1
  have mom := br fun T _ _ _ _ => |(T : ℝ)| ^ 12
  rw [mom] at hD
  have mean := br fun T _ _ _ _ => (T : ℝ)
  have orth : ∀ a e e', E2 (IU n m) (OV n m) (fun w w' => ((co f K ((d : ℤ) - K) (BL r L) L w w' : ℝ) - avg n m (fun σ => (cutoff r m d K L F σ : ℝ)) -
      rw' K ((d : ℤ) - K) 0 (zs p) w w') * rw' K ((d : ℤ) - K) 0 (aff a e e') w w') = 0 := by
    intro a e e'
    have k := proj_orth (T := fun σ => (cutoff r m d K L F σ : ℝ)) m1 N1 hKd (by rw [s1]; exact (vfac_pos K0 Km).ne') (by rw [s2]; exact (vfac_pos d0 dN).ne') a e e'
    have k' := br fun T _ _ X Y => ((T : ℝ) - avg n m (fun σ => (cutoff r m d K L F σ : ℝ)) - zs p X Y) * aff a e e' X Y
    simp only [← lin_parts] at k'
    exact k'.symm.trans k
  have b1 : ∀ j, Lev.cf (IU n m).card (K : ℤ).toNat (K : ℤ).toNat j ≤ ρ ^ j := by rw [cU, Int.toNat_natCast]; exact hc
  have b2 : ∀ j, Lev.cf (OV n m).card ((d : ℤ) - K).toNat ((d : ℤ) - K).toNat j ≤ ρ ^ j := by rw [cV, eN]; exact hc'
  have b3 : |((r : ℝ) - 1) * (((K : ℤ) : ℝ) / ((IU n m).card - ((K : ℤ) : ℝ))) - 1| ≤ 4 * r * h := by rw [cU, Int.cast_natCast]; exact t1
  have b4 : |((r : ℝ) - 1) * ((((d : ℤ) - K : ℤ) : ℝ) / ((OV n m).card - (((d : ℤ) - K : ℤ) : ℝ))) - 1| ≤ 4 * r * h := by rw [cV]; push_cast; exact t2
  have U0 : 0 < (IU n m).card := by rw [cU]; omega
  have V0 : 0 < (OV n m).card := by rw [cV]; omega
  have key := Last.lemma41 nest hn hUV U0 V0 hD1 hD hd hQD hz h0 h1 b1 b2 b3 b4 mean orth hk (by norm_num) (by norm_num) (s := 1 / 10) (by norm_num)
  have e1 : ∀ X, partnerMean r m d K L F X = FF r (IU n m) (OV n m) f K ((d : ℤ) - K) (BL r L) L (X ∩ IU n m) (X ∩ OV n m) := fun X => rfl
  have g1 : avg n m (fun σ => (partnerMean r m d K L F (atCut r m d K L F σ) - lin p (atCut r m d K L F σ)) ^ 2) = _ :=
    (congrArg (avg n m) (funext fun σ => by rw [e1, lin_parts (m := m) p])).trans
      (br fun T X Y _ _ => (FF r (IU n m) (OV n m) f K ((d : ℤ) - K) (BL r L) L X Y - zs p X Y) ^ 2)
  have g2 : avg n m (fun σ => ((cutoff r m d K L F σ : ℝ) - lin p (atCut r m d K L F σ)) ^ 2) = _ :=
    (congrArg (avg n m) (funext fun σ => by rw [lin_parts (m := m) p])).trans (br fun T X Y _ _ => ((T : ℝ) - zs p X Y) ^ 2)
  rw [n2_sq, n2_sq] at key
  rw [g1, g2]
  have m0 : (0 : ℝ) < m := by linarith
  have cb : ((BL r L : ℤ) : ℝ) ≤ r * L := by
    unfold BL; push_cast [Nat.cast_sub (show 1 ≤ r by have := c.hr; omega)]; nlinarith
  have hmin : (0.99 : ℝ) * m ≤ (min m (OV n m).card : ℕ) := by
    rw [cV, Nat.cast_min]; exact le_min (by linarith) Nm
  have E0 : 0 ≤ E2 (IU n m) (OV n m) fun w w' => ((co f K ((d : ℤ) - K) (BL r L) L w w' : ℝ) - zs p (XT f K ((d : ℤ) - K) (BL r L) L w w') (YT f K ((d : ℤ) - K) (BL r L) L w w')) ^ 2 :=
    E2_nonneg fun _ _ => sq_nonneg _
  have B0 : (0 : ℝ) ≤ (BL r L : ℤ) := Int.cast_nonneg hB
  refine key.trans ?_
  rw [cU]
  simp only [p1]
  generalize E2 (IU n m) (OV n m) _ = E at E0 ⊢
  generalize ((BL r L : ℤ) : ℝ) = B at B0 cb ⊢
  generalize ((min m (OV n m).card : ℕ) : ℝ) = M at hmin ⊢
  exact num41 r3 m0 D0 L1 (abs_nonneg _) c.hh.le B0 cb hmin E0

end Last
