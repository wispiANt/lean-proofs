module

public import FixedProof.Exchange.FieldProjection

@[expose] public section

/-! The conditional exchange moments are dominated by projections of the
terminal envelopes appearing in Lemma 40. -/

open Finset
open scoped BigOperators Classical
open Last.Sc

namespace Exchange

private theorem ce_scale {m N : ℕ} (H : Subgroup (PositionGroup m N))
    (c : ℝ) (F : Orders m N → ℝ) (w : Orders m N) :
    ce H (fun v => c * F v) w = c * ce H F w := by
  simp only [ce, ← mul_expect]

set_option maxHeartbeats 1000000 in
theorem moment_envelopes {r m N L : ℕ} {K E : ℤ} {h : ℝ}
    (geom : Geometry r m N L K E h) (f : Test m N) {j : ℤ}
    (hj : j ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) L) (w : Orders m N) :
    let B := (r - 1) * L
    let F := partner r B L K E f
    let T := fun v => -((r : ℝ) - 1) * (cutoff B L K E f v : ℝ)
    let top := valueAt F (K + L) (E + B)
    let P := valueAt (partnerAverage B L K E (fun v => T v ^ 2)) (K + L) (E + B)
    let H := prefixH m N (K + j) (E - j)
    |moment K E j 1 F w| ≤ 4 * r * |ce H (fun v => |swapDir (inLabel m N) top v|) w| ∧
    |moment K E j 2 F w| ≤
      |ce H (fun v => (512 / (m : ℝ)) * P v + 8 * r * swapGam (inLabel m N) top v) w| := by
  intro B F T top P H
  let a := K + j
  let b := E - j
  let A := K + (L : ℤ)
  let C := E + (B : ℤ)
  let X := orderPrefix w.1 a
  let Y := orderPrefix w.2 b
  let rate : ℝ := 2 * X.card * Xᶜ.card / (m : ℝ) ^ 2
  let q : ℝ := ((Yᶜ).card - (orderPrefix (1 : Equiv.Perm (Fin N)) C).card : ℝ) / Yᶜ.card
  let β : ℝ := (Xᶜ.card : ℝ) / (Xᶜ.card + 1)
  have r0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by have := geom.r_ge; omega)
  have r1 : (1 : ℝ) ≤ r := by linarith [show (3 : ℝ) ≤ r by exact_mod_cast geom.r_ge]
  have mpos : 0 < m := (show 0 < 12 * r ^ 3 * L by have := geom.r_ge; have := geom.L_pos; positivity).trans_le geom.room
  have m0 : (0 : ℝ) < m := by exact_mod_cast mpos
  have n0 : (0 : ℝ) < N := by linarith [geom.outside_ge]
  obtain ⟨hj1, hj2⟩ := mem_Ioc.1 hj
  have sizes (u v : ℤ) (u₁ : K - B ≤ u) (u₂ : u ≤ A) (v₁ : E - L ≤ v) (v₂ : v ≤ C) :
      (m : ℝ) ≤ 4 * r * (u : ℝ) ∧ (u : ℝ) ≤ 9 * m / 20 ∧
      (N : ℝ) ≤ 4 * r * (v : ℝ) ∧ (v : ℝ) ≤ 9 * N / 20 :=
    geom.rectangle_sizes u₁ u₂ v₁ v₂
  have base := sizes a b (by dsimp [a]; omega) (by dsimp [a, A]; omega)
    (by dsimp [b]; omega) (by dsimp [b, C]; omega)
  have tops := sizes A C (by dsimp [A]; omega) le_rfl (by dsimp [C]; omega) le_rfl
  have a0 : 0 ≤ a := by
    have hn : (0 : ℝ) ≤ a := by
      by_contra! hh
      linarith [base.1, mul_neg_of_pos_of_neg (show 0 < 4 * (r : ℝ) by positivity) hh]
    exact_mod_cast hn
  have b0 : 0 ≤ b := by
    have hn : (0 : ℝ) ≤ b := by
      by_contra! hh
      linarith [base.2.2.1, mul_neg_of_pos_of_neg (show 0 < 4 * (r : ℝ) by positivity) hh]
    exact_mod_cast hn
  have ha : a ≤ A := by dsimp [a, A]; omega
  have hb : b + 1 ≤ C := by dsimp [b, C]; omega
  have halfA : 2 * A < m := by exact_mod_cast (show (2 : ℝ) * A < m by linarith [tops.2.1])
  have halfC : 2 * C < N := by exact_mod_cast (show (2 : ℝ) * C < N by linarith [tops.2.2.2])
  have room := rectangle_room w a0 b0 ha (show b ≤ C by omega) halfA halfC
  have X0 : X.Nonempty := by
    have e := card_orderPrefix w.1 a0 (show a ≤ m by omega)
    have a' : (0 : ℝ) < a := by
      by_contra! hh
      linarith [base.1, mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * (r : ℝ) by positivity) hh]
    have ai : (0 : ℤ) < a := by exact_mod_cast a'
    exact card_pos.1 (by change 0 < (orderPrefix w.1 a).card; omega)
  have U0 : Xᶜ.Nonempty := card_pos.1 ((Nat.zero_le _).trans_lt room.1)
  have V0 : Yᶜ.Nonempty := card_pos.1 ((Nat.zero_le _).trans_lt room.2)
  have aCard : (X.card : ℝ) = a := by exact_mod_cast card_orderPrefix w.1 a0 (show a ≤ m by omega)
  have bCard : (Y.card : ℝ) = b := by exact_mod_cast card_orderPrefix w.2 b0 (show b ≤ N by omega)
  have CCard : ((orderPrefix (1 : Equiv.Perm (Fin N)) C).card : ℝ) = C := by
    exact_mod_cast card_orderPrefix (1 : Equiv.Perm (Fin N)) (by omega : 0 ≤ C) (by omega : C ≤ N)
  have xc : (Xᶜ.card : ℝ) = m - a := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (show X.card ≤ m by simpa using card_le_univ X), aCard]
  have yc : (Yᶜ.card : ℝ) = N - b := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (show Y.card ≤ N by simpa using card_le_univ Y), bCard]
  have rate_pos : 0 < rate := by
    dsimp [rate]
    have cX : 0 < (X.card : ℝ) := by exact_mod_cast X0.card_pos
    have cU : 0 < (Xᶜ.card : ℝ) := by exact_mod_cast U0.card_pos
    positivity
  have rate_big : 1 ≤ 4 * r * rate := by
    have e : (m : ℝ) / 2 ≤ m - (a : ℝ) := by linarith [base.2.1]
    have mul' := mul_le_mul base.1 e (by linarith : 0 ≤ (m : ℝ) / 2)
      (show 0 ≤ 4 * (r : ℝ) * (a : ℝ) by positivity)
    dsimp [rate]
    rw [aCard, xc, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    nlinarith
  have q_big : (1 / 10 : ℝ) ≤ q := by
    dsimp [q]
    rw [yc, CCard, le_div_iff₀ (by linarith [base.2.2.2])]
    linarith [base.2.2.2, tops.2.2.2, show (0 : ℝ) ≤ b by exact_mod_cast b0]
  have qden : (m : ℝ) / 256 ≤ (Yᶜ.card : ℝ) * q ^ 2 := by
    rw [yc]
    have hN := geom.outside_ge
    have half : (m : ℝ) * (49 / 100) ≤ (N : ℝ) - b := by linarith [base.2.2.2]
    have hq := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 10 : ℝ)) q_big 2
    exact (show (m : ℝ) / 256 ≤ (m * (49 / 100)) * (1 / 10 : ℝ) ^ 2 by linarith).trans
      (mul_le_mul half hq (by positivity) (by linarith))
  have proj (u v : ℤ) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hu : u ≤ A) (hv : v ≤ C) :
      valueAt F u v = ce (prefixH m N u v) top := by
    have field : F = partnerAverage B L K E T := by
      funext X Y
      exact partner_eq_average r B L K E f X Y
    have hproj := terminal_projection hu0 hv0 hu hv halfA halfC T
    change valueAt F u v = ce (prefixH m N u v) (valueAt F A C)
    rw [field]
    exact hproj.symm
  have pos (u v : ℤ) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hu : u ≤ A) (hv : v ≤ C) :
      valueAt (partnerAverage B L K E (fun v => T v ^ 2)) u v =
        ce (prefixH m N u v) P :=
    (terminal_projection hu0 hv0 hu hv halfA halfC (fun v => T v ^ 2)).symm
  have iDir : |localDir (fun W => F W Y) X| ≤
      |ce H (fun v => |swapDir (inLabel m N) top v|) w| := by
    change |localDir (fun W => F W (orderPrefix w.2 b)) (orderPrefix w.1 a)| ≤ _
    rw [local_dir_value, proj a b a0 b0 ha (show b ≤ C by omega), swap_dir_ce]
    exact (abs_ce w).trans (le_abs_self _)
  have a2 : (𝔼 y ∈ Yᶜ, (F X (insert y Y) - F X Y) ^ 2) ≤
      (256 / (m : ℝ)) * ce H P w := by
    have hh := (partner_addition_field (r := r)
      (admissible_nonempty room.1.le room.2.le) room.2 f).2
    dsimp only at hh
    change (𝔼 y : ↥Yᶜ, (F X (insert (y : Fin N) Y) - F X Y) ^ 2) ≤
      valueAt (partnerAverage B L K E (fun v => T v ^ 2)) a b w / ((Yᶜ.card : ℝ) * q ^ 2) at hh
    rw [pos a b a0 b0 ha (show b ≤ C by omega)] at hh
    have e := expect_subtype_value (Yᶜ) (fun y => (F X (insert y Y) - F X Y) ^ 2)
    rw [e] at hh
    have P0 : 0 ≤ ce H P w := by
      unfold ce
      apply expect_nonneg
      intro s _
      exact expect_nonneg fun _ _ => sq_nonneg _
    exact hh.trans ((div_le_div_of_nonneg_left P0 (by positivity : 0 < (m : ℝ) / 256) qden).trans_eq (by ring))
  have gamAvg :
      (𝔼 y ∈ Yᶜ, localGam (fun W => F W (insert y Y)) X) ≤
        ce H (swapGam (inLabel m N) top) w := by
    let nF := fun U V => localGam (fun W => F W V) U
    have ea : a < m := by omega
    have eb : b < N := by omega
    let i : Fin m := ⟨a.toNat, by omega⟩
    let k : Fin N := ⟨b.toNat, by omega⟩
    have hi : (i.val : ℤ) = a := Int.toNat_of_nonneg a0
    have hk : (k.val : ℤ) = b := Int.toNat_of_nonneg b0
    have eq := prefix_next_outside a b w i k (by rw [← hi]; exact orderPrefix_notMem _ _) hk nF
    change _ ≤ ce (prefixH m N a b) _ w
    rw [← eq]
    have anti : prefixH m N a (b + 1) ≤ prefixH m N a b :=
      prefixH_anti le_rfl (by omega)
    rw [← ce_ce anti (swapGam (inLabel m N) top)]
    apply ce_mono
    intro v
    change localGam (fun W => F W (orderPrefix v.2 (b + 1))) (orderPrefix v.1 a) ≤ _
    rw [local_gam_value, proj a (b + 1) a0 (by omega) ha hb]
    exact swap_gam_ce (prefixH m N a (b + 1)) top v
  constructor
  · have e : rate * moment K E j 1 F w = -(β * localDir (fun W => F W Y) X) := by
      simp only [moment, pow_one]
      exact drift_downward (r := r) X0 U0 V0 room.1 room.2 f
    have absE := congrArg abs e
    rw [abs_mul, abs_of_pos rate_pos, abs_neg, abs_mul] at absE
    have b0' : 0 ≤ β := by dsimp [β]; positivity
    have b1 : β ≤ 1 := by dsimp [β]; rw [div_le_iff₀ (by positivity)]; linarith
    rw [abs_of_nonneg b0'] at absE
    have mulE := mul_le_mul_of_nonneg_left iDir (mul_nonneg (show 0 ≤ 4 * (r : ℝ) by positivity) b0')
    calc
      _ ≤ (4 * r * rate) * |moment K E j 1 F w| :=
        le_mul_of_one_le_left (abs_nonneg _) rate_big
      _ = (4 * r * β) * |localDir (fun W => F W Y) X| := by
        rw [mul_assoc, absE, ← mul_assoc]
      _ ≤ (4 * r * β) * |ce H (fun v => |swapDir (inLabel m N) top v|) w| := mulE
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) b1) (abs_nonneg _)
  · have v := variance_downward (r := r) X0 U0 V0 room.1 room.2 f
    dsimp only at v
    change rate * moment K E j 2 F w ≤
      2 * (rate * (𝔼 y ∈ Yᶜ, (F X (insert y Y) - F X Y) ^ 2) +
        𝔼 y ∈ Yᶜ, localGam (fun W => F W (insert y Y)) X) at v
    have mom0 : 0 ≤ moment K E j 2 F w :=
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
    have gam0 : 0 ≤ ce H (swapGam (inLabel m N) top) w :=
      expect_nonneg fun _ _ => swapGam_nonneg _ _ _
    have vb : moment K E j 2 F w ≤
        2 * ((256 / (m : ℝ)) * ce H P w) + 8 * r * ce H (swapGam (inLabel m N) top) w := by
      apply le_of_mul_le_mul_left _ rate_pos
      have e1 := mul_le_mul_of_nonneg_left a2 rate_pos.le
      have e2 : ce H (swapGam (inLabel m N) top) w ≤
          (4 * r * rate) * ce H (swapGam (inLabel m N) top) w :=
        le_mul_of_one_le_left gam0 rate_big
      nlinarith [v, e1, gamAvg, e2]
    rw [abs_of_nonneg mom0]
    refine vb.trans (le_of_eq ?_)
    have e : 2 * ((256 / (m : ℝ)) * ce H P w) +
        8 * r * ce H (swapGam (inLabel m N) top) w =
        ce H (fun v => (512 / (m : ℝ)) * P v + 8 * r * swapGam (inLabel m N) top v) w := by
      rw [congrFun (ce_add (H := H) (fun v => (512 / (m : ℝ)) * P v)
        (fun v => 8 * r * swapGam (inLabel m N) top v)) w, ce_scale, ce_scale]
      ring
    rw [e, abs_of_nonneg]
    unfold ce
    apply expect_nonneg
    intro s _
    apply add_nonneg
    · apply mul_nonneg (by positivity)
      exact expect_nonneg fun _ _ => sq_nonneg _
    · exact mul_nonneg (by positivity) (swapGam_nonneg _ _ _)

end Exchange
