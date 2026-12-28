module

public import FixedProof.Exchange.TerminalLayer
public import FixedProof.Exchange.LocalMoments
public import FixedProof.Exchange.PrefixMax

@[expose] public section

/-! Project the terminal drift, energy and partner moment onto a prefix. -/

open Finset MulOpposite
open scoped BigOperators Classical
open Last.Sc

namespace Exchange
variable {m N : ℕ}

noncomputable def valueAt (F : Finset (Fin m) → Finset (Fin N) → ℝ) (a b : ℤ)
    (w : Orders m N) : ℝ := F (orderPrefix w.1 a) (orderPrefix w.2 b)

private theorem valueAt_label {m N : ℕ} (F : Finset (Fin m) → Finset (Fin N) → ℝ)
    (a b : ℤ) (s : Equiv.Perm (Fin m)) (w : Orders m N) :
    valueAt F a b (inLabel m N s w) = F ((orderPrefix w.1 a).image s) (orderPrefix w.2 b) := by
  rw [inLabel_apply]
  change F (orderPrefix (s * w.1) a) (orderPrefix w.2 b) = _
  rw [orderPrefix_image (s * w.1), orderPrefix_image w.1, image_perm_mul]

theorem local_dir_value (F : Finset (Fin m) → Finset (Fin N) → ℝ) (a b : ℤ) (w : Orders m N) :
    localDir (fun X => F X (orderPrefix w.2 b)) (orderPrefix w.1 a) =
      swapDir (inLabel m N) (valueAt F a b) w := by
  unfold localDir swapDir
  exact expect_congr rfl fun x _ => expect_congr rfl fun y _ => by rw [valueAt_label]; rfl

theorem local_gam_value (F : Finset (Fin m) → Finset (Fin N) → ℝ) (a b : ℤ) (w : Orders m N) :
    localGam (fun X => F X (orderPrefix w.2 b)) (orderPrefix w.1 a) =
      swapGam (inLabel m N) (valueAt F a b) w := by
  unfold localGam swapGam
  exact expect_congr rfl fun x _ => expect_congr rfl fun y _ => by rw [valueAt_label]; rfl

private theorem label_comm (u : Equiv.Perm (Fin m)) (s : PositionGroup m N) (w : Orders m N) :
    inLabel m N u (s • w) = s • inLabel m N u w := by
  simp only [inLabel_apply, MulOpposite.smul_eq_mul_unop]
  change (u * (w.1 * s.unop.1), w.2 * s.unop.2) = ((u * w.1) * s.unop.1, w.2 * s.unop.2)
  rw [mul_assoc]

theorem swap_dir_ce (H : Subgroup (PositionGroup m N)) (g : Orders m N → ℝ) (w : Orders m N) :
    swapDir (inLabel m N) (ce H g) w = ce H (swapDir (inLabel m N) g) w := by
  unfold swapDir
  have step (x z : Fin m) :
      ce H g w - ce H g (inLabel m N (Equiv.swap x z) w) =
        𝔼 s : H, (g ((s : PositionGroup m N) • w) -
          g (inLabel m N (Equiv.swap x z) ((s : PositionGroup m N) • w))) := by
    simp only [ce, label_comm, expect_sub_distrib]
  simp_rw [step]
  simp_rw [show ∀ x : Fin m, (𝔼 z : Fin m, 𝔼 s : H,
      (g ((s : PositionGroup m N) • w) -
        g (inLabel m N (Equiv.swap x z) ((s : PositionGroup m N) • w)))) =
      𝔼 s : H, 𝔼 z : Fin m,
        (g ((s : PositionGroup m N) • w) -
          g (inLabel m N (Equiv.swap x z) ((s : PositionGroup m N) • w))) from fun _ =>
      expect_comm _ _ _]
  exact expect_comm _ _ _

theorem swap_gam_ce (H : Subgroup (PositionGroup m N)) (g : Orders m N → ℝ) (w : Orders m N) :
    swapGam (inLabel m N) (ce H g) w ≤ ce H (swapGam (inLabel m N) g) w := by
  unfold swapGam
  have step (x z : Fin m) :
      (ce H g (inLabel m N (Equiv.swap x z) w) - ce H g w) ^ 2 ≤
        𝔼 s : H, (g (inLabel m N (Equiv.swap x z) ((s : PositionGroup m N) • w)) -
          g ((s : PositionGroup m N) • w)) ^ 2 := by
    have q := sq_ce (H := H) (f := fun v => g (inLabel m N (Equiv.swap x z) v) - g v) w
    rw [ce_sub] at q
    simpa only [ce, label_comm] using q
  refine (expect_le_expect fun x _ => expect_le_expect fun z _ => step x z).trans_eq ?_
  simp_rw [show ∀ x : Fin m, (𝔼 z : Fin m, 𝔼 s : H,
      (g (inLabel m N (Equiv.swap x z) ((s : PositionGroup m N) • w)) -
        g ((s : PositionGroup m N) • w)) ^ 2) =
      𝔼 s : H, 𝔼 z : Fin m,
        (g (inLabel m N (Equiv.swap x z) ((s : PositionGroup m N) • w)) -
          g ((s : PositionGroup m N) • w)) ^ 2 from fun _ => expect_comm _ _ _]
  exact expect_comm _ _ _

theorem partner_terminal_norm {B L : ℕ} {K E : ℤ}
    (hk0 : 0 ≤ K + L) (he0 : 0 ≤ E + B)
    (hK : 2 * (K + L) < m) (hE : 2 * (E + B) < N) (T : Orders m N → ℝ) :
    norm₂ (valueAt (partnerAverage B L K E T) (K + L) (E + B)) ≤ norm₂ T := by
  let F := valueAt (partnerAverage B L K E T) (K + L) (E + B)
  let F2 := valueAt (partnerAverage B L K E (fun w => T w ^ 2)) (K + L) (E + B)
  have pt (w : Orders m N) : F w ^ 2 ≤ F2 w := by
    let S := admissibleOrders B L K E (orderPrefix w.1 (K + L)) (orderPrefix w.2 (E + B))
    have room := rectangle_room (B := B) (L := L) w hk0 he0 le_rfl le_rfl hK hE
    have ne : S.Nonempty := admissible_nonempty room.1.le room.2.le
    have h := expect_mul_sq_le_sq_mul_sq S T (fun _ => (1 : ℝ))
    change (𝔼 v ∈ S, T v) ^ 2 ≤ 𝔼 v ∈ S, T v ^ 2
    simpa only [mul_one, one_pow, expect_const ne] using h
  have e := terminal_projection (a := 0) (b := 0) le_rfl le_rfl hk0 he0 hK hE
    (fun w => T w ^ 2)
  have const : (fun w : Orders m N => partnerAverage B L K E (fun v => T v ^ 2)
      (orderPrefix w.1 0) (orderPrefix w.2 0)) = fun _ => EE (fun v => T v ^ 2) := by
    funext w
    have zero {M : ℕ} (v : Equiv.Perm (Fin M)) : orderPrefix v 0 = ∅ := by
      apply card_eq_zero.1
      exact_mod_cast card_orderPrefix v (by omega : (0 : ℤ) ≤ 0) (by omega : (0 : ℤ) ≤ M)
    simp [partnerAverage, admissibleOrders, zero, EE]
  change ce (prefixH m N 0 0) F2 = _ at e
  rw [const] at e
  have mean : EE F2 = EE (fun w => T w ^ 2) := by
    rw [← EE_ce (H := prefixH m N 0 0) (f := F2), e, EE_const]
  exact Real.sqrt_le_sqrt ((EE_mono pt).trans_eq mean)

end Exchange
