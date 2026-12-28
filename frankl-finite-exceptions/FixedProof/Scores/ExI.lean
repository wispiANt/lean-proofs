module

public import FixedProof.Scores.ExH
public import FixedProof.Scores.ExE
public import FixedProof.Scores.TransB
public import FixedProof.Scores.Contr

@[expose] public section

/-!
# One exchange at the lowest rank

`H = F - Z` is, up to small linear terms, a mean of `T' - Z₀'` over a disjoint partner. So one exchange changes it by `O(‖T - Z₀‖² / |U|)` in mean square.
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {n : ℕ} {U V : Finset (Fin n)} {f : ℤ → Finset (Fin n) → Finset (Fin n) → Prop} {r : ℕ} {B L κ e : ℤ} {p₁ : ℝ} {R : ℤ} {c : Fin n → ℝ} {Q : ℝ}

/-- the parts of `T - Z₀`: the layers and the score -/
noncomputable def ptx (f : ℤ → Finset (Fin n) → Finset (Fin n) → Prop) (c : Fin n → ℝ) : Option ℤ → Finset (Fin n) → Finset (Fin n) → ℝ
  | some l => lay f l
  | none => fun X Y => -zs c X Y

def ofs : Option ℤ → ℤ
  | some l => l
  | none => 0

noncomputable def ix (B L : ℤ) : Finset (Option ℤ) := insertNone (Ioc (-B) L)

theorem ofs_mem (hB : 0 ≤ B) (hL : 0 ≤ L) (hLB : L ≤ B) {l : Option ℤ} (hl : l ∈ ix B L) : -B ≤ ofs l ∧ ofs l ≤ B := by
  cases l with
  | none => exact ⟨by simpa [ofs] using hB, hB⟩
  | some l =>
    have := mem_Ioc.1 (some_mem_insertNone.1 hl)
    exact ⟨this.1.le, by simp only [ofs]; linarith⟩

theorem sum_ix (g : Option ℤ → ℝ) : ∑ l ∈ ix B L, g l = g none + ∑ l ∈ Ioc (-B) L, g (some l) := by
  unfold ix; rw [sum_insertNone]

/-- the two coefficients of the linear part -/
noncomputable def th (r : ℕ) (κ B : ℤ) (M : ℕ) : ℝ := (r - 1) * (κ / (M - (κ - B))) - 1

theorem low_dec (h : Nest V B L f) (hn : Num r U.card V.card B L κ e p₁ R) (hc : Score U V c Q) (w : Od U) (w' : Od V) :
    FF r U V f κ e B L (w.im (pI U κ (-B))) (w'.im (pO V e (-B))) - zs c (w.im (pI U κ (-B))) (w'.im (pO V e (-B))) =
      -((r - 1) * ∑ l ∈ ix B L, dis2 U V (pI U κ (ofs l)).card (pO V e (ofs l)).card (ptx f c l) (w.im (pI U κ (-B))) (w'.im (pO V e (-B)))) +
        th r κ B U.card * ∑ x ∈ w.im (pI U κ (-B)), c x + ((r - 1) * ((e : ℝ) / (V.card - (e + B))) - 1) * ∑ x ∈ w'.im (pO V e (-B)), c x := by
  obtain ⟨hB, hLB⟩ := hn.LB
  have jb : |(-B)| ≤ B := by rw [abs_neg, abs_of_nonneg hB]
  obtain ⟨c1, c2⟩ := row_card hn w w' jb
  rw [FF_eq h hn jb, sum_ix]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hn.room.one (j := -B) (l := 0) (by simpa using jb.trans (by linarith)) (by simpa using by linarith)
  set X := w.im (pI U κ (-B))
  set Y := w'.im (pO V e (-B))
  have hX : X ⊆ U := w.im_sub _
  have hY : Y ⊆ V := w'.im_sub _
  have d1 := card_compl_row hX c1
  have d2 := card_compl_row hY c2
  have q1 : ((pI U κ 0).card : ℤ) = κ := by rw [pI, card_iv le_rfl a3 (by linarith)]; ring
  have q2 : ((pO V e 0).card : ℤ) = e := by rw [pO, card_iv le_rfl a4 (by linarith)]; ring
  have l1 : (pI U κ 0).card ≤ (U \ X).card := by zify; rw [q1, d1]; linarith
  have l2 : (pO V e 0).card ≤ (V \ Y).card := by zify; rw [q2, d2]; linarith
  have s1 := dis_lin hX l1 hc.cU
  have s2 := dis_lin hY l2 hc.cV
  have n1 : (powersetCard (pI U κ 0).card (U \ X)).Nonempty := powersetCard_nonempty.2 l1
  have n2 : (powersetCard (pO V e 0).card (V \ Y)).Nonempty := powersetCard_nonempty.2 l2
  have z : dis2 U V (pI U κ (ofs none)).card (pO V e (ofs none)).card (ptx f c none) X Y =
      ((pI U κ 0).card : ℝ) / (U \ X).card * ∑ x ∈ X, c x + ((pO V e 0).card : ℝ) / (V \ Y).card * ∑ x ∈ Y, c x := by
    simp only [ofs, ptx, dis2, zs, expect_neg_distrib, expect_add_distrib, expect_const n2]
    rw [expect_const n1, s1, s2]; ring
  have r1 : ((pI U κ 0).card : ℝ) = κ := by exact_mod_cast q1
  have r2 : ((pO V e 0).card : ℝ) = e := by exact_mod_cast q2
  have r3 : ((U \ X).card : ℝ) = U.card - (κ - B) := by exact_mod_cast d1.trans (by ring)
  have r4 : ((V \ Y).card : ℝ) = V.card - (e + B) := by exact_mod_cast d2.trans (by ring)
  rw [z, r1, r2, r3, r4]
  have ee : ∑ l ∈ Ioc (-B) L, dis2 U V (pI U κ (ofs (some l))).card (pO V e (ofs (some l))).card (ptx f c (some l)) X Y = ∑ l ∈ Ioc (-B) L, ev U V f κ e l X Y := rfl
  rw [ee]; unfold th zs; ring

theorem one_label {W : Finset (Fin n)} (hQ : ∑ x ∈ W, c x ^ 2 ≤ Q) (i : Fin W.card) : 𝔼 w : Od W, c (w i) ^ 2 ≤ Q / W.card := by
  have := expect_pos (P := univ) (S := univ) (.inl rfl) (mem_univ i) (fun (_ : Finset (Fin n)) x => c x ^ 2) (U := W)
  simp only [Od.im_univ] at this
  rw [this, expect_const univ_nonempty, expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right hQ (by positivity)

theorem two_labels {W : Finset (Fin n)} (hQ : ∑ x ∈ W, c x ^ 2 ≤ Q) (i j : Fin W.card) : 𝔼 w : Od W, (c (w j) - c (w i)) ^ 2 ≤ 4 * (Q / W.card) := by
  have h1 := one_label hQ i
  have h2 := one_label hQ j
  have : 𝔼 w : Od W, (c (w j) - c (w i)) ^ 2 ≤ 𝔼 w : Od W, (2 * c (w j) ^ 2 + 2 * c (w i) ^ 2) :=
    expect_le_expect fun w _ => by nlinarith [sq_nonneg (c (w j) + c (w i))]
  rw [expect_add_distrib, ← mul_expect, ← mul_expect] at this
  linarith

/-- the score after an exchange -/
theorem swap_sum {W : Finset (Fin n)} (w : Od W) {P : Finset (Fin W.card)} {i j : Fin W.card} (hi : i ∈ P) (hj : j ∉ P) :
    ∑ x ∈ Od.im ((Equiv.swap i j).trans w : Od W) P, c x = ∑ x ∈ w.im P, c x + (c (w j) - c (w i)) := by
  have g : ∀ (v : Od W) (S : Finset (Fin W.card)), ∑ x ∈ v.im S, c x = ∑ i ∈ S, c (v i) := fun v S => sum_image fun a _ b _ h => v.inj h
  rw [g, g, ← add_sum_erase _ _ hi, ← add_sum_erase _ _ hi, Equiv.trans_apply, Equiv.swap_apply_left]
  have : ∑ x ∈ P.erase i, c (((Equiv.swap i j).trans w : Od W) x) = ∑ x ∈ P.erase i, c (w x) := sum_congr rfl fun x hx => by
    obtain ⟨h1, h2⟩ := mem_erase.1 hx
    have h3 : x ≠ j := by rintro rfl; exact hj h2
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1 h3]
  rw [this]; ring

theorem swap_row {N : ℕ} {P : Finset (Fin N)} {i j : Fin N} (hi : i ∈ P) (hj : j ∉ P) : P.image (Equiv.swap i j) = insert j (P.erase i) := by
  conv_lhs => rw [← insert_erase hi]
  rw [image_insert, Equiv.swap_apply_left, swap_image (iff_of_false (notMem_erase _ _) fun h => hj (mem_of_mem_erase h))]

theorem rev_row {N : ℕ} {t : ℤ} {x : Fin N} (hx : x ∈ (iv N 0 t).image Fin.revPerm) : N - t ≤ (x : ℤ) := by
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  have := (mem_iv.1 hy).2
  rw [Fin.revPerm_apply, Fin.val_rev]; omega

theorem rev_card {N : ℕ} (t : ℤ) : ((iv N 0 t).image Fin.revPerm).card = (iv N 0 t).card := card_image_of_injective _ (Equiv.injective _)

/-- the norm of `T - Z₀`, with positions counted from the end -/
theorem rev_norm (h : Nest V B L f) (hn : Num r U.card V.card B L κ e p₁ R) :
    E2 U V (fun w w' => (∑ l ∈ ix B L, ptx f c l (w.im ((pI U κ (ofs l)).image Fin.revPerm)) (w'.im ((pO V e (ofs l)).image Fin.revPerm))) ^ 2) =
      E2 U V fun w w' => ((co f κ e B L w w' : ℝ) - rw' κ e 0 (zs c) w w') ^ 2 := by
  rw [← E2_act Fin.revPerm Fin.revPerm fun w w' => ((co f κ e B L w w' : ℝ) - rw' κ e 0 (zs c) w w') ^ 2]
  congr 1; funext w w'
  rw [co_sum h hn.room, sum_ix]
  simp only [atR, rw', im_act, ofs, ptx]
  ring

theorem swap_alg {x b y θ : ℝ} (hb : 0 ≤ b) : (-(b * x) + θ * y) ^ 2 ≤ 2 * b ^ 2 * x ^ 2 + 2 * θ ^ 2 * y ^ 2 := by nlinarith [sq_nonneg (b * x + θ * y)]

/-- **an exchange of two inside labels** -/
theorem swap_in (h : Nest V B L f) (hn : NumO r U.card V.card B L κ e p₁ R) (hU : 0 < U.card) (hc : Score U V c Q) {i j : Fin U.card} (hi : (i : ℤ) < κ - B)
    (hj : κ - B ≤ (j : ℤ)) :
    E2 U V (fun w w' => (atR κ e (-B) (fun X Y => FF r U V f κ e B L X Y - zs c X Y) ((Equiv.swap i j).trans w) w' -
        atR κ e (-B) (fun X Y => FF r U V f κ e B L X Y - zs c X Y) w w') ^ 2) ≤
      16 * r ^ 2 * E2 U V (fun w w' => ((co f κ e B L w w' : ℝ) - rw' κ e 0 (zs c) w w') ^ 2) / (p₁ * U.card) + 8 * th r κ B U.card ^ 2 * Q / U.card := by
  obtain ⟨hB, hLB⟩ := hn.LB
  have hp := hn.hp
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hn.hr
  have r3' : (3 : ℤ) ≤ r := by exact_mod_cast hn.hr
  have Ur : (0 : ℝ) < U.card := by exact_mod_cast hU
  have hiP : i ∈ pI U κ (-B) := by rw [mem_pI]; linarith
  have hjP : j ∉ pI U κ (-B) := by rw [mem_pI]; linarith
  have R0 : 0 ≤ R := by have := hn.hR; nlinarith
  have R0r : (0 : ℝ) ≤ R := by exact_mod_cast R0
  have B0r : (0 : ℝ) ≤ B := by exact_mod_cast hB
  have κ1 : (p₁ * U.card : ℝ) ≤ κ := by have := hn.k1; linarith
  have κ0 : 0 < κ := by exact_mod_cast (by positivity : 0 < p₁ * U.card).trans_le κ1
  have k2 := hn.k2
  have k3 : 3 * κ ≤ r * κ := mul_le_mul_of_nonneg_right r3' κ0.le
  have κB : B ≤ κ := by
    have := hn.k1; have : (0 : ℝ) ≤ R := by exact_mod_cast R0
    have : (B : ℝ) ≤ κ := by have := mul_nonneg hp.le Ur.le; linarith
    exact_mod_cast this
  set J := iv U.card (κ - B) (U.card - κ - B) with hJ
  have cJ : (J.card : ℤ) = U.card - κ - B - (κ - B) := card_iv (by linarith) (by linarith) (by linarith)
  have J1 : (p₁ * U.card : ℝ) ≤ J.card := by
    have : κ ≤ (J.card : ℤ) := by rw [cJ]; linarith
    have : (κ : ℝ) ≤ J.card := by exact_mod_cast this
    linarith
  set P' := (pI U κ (-B)).erase i with hP'
  set I := ix B L
  set Qs : Option ℤ → Finset (Fin U.card) := fun l => (pI U κ (ofs l)).image Fin.revPerm with hQs
  set Ts : Option ℤ → Finset (Fin V.card) := fun l => (pO V e (ofs l)).image Fin.revPerm with hTs
  have mP : ∀ x ∈ P', (x : ℤ) < κ - B := fun x hx => by have := mem_pI.1 (mem_of_mem_erase hx); linarith
  have key := bessel_swap (U := U) (V := V) I (ptx f c) Qs Ts (P' := P') (J := J) (S := pO V e (-B)) (k₀ := j) (l₀ := i)
    (fun x hx h => by have := (mem_iv.1 hx).1; have := mP x h; linarith)
    (card_pos.1 (by zify; rw [cJ]; linarith))
    (fun l hl x hx => by
      have b := ofs_mem hB hn.hL hLB hl
      have := rev_row (N := U.card) (t := κ + ofs l) hx
      exact ⟨fun h => by have := mP x h; linarith, fun h => by have := (mem_iv.1 h).2; linarith⟩)
    (fun l hl x hx h => by
      have b := ofs_mem hB hn.hL hLB hl
      have h1 := rev_row (N := V.card) (t := e - ofs l) hx
      have h2 := mem_pO.1 h
      have e0 : 0 ≤ e := by have := hn.e1; linarith
      have := hn.e2
      have := hn.hR
      nlinarith) (fun h => hjP (mem_of_mem_erase h)) (notMem_erase _ _)
  rw [rev_norm h hn.toNum] at key
  -- the decomposition
  have dec : ∀ (w : Od U) (w' : Od V), atR κ e (-B) (fun X Y => FF r U V f κ e B L X Y - zs c X Y) ((Equiv.swap i j).trans w) w' -
      atR κ e (-B) (fun X Y => FF r U V f κ e B L X Y - zs c X Y) w w' =
      -((r - 1) * (Gk I (ptx f c) Qs Ts P' (pO V e (-B)) j w w' - Gk I (ptx f c) Qs Ts P' (pO V e (-B)) i w w')) + th r κ B U.card * (c (w j) - c (w i)) := by
    intro w w'
    simp only [atR]
    rw [low_dec h hn.toNum hc, low_dec h hn.toNum hc, swap_sum w hiP hjP]
    unfold Gk
    simp only [hQs, hTs, pI, pO, rev_card]
    rw [im_act, show iv U.card 0 (κ + -B) = pI U κ (-B) from rfl, swap_row hiP hjP, hP', insert_erase hiP]
    ring
  simp only [dec]
  refine (E2_mono fun w w' => swap_alg (by linarith : (0 : ℝ) ≤ r - 1)).trans ?_
  rw [E2_add, E2_mul, E2_mul]
  have t := two_labels hc.qU i j
  have t' : E2 U V (fun w _ => (c (w j) - c (w i)) ^ 2) ≤ 4 * (Q / U.card) := by unfold E2; simp only [expect_const univ_nonempty]; exact t
  set W := E2 U V fun w w' => ((co f κ e B L w w' : ℝ) - rw' κ e 0 (zs c) w w') ^ 2
  have W0 : 0 ≤ W := E2_nonneg fun _ _ => sq_nonneg _
  have a1 : 8 * W / J.card ≤ 8 * W / (p₁ * U.card) := div_le_div_of_nonneg_left (by positivity) (by positivity) J1
  have a2 : (2 : ℝ) * (r - 1) ^ 2 ≤ 2 * r ^ 2 := by nlinarith
  have a3 := mul_le_mul a2 (key.trans a1) (E2_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have a4 := mul_le_mul_of_nonneg_left t' (by positivity : 0 ≤ 2 * th r κ B U.card ^ 2)
  refine (add_le_add a3 a4).trans (le_of_eq ?_)
  ring

/-- **an exchange of two outside labels** -/
theorem swap_out (h : Nest V B L f) (hn : NumO r U.card V.card B L κ e p₁ R) (hV : 0 < V.card) (hc : Score U V c Q) {i j : Fin V.card} (hi : (i : ℤ) < e + B)
    (hj : e + B ≤ (j : ℤ)) :
    E2 U V (fun w w' => (atR κ e (-B) (fun X Y => FF r U V f κ e B L X Y - zs c X Y) w ((Equiv.swap i j).trans w') -
        atR κ e (-B) (fun X Y => FF r U V f κ e B L X Y - zs c X Y) w w') ^ 2) ≤
      16 * r ^ 2 * E2 U V (fun w w' => ((co f κ e B L w w' : ℝ) - rw' κ e 0 (zs c) w w') ^ 2) / (p₁ * V.card) +
        8 * ((r - 1) * ((e : ℝ) / (V.card - (e + B))) - 1) ^ 2 * Q / V.card := by
  obtain ⟨hB, hLB⟩ := hn.LB
  have hp := hn.hp
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hn.hr
  have r3' : (3 : ℤ) ≤ r := by exact_mod_cast hn.hr
  have Vr : (0 : ℝ) < V.card := by exact_mod_cast hV
  have hiP : i ∈ pO V e (-B) := by rw [mem_pO]; linarith
  have hjP : j ∉ pO V e (-B) := by rw [mem_pO]; linarith
  have R3 : 6 * B ≤ R := by have := hn.hR; have := mul_le_mul_of_nonneg_right r3' hB; linarith
  have e0 : 0 ≤ e := by have := hn.e1; linarith
  have e3 : 2 * e ≤ (r - 1) * e := mul_le_mul_of_nonneg_right (by linarith) e0
  have k2' := hn.k2'
  have pN : 0 < p₁ * V.card := by positivity
  have e3r : (2 : ℝ) * e ≤ (r - 1) * e := by exact_mod_cast e3
  have R3r : (6 : ℝ) * B ≤ R := by exact_mod_cast R3
  have B0r : (0 : ℝ) ≤ B := by exact_mod_cast hB
  have room : 2 * e + 2 * B < (V.card : ℤ) := by
    have : (2 : ℝ) * e + 2 * B < V.card := by linarith
    exact_mod_cast this
  set J := iv V.card (e + B) (V.card - e - B) with hJ
  have cJ : (J.card : ℤ) = V.card - e - B - (e + B) := card_iv (by linarith) (by linarith) (by linarith)
  have J1 : (p₁ * V.card : ℝ) ≤ J.card := by
    have : (J.card : ℝ) = V.card - e - B - (e + B) := by exact_mod_cast cJ
    rw [this]; linarith
  set P' := (pO V e (-B)).erase i with hP'
  set I := ix B L
  set Qs : Option ℤ → Finset (Fin U.card) := fun l => (pI U κ (ofs l)).image Fin.revPerm with hQs
  set Ts : Option ℤ → Finset (Fin V.card) := fun l => (pO V e (ofs l)).image Fin.revPerm with hTs
  have mP : ∀ x ∈ P', (x : ℤ) < e + B := fun x hx => by have := mem_pO.1 (mem_of_mem_erase hx); linarith
  have R0 : (0 : ℝ) ≤ R := by linarith
  have κB : B ≤ κ := by
    have := hn.k1
    have : (B : ℝ) ≤ κ := by have := mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) U.card); linarith
    exact_mod_cast this
  have k2 := hn.k2
  have k3 : 3 * κ ≤ r * κ := mul_le_mul_of_nonneg_right r3' (hB.trans κB)
  have key := bessel_swap (U := V) (V := U) I (fun l A A' => ptx f c l A' A) Ts Qs (P' := P') (J := J) (S := pI U κ (-B)) (k₀ := j) (l₀ := i)
    (fun x hx h => by have := (mem_iv.1 hx).1; have := mP x h; linarith)
    (card_pos.1 (by zify; rw [cJ]; linarith))
    (fun l hl x hx => by
      have b := ofs_mem hB hn.hL hLB hl
      have := rev_row (N := V.card) (t := e - ofs l) hx
      exact ⟨fun h => by have := mP x h; linarith, fun h => by have := (mem_iv.1 h).2; linarith⟩)
    (fun l hl x hx h => by
      have b := ofs_mem hB hn.hL hLB hl
      have h1 := rev_row (N := U.card) (t := κ + ofs l) hx
      have h2 := mem_pI.1 h
      linarith) (fun h => hjP (mem_of_mem_erase h)) (notMem_erase _ _)
  rw [E2_swap fun w w' => (∑ l ∈ I, ptx f c l (w.im (Qs l)) (w'.im (Ts l))) ^ 2, rev_norm h hn.toNum,
    E2_swap fun w w' => (Gk I (fun l A A' => ptx f c l A' A) Ts Qs P' (pI U κ (-B)) j w' w - Gk I (fun l A A' => ptx f c l A' A) Ts Qs P' (pI U κ (-B)) i w' w) ^ 2] at key
  have dec : ∀ (w : Od U) (w' : Od V), atR κ e (-B) (fun X Y => FF r U V f κ e B L X Y - zs c X Y) w ((Equiv.swap i j).trans w') -
      atR κ e (-B) (fun X Y => FF r U V f κ e B L X Y - zs c X Y) w w' =
      -((r - 1) * (Gk I (fun l A A' => ptx f c l A' A) Ts Qs P' (pI U κ (-B)) j w' w - Gk I (fun l A A' => ptx f c l A' A) Ts Qs P' (pI U κ (-B)) i w' w)) +
        ((r - 1) * ((e : ℝ) / (V.card - (e + B))) - 1) * (c (w' j) - c (w' i)) := by
    intro w w'
    simp only [atR]
    rw [low_dec h hn.toNum hc, low_dec h hn.toNum hc, swap_sum w' hiP hjP]
    unfold Gk
    simp only [dis2_swap]
    simp only [hQs, hTs, pI, pO, rev_card]
    rw [im_act, show iv V.card 0 (e - -B) = pO V e (-B) from rfl, swap_row hiP hjP, hP', insert_erase hiP]
    ring
  simp only [dec]
  refine (E2_mono fun w w' => swap_alg (by linarith : (0 : ℝ) ≤ r - 1)).trans ?_
  rw [E2_add, E2_mul, E2_mul]
  have t := two_labels hc.qV i j
  have t' : E2 U V (fun _ w' => (c (w' j) - c (w' i)) ^ 2) ≤ 4 * (Q / V.card) := by unfold E2; rw [expect_const univ_nonempty]; exact t
  set W := E2 U V fun w w' => ((co f κ e B L w w' : ℝ) - rw' κ e 0 (zs c) w w') ^ 2
  have W0 : 0 ≤ W := E2_nonneg fun _ _ => sq_nonneg _
  have a1 : 8 * W / J.card ≤ 8 * W / (p₁ * V.card) := div_le_div_of_nonneg_left (by positivity) (by positivity) J1
  have a2 : (2 : ℝ) * (r - 1) ^ 2 ≤ 2 * r ^ 2 := by nlinarith
  have a3 := mul_le_mul a2 (key.trans a1) (E2_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have a4 := mul_le_mul_of_nonneg_left t' (by positivity : 0 ≤ 2 * ((r - 1) * ((e : ℝ) / (V.card - (e + B))) - 1) ^ 2)
  refine (add_le_add a3 a4).trans (le_of_eq ?_)
  ring

end Last
