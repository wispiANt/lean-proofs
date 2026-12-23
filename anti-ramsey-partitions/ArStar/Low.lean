module

public import ArStar.Mid
public import ArStar.ProfileMain

@[expose] public section

/-! The bound for `r = 17, 19, …, 35`, from finite checks of the inequality for one cyclic order. -/

namespace ArStar

open Finset

/-- Data of one check. -/
structure Dat where
  mT : List ℚ
  mB : List ℚ
  z : List ℚ
  g : ℚ
  Z : ℚ
  b0 : ℚ

/-- Entry of a list. -/
def ent (l : List ℚ) (i : ℕ) : ℚ := l.getD i 0

lemma ent_nonneg {l : List ℚ} (h : ∀ x ∈ l, 0 ≤ x) (i : ℕ) : 0 ≤ ent l i := by
  unfold ent
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i]? with
  | none => exact le_rfl
  | some x => exact h x (List.mem_of_getElem? hx)

/-- Weight of an arc, evaluated by factorials. -/
def cw (k a : ℕ) : ℚ := cf (2 * k + 1) a / (2 * k + 1 : ℕ)

/-- Penalty without the weight. -/
def pn (k : ℕ) (d : Dat) (a e : ℕ) : ℚ :=
  if 3 * a ≤ 2 * k + 1 ∧ 2 * k + 1 < 3 * e then (if e = k then ent d.mT a else ent d.mB a) else 0

/-- The numerical conditions apart from the inequality for one cyclic order. -/
def Num (k : ℕ) (d : Dat) : Prop :=
  (∀ x ∈ d.mT, 0 ≤ x) ∧ (∀ x ∈ d.mB, 0 ≤ x) ∧ (∀ x ∈ d.z, 0 ≤ x) ∧ 0 ≤ d.g ∧ d.g ≤ 1 ∧
  (∀ a ∈ Icc 2 (k - 1), ∀ e ∈ Icc a k, 2 * a + e ≤ 2 * k + 1 →
    pn k d a e * (2 * k + 1 - a - e + 1 : ℕ) ≤ ent d.z (2 * k + 1 - a - e) * cf (2 * k + 1 - a) e) ∧
  (∀ a ∈ Icc 2 (k - 1), ∀ e ∈ Icc (2 * a) k,
    pn k d a e * (e - a + 1 : ℕ) ≤ ent d.z (e - a) * cf (2 * k + 1 - a) (2 * k + 1 - e)) ∧
  ∑ u ∈ Icc 1 (2 * k), cf (2 * k + 1) u * ent d.z u ≤ d.Z ∧
  2 * k * d.Z ≤ (1 - d.g) * cf (2 * k) (k - 1) ∧ d.Z < (1 - d.g) * d.b0 + 1 ∧
  d.Z + (2 * k + 1) ≤ (1 - d.g) * cf (2 * k - 2) (k - 2)

instance (k : ℕ) (d : Dat) : Decidable (Num k d) := by unfold Num; infer_instance

/-- The inequality for one cyclic order. -/
def Cyc (k : ℕ) (d : Dat) : Prop :=
  Check k (cw k) (ent d.mT) (ent d.mB) d.g (cf (2 * k) (k - 2)) (cf (2 * k) (k + 1))

instance (k : ℕ) (d : Dat) : Decidable (Cyc k d) := by unfold Cyc; infer_instance

lemma cw_eq {k a : ℕ} (h : a ≤ 2 * k + 1) : cw k a = wt k a := by
  unfold cw wt; rw [cf_eq h]; push_cast; rfl

lemma lamP_eq {k a e : ℕ} {d : Dat} (h : a ≤ 2 * k + 1) :
    lamP k (cw k) (ent d.mT) (ent d.mB) a e = wt k a * pn k d a e := by
  unfold lamP pn; rw [cw_eq h]; split_ifs <;> simp

theorem odd_of_data {k : ℕ} (hk : 4 ≤ k) (d : Dat) (hn : Num k d) (hc : Cyc k d)
    (hfar : FarBound k d.b0) : Bound (2 * k + 1) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := hn
  rw [cf_eq (by omega)] at n9 n11
  have hpn : ∀ a e, 0 ≤ pn k d a e := by
    intro a e
    have := ent_nonneg n1 a; have := ent_nonneg n2 a
    unfold pn; split_ifs <;> first | assumption | exact le_rfl
  have hcw : ∀ a, 0 ≤ cw k a := fun a => by unfold cw; positivity
  have hlam : ∀ a e, 0 ≤ lamP k (cw k) (ent d.mT) (ent d.mB) a e := by
    intro a e
    have := ent_nonneg n1 a; have := ent_nonneg n2 a; have := hcw a
    unfold lamP; split_ifs <;> positivity
  have hP := perCycle_of_check hk (w := cw k) (fun a _ h => cw_eq (by omega)) (ent_nonneg n1)
    (ent_nonneg n2) (by rw [cf_eq (by omega)]) (by rw [cf_eq (by omega)]) hc
  refine odd_bound (by omega) n4 n5 hlam hlam hP (ent d.z) (ent_nonneg n3) ?_ ?_ ?_ n9 hfar n10 n11
  · intro a e ha hak hae hek hh
    have h := n6 a (mem_Icc.2 ⟨ha, by omega⟩) e (mem_Icc.2 ⟨hae, hek⟩) hh
    rw [cf_eq (by omega)] at h
    have hp : (0 : ℚ) < (2 * k + 1 - a).choose e := by exact_mod_cast Nat.choose_pos (by omega)
    rw [lamP_eq (by omega), mul_right_comm, wt_mul_pr (by omega), div_mul_eq_mul_div, div_le_iff₀ hp]
    push_cast at h ⊢
    linarith
  · intro a e ha hae hek
    have h := n7 a (mem_Icc.2 ⟨ha, by omega⟩) e (mem_Icc.2 ⟨hae, hek⟩)
    rw [cf_eq (by omega)] at h
    have hp : (0 : ℚ) < (2 * k + 1 - a).choose (2 * k + 1 - e) := by
      exact_mod_cast Nat.choose_pos (by omega)
    rw [lamP_eq (by omega), mul_right_comm, wt_mul_pr (by omega), div_mul_eq_mul_div, div_le_iff₀ hp,
      show 2 * k + 1 - a - (2 * k + 1 - e) = e - a by omega]
    push_cast at h ⊢
    linarith
  · refine le_trans (le_of_eq (sum_congr rfl fun u hu => ?_)) n8
    rw [cf_eq (by have := mem_Icc.1 hu; omega)]

/-- Data for `r = 17`. -/
def dat8 : Dat where
  mT := [0, 0, 143/1000, 167/1000, 1/5, 0]
  mB := [0, 0, 0, 0, 39/1000, 9/40]
  z := [0, 0, 0, 0, 699301/500000000, 852273/500000000, 852273/500000000, 181819/1000000000]
  g := 7931/10000
  Z := 3851/100
  b0 := 184

/-- Data for `r = 19`. -/
def dat9 : Dat where
  mT := [0, 0, 1/8, 143/1000, 167/1000, 1/5, 0]
  mB := [0, 0, 0, 0, 0, 43/1000, 193/1000]
  z := [0, 0, 0, 0, 0, 599401/1000000000, 787297/1000000000, 50117/500000000, 23139/500000000]
  g := 2197/2500
  Z := 922/25
  b0 := 500

/-- Data for `r = 21`. -/
def dat10 : Dat where
  mT := [0, 0, 14/125, 1/8, 143/1000, 167/1000, 0, 0]
  mB := [0, 0, 0, 0, 0, 37/1000, 87/500, 0]
  z := [0, 0, 0, 0, 0, 57349/250000000, 243357/1000000000, 108159/500000000, 207/8000000, 97/8000000]
  g := 4009/5000
  Z := 2593/50
  b0 := 4199/10

/-- Data for `r = 23`. -/
def dat11 : Dat where
  mT := [0, 0, 1/10, 14/125, 1/8, 143/1000, 167/1000, 0]
  mB := [0, 0, 0, 0, 0, 0, 17/1000, 39/250]
  z := [0, 0, 0, 0, 0, 0, 47229/500000000, 109091/1000000000, 109091/1000000000, 3497/500000000, 3119/1000000000]
  g := 4219/5000
  Z := 4953/50
  b0 := 29393/22

/-- Data for `r = 25`. -/
def dat12 : Dat where
  mT := [0, 0, 91/1000, 1/10, 14/125, 1/8, 143/1000, 0, 0]
  mB := [0, 0, 0, 0, 0, 3/250, 121/1000, 9/50, 239/1000]
  z := [0, 0, 0, 0, 0, 1161/250000000, 18447/500000000, 45249/1000000000, 88483/1000000000, 18511/500000000, 14409/1000000000, 429/500000000]
  g := 7959/10000
  Z := 1254/5
  b0 := 52003/12

/-- Data for `r = 27`. -/
def dat13 : Dat where
  mT := [0, 0, 21/250, 91/1000, 1/10, 14/125, 1/8, 143/1000, 0, 0]
  mB := [0, 0, 0, 0, 0, 11/1000, 27/250, 153/1000, 97/500, 0]
  z := [0, 0, 0, 0, 0, 2507/1000000000, 3483/250000000, 7379/500000000, 23101/1000000000, 21001/1000000000, 911/100000000, 147/40000000, 111/500000000]
  g := 201/250
  Z := 14789/50
  b0 := 185725/13

/-- Data for `r = 29`. -/
def dat14 : Dat where
  mT := [0, 0, 77/1000, 21/250, 91/1000, 1/10, 14/125, 1/8, 0, 0]
  mB := [0, 0, 0, 0, 0, 0, 47/500, 33/250, 163/1000, 99/500]
  z := [0, 0, 0, 0, 0, 0, 6519/1000000000, 733/125000000, 721/100000000, 11789/1000000000, 11789/1000000000, 2773/500000000, 1327/500000000, 1151/1000000000]
  g := 4071/5000
  Z := 20128/25
  b0 := 334305/7

/-- Data for `r = 31`. -/
def dat15 : Dat where
  mT := [0, 0, 9/125, 77/1000, 21/250, 91/1000, 1/10, 14/125, 1/8, 0, 0]
  mB := [0, 0, 0, 0, 0, 0, 43/500, 117/1000, 7/50, 83/500, 1/5]
  z := [0, 0, 0, 0, 0, 0, 17/5000000, 541/200000000, 459/200000000, 1669/500000000, 3119/500000000, 353/125000000, 1347/1000000000, 657/1000000000, 29/100000000]
  g := 4121/5000
  Z := 10133/10
  b0 := 646323/4

/-- Data for `r = 33`. -/
def dat16 : Dat where
  mT := [0, 0, 67/1000, 9/125, 77/1000, 21/250, 91/1000, 1/10, 14/125, 0, 0, 0]
  mB := [0, 0, 0, 0, 0, 19/250, 97/1000, 11/100, 1/8, 143/1000, 167/1000, 0]
  z := [0, 0, 0, 0, 0, 0, 1147/500000000, 669/500000000, 233/250000000, 547/500000000, 803/500000000, 1483/1000000000, 43/62500000, 337/1000000000, 171/1000000000, 9/100000000, 43/1000000000]
  g := 4167/5000
  Z := 121987/100
  b0 := 17678835/32

/-- Data for `r = 35`. -/
def dat17 : Dat where
  mT := [0, 0, 63/1000, 67/1000, 9/125, 77/1000, 21/250, 91/1000, 1/10, 14/125, 0, 0]
  mB := [0, 0, 0, 0, 0, 7/100, 11/125, 1/10, 111/1000, 1/8, 143/1000, 167/1000]
  z := [0, 0, 0, 0, 0, 0, 1297/1000000000, 169/250000000, 9/20000000, 359/1000000000, 241/500000000, 803/1000000000, 803/1000000000, 77/200000000, 39/200000000, 103/1000000000, 7/125000000, 31/1000000000, 1/62500000]
  g := 4211/5000
  Z := 73303/25
  b0 := 64822395/34

lemma far8 : FarBound 8 184 := by
  intro F v b hF1 hint hb hv hfr
  have hW : Fintype.card (Fin (2 * 8 + 1)) = 2 * 8 + 1 := Fintype.card_fin _
  have c0 : (2 * 8).choose (8 - 1) = 11440 := by decide +kernel
  have h : 184 ≤ b := by
    rcases far_basic (by norm_num) hF1 hint hb hv hfr with h | ⟨δ, h1, h2, h3⟩
    · rw [c0] at h; omega
    · rw [c0] at h3
      have c1 : (2 * 8 - 2).choose (8 - 2) = 3003 := by decide +kernel
      have c2 : Nat.choose 14 8 = 3003 := by decide +kernel
      have c3 : Nat.choose 12 8 = 495 := by decide +kernel
      have c4 : Nat.choose 12 7 = 792 := by decide +kernel
      have c5 : Nat.choose 11 8 = 165 := by decide +kernel
      have c6 : Nat.choose 11 7 = 330 := by decide +kernel
      rw [c1] at h2
      by_contra hcon
      rcases Nat.lt_or_ge δ 496 with h4 | h4
      · have := missing_two (by norm_num) hW hF1 hint v (x := δ - 165) (t := 11) (t' := 11)
          (by norm_num) hb (by norm_num) le_rfl (by rw [c5]; omega) (by rw [c6]; omega)
        rw [c5, c6] at this; omega
      rcases Nat.lt_or_ge δ 1288 with h5 | h5
      · have := missing_two (by norm_num) hW hF1 hint v (x := δ - 495) (t := 12) (t' := 12)
          (by norm_num) hb (by norm_num) le_rfl (by rw [c3]; omega) (by rw [c4]; omega)
        rw [c3, c4] at this; omega
      · have := missing_linear (by norm_num) hW hF1 hint v (t := 14) (by omega) hb h1 (by norm_num)
          (by rw [c2]; omega)
        omega
  exact_mod_cast h

lemma far9 : FarBound 9 500 := by
  intro F v b hF1 hint hb hv hfr
  have hW : Fintype.card (Fin (2 * 9 + 1)) = 2 * 9 + 1 := Fintype.card_fin _
  have c0 : (2 * 9).choose (9 - 1) = 43758 := by decide +kernel
  have h : 500 ≤ b := by
    rcases far_basic (by norm_num) hF1 hint hb hv hfr with h | ⟨δ, h1, h2, h3⟩
    · rw [c0] at h; omega
    · rw [c0] at h3
      have c1 : (2 * 9 - 2).choose (9 - 2) = 11440 := by decide +kernel
      have c2 : Nat.choose 14 9 = 2002 := by decide +kernel
      have c3 : Nat.choose 15 9 = 5005 := by decide +kernel
      have c4 : Nat.choose 16 9 = 11440 := by decide +kernel
      rw [c1] at h2
      by_contra hcon
      rcases Nat.lt_or_ge δ 2003 with h4 | h4
      · have := missing_linear (by norm_num) hW hF1 hint v (t := 14) (by omega) hb h1 (by norm_num)
          (by rw [c2]; omega)
        omega
      rcases Nat.lt_or_ge δ 5006 with h5 | h5
      · have := missing_linear (by norm_num) hW hF1 hint v (t := 15) (by omega) hb h1 (by norm_num)
          (by rw [c3]; omega)
        omega
      · have := missing_linear (by norm_num) hW hF1 hint v (t := 16) (by omega) hb h1 (by norm_num)
          (by rw [c4]; omega)
        omega
  exact_mod_cast h

lemma far_num {k : ℕ} (hk : 3 ≤ k) {b0 : ℚ} (h : b0 * (4 * k ^ 2) ≤ cf (2 * k) (k - 1)) :
    FarBound k b0 := by
  intro F v b a1 a2 a3 a4 a5
  refine le_trans ?_ (far_crude hk F v b a1 a2 a3 a4 a5)
  rw [le_div_iff₀ (by positivity), ← cf_eq (by omega)]
  exact h

theorem odd8 : Bound (2 * 8 + 1) :=
  odd_of_data (by norm_num) dat8 (by decide +kernel) (by decide +kernel) far8

theorem odd9 : Bound (2 * 9 + 1) :=
  odd_of_data (by norm_num) dat9 (by decide +kernel) (by decide +kernel) far9

theorem odd10 : Bound (2 * 10 + 1) :=
  odd_of_data (by norm_num) dat10 (by decide +kernel) (by decide +kernel)
    (far_num (by norm_num) (by decide +kernel))

theorem odd11 : Bound (2 * 11 + 1) :=
  odd_of_data (by norm_num) dat11 (by decide +kernel) (by decide +kernel)
    (far_num (by norm_num) (by decide +kernel))

theorem odd12 : Bound (2 * 12 + 1) :=
  odd_of_data (by norm_num) dat12 (by decide +kernel) (by decide +kernel)
    (far_num (by norm_num) (by decide +kernel))

theorem odd13 : Bound (2 * 13 + 1) :=
  odd_of_data (by norm_num) dat13 (by decide +kernel) (by decide +kernel)
    (far_num (by norm_num) (by decide +kernel))

theorem odd14 : Bound (2 * 14 + 1) :=
  odd_of_data (by norm_num) dat14 (by decide +kernel) (by decide +kernel)
    (far_num (by norm_num) (by decide +kernel))

theorem odd15 : Bound (2 * 15 + 1) :=
  odd_of_data (by norm_num) dat15 (by decide +kernel) (by decide +kernel)
    (far_num (by norm_num) (by decide +kernel))

theorem odd16 : Bound (2 * 16 + 1) :=
  odd_of_data (by norm_num) dat16 (by decide +kernel) (by decide +kernel)
    (far_num (by norm_num) (by decide +kernel))

theorem odd17 : Bound (2 * 17 + 1) :=
  odd_of_data (by norm_num) dat17 (by decide +kernel) (by decide +kernel)
    (far_num (by norm_num) (by decide +kernel))

/-- The bound for every odd `r ≥ 17`. -/
theorem odd_ge_17 {k : ℕ} (h : 8 ≤ k) : Bound (2 * k + 1) := by
  rcases Nat.lt_or_ge k 18 with h1 | h1
  · interval_cases k
    exacts [odd8, odd9, odd10, odd11, odd12, odd13, odd14, odd15, odd16, odd17]
  · exact odd_ge_37 h1

/-- The bound for every `r ≥ 17`. -/
theorem bound_ge_17 {r : ℕ} (h : 17 ≤ r) : Bound r := by
  rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
  · have := even_step (m := m) (by omega) (by
      have := odd_ge_17 (k := m - 1) (by omega)
      rwa [show 2 * (m - 1) + 1 = 2 * m - 1 by omega] at this)
    exact this
  · exact odd_ge_17 (by omega)

end ArStar
