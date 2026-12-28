module

public import FixedProof.Compose.Test57
public import FixedProof.Compose.Desig

@[expose] public section

/-! **Lemma 58 (a)**: the true score of a row at offset zero against the recentred score of its free labels, under a tilted law of designations. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m d K L r t u : ℕ}

/-- the mean of a function of the weighted set -/
theorem dens_mean {I H : Finset (Fin n)} (hI : IsSide n m I) (hH : H ⊆ I) {w : Fin n → ℝ} (f : Finset (Fin n) → ℝ) :
    avg n m (fun σ => Greedy.dens I w H.card (σ • H) * f (σ • H)) = LastTools.wmean I w H.card f := by
  have c1 : (I.card.choose H.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (card_le_card hH)).ne'
  rw [avg_side hI hH fun X => Greedy.dens I w H.card X * f X, expect_eq_sum_div_card, card_powersetCard]
  unfold LastTools.wmean Greedy.dens
  rw [sum_div, sum_div]
  refine sum_congr rfl fun X _ => ?_
  field_simp

section
variable (s : Frame r n t u d m K L) {φ : Fin n → ℝ} {ε₀ κ β : ℝ} (g : Mildly r n t u m φ ε₀ κ β)
include s g

theorem tilt_sides (f : Finset (Fin n) → ℝ) :
    dmean n m t u (tilt n m t u φ) (fun σ => f (σ • holes n m t)) = LastTools.wmean (inside n m) (wt m φ) (t - 1) f ∧
    dmean n m t u (tilt n m t u φ) (fun σ => f (σ • reps n (u + t - 1))) = LastTools.wmean (inside n m)ᶜ (wt m φ) (u + t - 1) f := by
  have hmn := s.mln; have b6 := s.mn; have b8 := s.ht; have b9 := s.hm
  have cH := card_holes (n := n) (m := m) (t := t) (by omega) hmn s.ht
  have cR := card_reps (n := n) (D := u + t - 1) (by omega)
  have sH : holes n m t ⊆ inside n m := fun x hx => by
    have : m < x.val + t ∧ x.val < m := by simpa [holes] using hx
    exact mem_inside.mpr this.2
  have sR : reps n (u + t - 1) ⊆ (inside n m)ᶜ := fun x hx => by
    have : n - (u + t - 1) ≤ x.val := by simpa [reps] using hx
    rw [mem_compl, mem_inside]; omega
  have w0 : ∀ I : Finset (Fin n), ∀ x ∈ I, 0 < wt m φ x := fun _ x _ => g.e0.trans_le (wt_pos g x)
  have one : ∀ {I H : Finset (Fin n)}, IsSide n m I → H ⊆ I → avg n m (fun σ => Greedy.dens I (wt m φ) H.card (σ • H)) = 1 := fun {I H} hI hH => by
    rw [avg_side hI hH, Greedy.lik_eq]
    unfold Greedy.lik
    have h1 := (LastTools.es_pos (w0 I) (card_le_card hH)).ne'
    have h2 : (I.card.choose H.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (card_le_card hH)).ne'
    field_simp
  have o1 := one (.inl rfl) sH
  have o2 := one (.inr rfl) sR
  have l1 := dens_mean (m := m) (.inl rfl) sH (w := wt m φ) f
  have l2 := dens_mean (m := m) (.inr rfl) sR (w := wt m φ) f
  rw [cH] at o1 l1; rw [cR] at o2 l2
  unfold dmean tilt
  constructor
  · have i := avg_indep sH sR (fun X => Greedy.dens (inside n m) (wt m φ) (t - 1) X * f X) fun X => Greedy.dens (inside n m)ᶜ (wt m φ) (u + t - 1) X
    rw [o2, l1, mul_one] at i
    rw [← i]; exact avg_congr fun σ _ => by ring
  · have i := avg_indep sH sR (fun X => Greedy.dens (inside n m) (wt m φ) (t - 1) X) fun X => Greedy.dens (inside n m)ᶜ (wt m φ) (u + t - 1) X * f X
    rw [o1, l2, one_mul] at i
    rw [← i]; exact avg_congr fun σ _ => by ring

/-- the fourth moment of the total of `c` over the designated labels of one side -/
theorem side_four_bounded {c : Fin n → ℝ} (hc : Centred m c) {A : ℝ} (A0 : 0 < A) (cb : ∀ x, |c x| ≤ A) {I : Finset (Fin n)} (hI : IsSide n m I)
    {D : ℕ} (hD1 : 1 ≤ D) (hDI : D ≤ I.card) (hκ : (D : ℝ) ≤ κ * I.card) (hφ : √(normSq φ) ≤ β * √I.card)
    {W : ℝ} (W0 : 0 ≤ W) (hW : W ≤ 1 + √(normSq φ)) (hwW : ∀ x, wt m φ x ≤ W) :
    LastTools.wmean I (wt m φ) D (fun S => (lin c S) ^ 4) ≤
      7776 * (A * (1 + √(3 * κ * W * (normSq c / A ^ 2)))) ^ 4 + 27 * ((κ + κ) * (√(normSq c) * √(normSq φ))) ^ 4 := by
  have hr := s.hr
  have h0 : 0 < I.card := by omega
  have M0 : (0 : ℝ) < I.card := by exact_mod_cast h0
  have k0 := g.k0; have b0 := g.b0
  have hc' : lin c I = 0 := by rcases hI with rfl | rfl; exacts [hc.1, hc.2]
  obtain ⟨_, E⟩ := shift_side g hr h0 hφ hD1 hκ hc'
  have w0 : ∀ x ∈ I, 0 < wt m φ x := fun x _ => g.e0.trans_le (wt_pos g x)
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have b1 : β ≤ 1 / 8 := by have := g.hβ; have := g.e1; nlinarith
  have nI : √(∑ x ∈ I, (wt m φ x - 1) ^ 2) ≤ √(normSq φ) := Real.sqrt_le_sqrt (wt_sum φ I)
  have sum : |∑ x ∈ I, wt m φ x - I.card| ≤ β * I.card := by
    have e : ∑ x ∈ I, wt m φ x - I.card = ∑ x ∈ I, 1 * (wt m φ x - 1) := by simp
    rw [e]
    have h1 : |∑ x ∈ I, 1 * (wt m φ x - 1)| ≤ √(∑ x ∈ I, (1 : ℝ) ^ 2) * √(∑ x ∈ I, (wt m φ x - 1) ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]; exact Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq _ _ _)
    refine h1.trans ?_
    have : ∑ x ∈ I, (1 : ℝ) ^ 2 = I.card := by simp
    rw [this]
    calc _ ≤ √I.card * (β * √I.card) := by gcongr; exact nI.trans hφ
      _ = β * (√I.card * √I.card) := by ring
      _ = _ := by rw [Real.mul_self_sqrt M0.le]
  have sw : 7 / 8 * (I.card : ℝ) ≤ ∑ x ∈ I, wt m φ x := by have := (abs_le.mp sum).1; nlinarith
  have DW : (D : ℝ) * W ≤ β * I.card := by
    calc (D : ℝ) * W ≤ κ * I.card * W := mul_le_mul_of_nonneg_right hκ (by positivity)
      _ = κ * W * I.card := by ring
      _ ≤ β * I.card := by
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hW k0).trans g.small) M0.le
  have hp : ∀ x ∈ I, LastTools.wincl I (wt m φ) D {x} ≤ 3 * κ * W := fun x hx => by
    refine (LastTools.wincl_le_dens w0 (fun y _ => hwW y) hDI (by nlinarith) (by linarith) hx).trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : (D : ℝ) ≤ κ * I.card := hκ
    nlinarith [mul_le_mul_of_nonneg_left this W0, mul_nonneg (mul_nonneg k0 W0) M0.le]
  rw [show κ + κ = 2 * κ by ring]
  have := LastTools.wmean_four w0 hDI (c := c) (A := A) (p := 3 * κ * W) (Q := normSq c / A ^ 2) (E := 2 * κ * (√(normSq c) * √(normSq φ))) A0
    (fun x _ => cb x) (mul_nonneg (mul_nonneg (by norm_num) k0) W0) hp ?_ (by unfold normSq; positivity) E
  · simpa only [lin] using this
  · rw [mul_div_cancel₀ _ (by positivity)]
    exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

theorem side_four {c : Fin n → ℝ} (hc : Centred m c) {A : ℝ} (A0 : 0 < A) (cb : ∀ x, |c x| ≤ A) {I : Finset (Fin n)} (hI : IsSide n m I)
    {D : ℕ} (hD1 : 1 ≤ D) (hDI : D ≤ I.card) (hκ : (D : ℝ) ≤ κ * I.card) (hφ : √(normSq φ) ≤ β * √I.card) :
    LastTools.wmean I (wt m φ) D (fun S => (lin c S) ^ 4) ≤
      7776 * (A * (1 + √(3 * κ * (1 + √(normSq φ)) * (normSq c / A ^ 2)))) ^ 4 + 27 * ((κ + κ) * (√(normSq c) * √(normSq φ))) ^ 4 :=
    side_four_bounded s g hc A0 cb hI hD1 hDI hκ hφ (by positivity) le_rfl (wt_le m φ)

end

theorem mu_hole {c : Fin n → ℝ} {I H : Finset (Fin n)} (hc : lin c I = 0) (hH : H ⊆ I) : mu c (I \ H) = -lin c H / (I \ H).card := by
  unfold mu lin at *
  rw [sum_sdiff_eq_sub hH, hc, zero_sub]

/-- the difference of the scores in terms of the designated totals -/
theorem score_gap {c : Fin n → ℝ} (hc : Centred m c) (hm : 0 < m) {Hs Rs Xs : Finset (Fin n)} (hH : Hs ⊆ inside n m) (hR : Rs ⊆ (inside n m)ᶜ)
    (hXH : Disjoint Xs Hs) (hX : Disjoint Xs Rs ∨ Rs ⊆ Xs) :
    |lin c Xs - √m * freeY m c Hs Rs Xs| ≤ |lin c Hs| + |lin c Rs| := by
  have k1 : (Xs ∩ inside n m).card ≤ (inside n m \ Hs).card := card_le_card fun x hx => by
    rw [mem_inter] at hx; exact mem_sdiff.mpr ⟨hx.2, disjoint_left.mp hXH hx.1⟩
  have k2 : ((Xs ∩ (inside n m)ᶜ) \ Rs).card ≤ ((inside n m)ᶜ \ Rs).card := card_le_card fun x hx => by
    simp only [mem_sdiff, mem_inter] at hx ⊢; exact ⟨hx.1.2, hx.2⟩
  have P0 : 0 < √(m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  unfold freeY
  rw [mul_div_cancel₀ _ P0.ne', mu_hole hc.1 hH, mu_hole hc.2 hR]
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have e1 : lin c Xs = ∑ x ∈ Xs ∩ inside n m, c x + ∑ x ∈ (Xs ∩ (inside n m)ᶜ) \ Rs, c x + lin c (Xs ∩ Rs) := by
    have hR' : ∀ x ∈ Rs, x ∉ inside n m := fun x hx => mem_compl.mp (hR hx)
    have d : Xs = (Xs ∩ inside n m ∪ (Xs ∩ (inside n m)ᶜ) \ Rs) ∪ Xs ∩ Rs := by
      ext x; simp only [mem_union, mem_inter, mem_sdiff, mem_compl]
      by_cases h1 : x ∈ inside n m <;> by_cases h2 : x ∈ Rs <;> simp [h1, h2]
    have d1 : Disjoint (Xs ∩ inside n m) ((Xs ∩ (inside n m)ᶜ) \ Rs) := disjoint_left.mpr fun x h h' => by
      simp only [mem_inter, mem_sdiff, mem_compl] at h h'; exact h'.1.2 h.2
    have d2 : Disjoint (Xs ∩ inside n m ∪ (Xs ∩ (inside n m)ᶜ) \ Rs) (Xs ∩ Rs) := disjoint_left.mpr fun x h h' => by
      simp only [mem_union, mem_inter, mem_sdiff, mem_compl] at h h'
      rcases h with h | h
      · exact hR' x h'.2 h.2
      · exact h.2 h'.2
    unfold lin; conv_lhs => rw [d]
    rw [sum_union d2, sum_union d1]
  set a := lin c Hs; set b := lin c Rs
  set p := ((Xs ∩ inside n m).card : ℝ); set q := (((Xs ∩ (inside n m)ᶜ) \ Rs).card : ℝ)
  set P := ((inside n m \ Hs).card : ℝ); set Q := (((inside n m)ᶜ \ Rs).card : ℝ)
  have pP : p ≤ P := by simp only [p, P]; exact_mod_cast k1
  have qQ : q ≤ Q := by simp only [q, Q]; exact_mod_cast k2
  have f1 : |p * (-a / P)| ≤ |a| := by
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ P by positivity) with h | h
    · rw [← h]; simp
    · rw [abs_mul, abs_div, abs_neg, abs_of_pos h, abs_of_nonneg (by positivity : (0 : ℝ) ≤ p)]
      rw [mul_div_assoc', div_le_iff₀ h]; nlinarith [abs_nonneg a]
  have f2 : |q * (-b / Q) + lin c (Xs ∩ Rs)| ≤ |b| := by
    have q0 : (0 : ℝ) ≤ q := by positivity
    rcases hX with h | h
    · rw [disjoint_iff_inter_eq_empty.mp h]
      simp only [lin, sum_empty, add_zero]
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ Q by positivity) with h | h
      · rw [← h]; simp
      · rw [abs_mul, abs_div, abs_neg, abs_of_pos h, abs_of_nonneg q0, mul_div_assoc', div_le_iff₀ h]; nlinarith [abs_nonneg b]
    · rw [inter_eq_right.mpr h]
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ Q by positivity) with h | h
      · rw [← h]; simp; exact le_rfl
      · have : q * (-b / Q) + b = (1 - q / Q) * b := by field_simp; ring
        rw [this, abs_mul]
        have t1 : 0 ≤ 1 - q / Q := by rw [sub_nonneg, div_le_one h]; exact qQ
        have t2 : 1 - q / Q ≤ 1 := by have : 0 ≤ q / Q := by positivity
                                      linarith
        rw [abs_of_nonneg t1]; nlinarith [abs_nonneg b]
  rw [e1]
  have : ∑ x ∈ Xs ∩ inside n m, c x + ∑ x ∈ (Xs ∩ (inside n m)ᶜ) \ Rs, c x + lin c (Xs ∩ Rs) -
      (∑ x ∈ Xs ∩ inside n m, c x - p * (-a / P) + (∑ x ∈ (Xs ∩ (inside n m)ᶜ) \ Rs, c x - q * (-b / Q))) = p * (-a / P) + (q * (-b / Q) + lin c (Xs ∩ Rs)) := by ring
  rw [this]
  exact (abs_add_le _ _).trans (add_le_add f1 f2)

theorem smul_disj' (σ : Equiv.Perm (Fin n)) {A B : Finset (Fin n)} (h : Disjoint A B) : Disjoint (σ • A) (σ • B) := disjoint_left.mpr fun x hx hx' => by
  obtain ⟨y, rfl⟩ := σ.surjective x
  rw [mem_smul'] at hx hx'; exact disjoint_left.mp h hx hx'

/-- the bound of Lemma 58 (a) for one side -/
noncomputable def side4 (A κ : ℝ) (φ c : Fin n → ℝ) : ℝ :=
  7776 * (A * (1 + √(3 * κ * (1 + √(normSq φ)) * (normSq c / A ^ 2)))) ^ 4 + 27 * ((κ + κ) * (√(normSq c) * √(normSq φ))) ^ 4

noncomputable def side4Bounded (A κ W : ℝ) (φ c : Fin n → ℝ) : ℝ :=
  7776 * (A * (1 + √(3 * κ * W * (normSq c / A ^ 2)))) ^ 4 + 27 * ((κ + κ) * (√(normSq c) * √(normSq φ))) ^ 4

theorem tilt_nonneg {φ : Fin n → ℝ} {ε₀ κ β : ℝ} (g : Mildly r n t u m φ ε₀ κ β) (H R : Finset (Fin n)) : 0 ≤ tilt n m t u φ H R := by
  have w0 : ∀ x, 0 ≤ wt m φ x := fun x => g.e0.le.trans (wt_pos g x)
  refine mul_nonneg ?_ ?_ <;>
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun x _ => w0 x)) (LastTools.es_nonneg (fun x _ => w0 x) _)

/-- **Lemma 58 (a).** `Y - Y′` for the row `i`, `Y` the true score of the row at offset zero, `Y′` the recentred score of its free labels. With `κ` of the
order of the density `h`, `‖c‖ ≤ C S` and `‖φ‖ ≤ C S` the bound is `(C / P)⁴ (1 + √h S + h S²)⁴`. -/
theorem lemma58a_bounded (s : Frame r n t u d m K L) {φ : Fin n → ℝ} {ε₀ κ β : ℝ} (g : Mildly r n t u m φ ε₀ κ β) (h2t : 2 ≤ t) {c : Fin n → ℝ} (hc : Centred m c)
    {A : ℝ} (A0 : 0 < A) (cb : ∀ x, |c x| ≤ A) (rep : Finset ℕ) (i : ℕ)
    {W : ℝ} (W0 : 0 ≤ W) (hW : W ≤ 1 + √(normSq φ)) (hwW : ∀ x, wt m φ x ≤ W) :
    dmean n m t u (tilt n m t u φ) (fun σ => (lin c (σ • rowPos n m d (repN t u rep i) K) / √m -
        freeY m c (σ • holes n m t) (σ • reps n (u + t - 1)) (σ • rowPos n m d (repN t u rep i) K)) ^ 4) ≤ 16 * side4Bounded A κ W φ c / m ^ 2 := by
  classical
  obtain ⟨hr, hm, hu, ht, hL, hK, he, htK⟩ := id s
  have hmn := s.mln; have b6 := s.mn; have hNN := s.hN; have hKd := s.hKd
  have x1 : (3 : ℤ) * (d - K) ≤ r * (d - K) := by gcongr <;> omega
  set D := u + t - 1 with hD
  set E := repN t u rep i with hE
  have rN : E = D ∨ E = 0 := by rw [hE, repN_cases]; split <;> simp [hD]
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have P0 : 0 < √(m : ℝ) := Real.sqrt_pos.mpr m0
  have P2 : √(m : ℝ) ^ 2 = m := Real.sq_sqrt m0.le
  have sH : holes n m t ⊆ inside n m := fun x hx => by
    have : m < x.val + t ∧ x.val < m := by simpa [holes] using hx
    exact mem_inside.mpr this.2
  have sR : reps n D ⊆ (inside n m)ᶜ := fun x hx => by
    have : n - D ≤ x.val := by simpa [reps] using hx
    rw [mem_compl, mem_inside]; omega
  have dXH : Disjoint (rowPos n m d E K) (holes n m t) := disjoint_left.mpr fun x h h' => by
    simp only [rowPos, holes, mem_filter, mem_univ, true_and] at h h'
    have : K ≤ r * K := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have dXR : Disjoint (rowPos n m d E K) (reps n D) ∨ reps n D ⊆ rowPos n m d E K := by
    rcases rN with h | h
    · right; intro x hx
      rw [h]
      simp only [rowPos, reps, mem_filter, mem_univ, true_and] at hx ⊢; omega
    · left; refine disjoint_left.mpr fun x h1 h2 => ?_
      rw [h] at h1
      simp only [rowPos, reps, mem_filter, mem_univ, true_and] at h1 h2
      have : 1 ≤ (r + 2) * ((r - 1) * L + r) := le_trans (by norm_num : 1 ≤ 1 * 1) (Nat.mul_le_mul (by omega) (by omega))
      omega
  have pt : ∀ σ ∈ sides n m, (lin c (σ • rowPos n m d E K) / √m - freeY m c (σ • holes n m t) (σ • reps n D) (σ • rowPos n m d E K)) ^ 4 ≤
      8 * (lin c (σ • holes n m t) ^ 4 + lin c (σ • reps n D) ^ 4) / m ^ 2 := fun σ hσ => by
    have k := score_gap hc (by omega) (Hs := σ • holes n m t) (Rs := σ • reps n D) (Xs := σ • rowPos n m d E K)
      (by rw [← smul_inside hσ]; exact smul_finset_subset_smul_finset sH) (by rw [← smul_side (.inr rfl) hσ]; exact smul_finset_subset_smul_finset sR)
      (smul_disj' σ dXH) (dXR.elim (fun h => .inl (smul_disj' σ h)) fun h => .inr (smul_finset_subset_smul_finset h))
    set a := lin c (σ • holes n m t); set b := lin c (σ • reps n D)
    set z := lin c (σ • rowPos n m d E K) - √m * freeY m c (σ • holes n m t) (σ • reps n D) (σ • rowPos n m d E K)
    have e : lin c (σ • rowPos n m d E K) / √m - freeY m c (σ • holes n m t) (σ • reps n D) (σ • rowPos n m d E K) = z / √m := by
      simp only [z]; field_simp
    rw [e, div_pow, show √(m : ℝ) ^ 4 = (m : ℝ) ^ 2 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, P2]]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have z4 : z ^ 4 ≤ (|a| + |b|) ^ 4 := by
      calc z ^ 4 = |z| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) k 4
    have : (|a| + |b|) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
      have h1 : (|a| + |b|) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
      have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
    linarith
  have g0 := tilt_nonneg g
  obtain ⟨t1, _⟩ := tilt_sides s g fun S => lin c S ^ 4
  obtain ⟨_, t2⟩ := tilt_sides s g fun S => lin c S ^ 4
  have c1 := side_four_bounded s g hc A0 cb (I := inside n m) (.inl rfl) (D := t - 1) (by omega) (by rw [card_inside hmn]; omega)
    (by rw [card_inside hmn]; exact g.hi) (by rw [card_inside hmn]; exact g.mi) W0 hW hwW
  have c2 := side_four_bounded s g hc A0 cb (I := (inside n m)ᶜ) (.inr rfl) (D := u + t - 1) (by omega) (by rw [card_outside hmn]; omega)
    (by rw [card_outside hmn]; exact g.ho) (by rw [card_outside hmn]; exact g.mo) W0 hW hwW
  calc _ ≤ dmean n m t u (tilt n m t u φ) (fun σ => 8 * (lin c (σ • holes n m t) ^ 4 + lin c (σ • reps n D) ^ 4) / m ^ 2) :=
        avg_mono fun σ hσ => mul_le_mul_of_nonneg_left (pt σ hσ) (g0 _ _)
    _ = 8 / m ^ 2 * (dmean n m t u (tilt n m t u φ) (fun σ => lin c (σ • holes n m t) ^ 4) + dmean n m t u (tilt n m t u φ) (fun σ => lin c (σ • reps n D) ^ 4)) := by
        unfold dmean; rw [← avg_add, ← avg_mul]; exact avg_congr fun σ _ => by ring
    _ ≤ 8 / m ^ 2 * (side4Bounded A κ W φ c + side4Bounded A κ W φ c) := by
        rw [t1, t2]; exact mul_le_mul_of_nonneg_left (add_le_add c1 c2) (by positivity)
    _ = _ := by ring

/-- Lemma 58(a) with the weight bound obtained from the full norm of the tilt. -/
theorem lemma58a (s : Frame r n t u d m K L) {φ : Fin n → ℝ} {ε₀ κ β : ℝ} (g : Mildly r n t u m φ ε₀ κ β) (h2t : 2 ≤ t) {c : Fin n → ℝ} (hc : Centred m c)
    {A : ℝ} (A0 : 0 < A) (cb : ∀ x, |c x| ≤ A) (rep : Finset ℕ) (i : ℕ) :
    dmean n m t u (tilt n m t u φ) (fun σ => (lin c (σ • rowPos n m d (repN t u rep i) K) / √m -
        freeY m c (σ • holes n m t) (σ • reps n (u + t - 1)) (σ • rowPos n m d (repN t u rep i) K)) ^ 4) ≤ 16 * side4 A κ φ c / m ^ 2 := by
  simpa only [side4, side4Bounded] using
    lemma58a_bounded s g h2t hc A0 cb rep i (by positivity) le_rfl (wt_le m φ)

end Last
