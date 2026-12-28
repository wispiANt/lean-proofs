module

public import BoundProof.First45.CaseB

@[expose] public section

open Finset LastStretch One31
namespace First45

/-- avoiding `Y` labels one after the other -/
theorem choose_steps {N K : ℕ} {ρ : ℝ} (Y : ℕ) (hY : Y ≤ N) (hρ1 : ρ ≤ 1)
    (h : ∀ i < Y, (K:ℝ) ≤ ρ * ((N:ℝ) - i)) : (1-ρ)^Y * N.choose K ≤ ((N-Y).choose K : ℝ) := by
  induction Y with
  | zero => simp
  | succ Y ih =>
    have h1 := ih (by omega) fun i hi => h i (by omega)
    have h2 := choose_avoid (N-Y) K 1 (by omega)
    rw [show N - Y - 1 = N - (Y+1) by omega] at h2
    have h3 := h Y (by omega)
    have hN : (0:ℝ) < (N-Y : ℕ) := by exact_mod_cast (by omega : 0 < N - Y)
    have e : ((N-Y : ℕ):ℝ) = N - Y := Nat.cast_sub (by omega)
    have h4 : ((1:ℕ):ℝ) * K / (N-Y : ℕ) ≤ ρ := by
      rw [div_le_iff₀ hN, e]; push_cast; linarith
    have h5 : (0:ℝ) ≤ (N-Y).choose K := Nat.cast_nonneg _
    calc _ = (1-ρ) * ((1-ρ)^Y * N.choose K) := by ring
      _ ≤ (1-ρ) * (N-Y).choose K := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ _ := (mul_le_mul_of_nonneg_right (by linarith) h5).trans h2

theorem avg_part_ge {U V : Finset ℕ} {a : ℕ} {f : Finset ℕ → ℝ} (hU : U ⊆ V) (ha : a ≤ U.card) (hf : ∀ A, 0 ≤ f A) :
    ((U.card.choose a : ℝ) / V.card.choose a) * avg U a f ≤ avg V a f := by
  have hU' := choose_pos' ha
  have hV := choose_pos' (V := V) (a := a) (ha.trans (card_le_card hU))
  have h2 : ∑ A ∈ U.powersetCard a, f A ≤ ∑ A ∈ V.powersetCard a, f A :=
    sum_le_sum_of_subset_of_nonneg (powersetCard_mono hU) fun A _ _ => hf A
  unfold avg
  rw [show ((U.card.choose a : ℝ) / V.card.choose a) * ((∑ A ∈ U.powersetCard a, f A) / U.card.choose a) =
    (∑ A ∈ U.powersetCard a, f A) / V.card.choose a by field_simp]
  gcongr

theorem avg_part_le {U V : Finset ℕ} {a : ℕ} {f : Finset ℕ → ℝ} (hU : U ⊆ V) (ha : a ≤ U.card) (hf : ∀ A, 0 ≤ f A)
    (hf1 : ∀ A, f A ≤ 1) : avg V a f ≤ avg U a f + (1 - (U.card.choose a : ℝ) / V.card.choose a) := by
  have hU' := choose_pos' ha
  have haV := ha.trans (card_le_card hU)
  have hV := choose_pos' (V := V) haV
  have h := avg_part_ge (f := fun A => 1 - f A) hU ha fun A => sub_nonneg.mpr (hf1 A)
  rw [avg_sub, avg_sub, avg_const ha, avg_const haV] at h
  have h1 : (U.card.choose a : ℝ) / V.card.choose a ≤ 1 := by
    rw [div_le_one hV]; exact_mod_cast Nat.choose_le_choose a (card_le_card hU)
  have h2 := avg_nonneg (V := U) (a := a) fun A _ _ => hf A
  nlinarith

/-- lower bounds for `r` -/
structure Big (α ε : ℝ) (z₀ r : ℕ) : Prop where
  b1 : 8 ≤ α * r
  b2 : 800 * z₀ ≤ α * r
  b3 : 4 * z₀ ≤ α * ε * r
  b4 : 16 * (2/(r:ℝ))^(α/2) ≤ 1/8
  b5 : 16/3 * Real.exp (-(ε*r/2)) ≤ α^2*ε/640

variable {α ε δ : ℝ} {z₀ r t n K g P₀ P : ℕ} {D : Finset (Finset ℕ)}

namespace Bd
variable (B : Bd α ε δ z₀ r t n K g P₀ 0 P D)
include B

theorem hMt : ((n-P : ℕ):ℝ) = t + r*K := by
  have : n - P = t + r*K := by have := B.Pn; omega
  rw [this]; push_cast; ring

/-- `(3.4)` for a cut `Y` where the partners would have no witness -/
theorem no_partners {Y : ℕ} (hY : Y + K ≤ n - P) (hr : 4 ≤ α * r)
    (hno : ¬ ∃ A G : Fin (r-1) → Finset ℕ,
      (∀ i, A i ⊆ Ico (P+Y) n ∧ (A i).card = K ∧ G i ⊆ range P ∧ (G i).card = g ∧ (A i ⊆ Ico P n ∧ A i ∪ G i ∈ D)) ∧
      (∀ y < P, ∃ i, y ∈ G i) ∧
      ∀ y ≤ n - P, ((∑ i, (A i ∩ Ico P (P+y)).card : ℕ) : ℝ) ≤ (1 - α) * y + z₀) :
    ((n-P-Y).choose K : ℝ) / (n-P).choose K < 1 - ε/2 ∧
      α^2*ε/640 * (g/P) * ((n-P-Y).choose K / (n-P).choose K) < δ := by
  have hPn : P ≤ n := by have := B.Pn; omega
  have hr8 := B.hr
  have hg := B.hg; have gP := B.gP'; have hP := B.Ppos; have e0 := B.e0; have a0 := B.a0; have d0 := B.d0
  have hPP : P₀ = P := by have := B.hb; omega
  set U := Ico (P+Y) n with hU
  set V := Ico P n with hV
  have hUV : U ⊆ V := Ico_subset_Ico_left (by omega)
  have hUc : U.card = n-P-Y := by rw [Nat.card_Ico]; omega
  have hVc : V.card = n-P := Nat.card_Ico _ _
  have hKU : K ≤ U.card := by omega
  set π : ℝ := ((n-P-Y).choose K : ℝ) / (n-P).choose K with hπ
  have hπ0 : 0 < π := by
    have h1 := choose_pos' hKU; have h2 := choose_pos' (hKU.trans (card_le_card hUV))
    rw [hUc] at h1; rw [hVc] at h2; positivity
  have hge : ∀ f : Finset ℕ → ℝ, (∀ A, 0 ≤ f A) → π * avg U K f ≤ avg V K f := fun f hf => by
    have := avg_part_ge hUV hKU hf; rwa [hUc, hVc] at this
  have hle : ∀ f : Finset ℕ → ℝ, (∀ A, 0 ≤ f A) → (∀ A, f A ≤ 1) → avg V K f ≤ avg U K f + (1 - π) := fun f hf hf1 => by
    have := avg_part_le hUV hKU hf hf1; rwa [hUc, hVc] at this
  set μ₀ : ℝ := α^2*ε/640 with hμ
  have hμ0 : 0 < μ₀ := by positivity
  have hδμ : δ ≤ μ₀/4 := by have := B.d1; rw [hμ]; linarith
  set p : ℝ := g/P with hp
  have hp0 : 0 < p := by have := B.g1; positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hP]; exact_mod_cast gP
  -- the missing proportion on the smaller block
  have hm : π * avg (range P) g (fun G => avg U K fun A => ind (¬ A ∪ G ∈ D)) ≤ δ := by
    rw [← avg_mul_left]
    have h1 : avg (range P) g (fun G => π * avg U K fun A => ind (¬ A ∪ G ∈ D)) ≤ mis n P K g D :=
      avg_mono fun G _ _ => hge _ fun _ => ind_nonneg _
    exact h1.trans (hPP ▸ B.miss)
  have hrow : ∀ y < P, g - 1 ≤ ((range P).erase y).card := fun y hy => by
    rw [card_erase_of_mem (mem_range.mpr hy), card_range]; omega
  have main : avg (range P) g (fun G => avg U K fun A => ind (¬ A ∪ G ∈ D)) ≤ μ₀ →
      (∀ y < P, ε/4 ≤ avg ((range P).erase y) (g-1) (fun G => avg U K fun A => ind (A ∪ insert y G ∈ D))) → False := by
    intro h1 h2
    refine hno (Pdat.partners (α := α) (ε := ε) (r := r) (R := fun A G => A ⊆ Ico P n ∧ A ∪ G ∈ D)
      ⟨B.a0, B.a1, B.e0, by linarith [B.e1], B.hz, B.hr, by omega, B.Kr, B.hg, B.g58, ?_, ?_, Nat.sub_le _ _, ?_, ?_, ?_⟩)
    · have h1 := B.H2; rwa [hPP] at h1
    · rw [Nat.cast_sub (by omega)]; push_cast; linarith
    · intro A G hG h x hx y hy hyG
      exact ⟨h.1, left_un B.F h.1 hG h.2 hx hy hyG⟩
    · refine le_trans (le_of_eq ?_) h1
      exact avg_congr fun G _ _ => avg_congr fun A hA _ => by
        congr 1; exact propext ⟨fun h h' => h ⟨hA.trans hUV, h'⟩, fun h h' => h h'.2⟩
    · intro y hy
      refine (h2 y hy).trans (le_of_eq ?_)
      exact avg_congr fun G _ _ => avg_congr fun A hA _ => by
        congr 1; exact propext ⟨fun h => ⟨hA.trans hUV, h⟩, fun h => h.2⟩
  constructor
  · by_contra h
    push Not at h
    refine main ?_ fun y hy => ?_
    · have h1 : 0 ≤ avg (range P) g (fun G => avg U K fun A => ind (¬ A ∪ G ∈ D)) :=
        avg_nonneg fun _ _ _ => avg_nonneg fun _ _ _ => ind_nonneg _
      have := B.e1
      nlinarith
    · have h1 := B.good y hy
      rw [hPP] at h1
      have h2 : dgr n P K g D y ≤ avg ((range P).erase y) (g-1)
          (fun G => (avg U K fun A => ind (A ∪ insert y G ∈ D)) + (1 - π)) :=
        avg_mono fun G _ _ => hle _ (fun _ => ind_nonneg _) fun _ => ind_le _
      rw [avg_add, avg_const (hrow y hy)] at h2; linarith
  · by_contra h
    push Not at h
    refine main ?_ fun y hy => ?_
    · refine le_of_mul_le_mul_left ?_ hπ0
      calc _ ≤ δ := hm
        _ ≤ μ₀ * p * π := h
        _ ≤ μ₀ * 1 * π := by gcongr
        _ = _ := by ring
    · -- one label
      have h1 := avg_split (V := range P) (a := g-1) (mem_range.mpr hy) (by rw [card_range]; omega)
        (fun G => avg V K fun A => ind (¬ A ∪ G ∈ D))
      have e : ((g-1 : ℕ):ℝ) + 1 = g := by rw [Nat.cast_sub hg]; push_cast; ring
      rw [Nat.sub_add_cancel hg, e, card_range] at h1
      have h2 : 0 ≤ avg ((range P).erase y) g (fun G => avg V K fun A => ind (¬ A ∪ G ∈ D)) :=
        avg_nonneg fun _ _ _ => avg_nonneg fun _ _ _ => ind_nonneg _
      have h3 : mis n P K g D ≤ δ := hPP ▸ B.miss
      have h4 : p * avg ((range P).erase y) (g-1) (fun G => avg V K fun A => ind (¬ A ∪ insert y G ∈ D)) ≤ δ := by
        refine le_trans ?_ h3
        rw [mis, h1]
        have := mul_nonneg (sub_nonneg.mpr hp1) h2
        linarith
      have h5 : π * avg ((range P).erase y) (g-1) (fun G => avg U K fun A => ind (¬ A ∪ insert y G ∈ D)) ≤
          avg ((range P).erase y) (g-1) (fun G => avg V K fun A => ind (¬ A ∪ insert y G ∈ D)) := by
        rw [← avg_mul_left]
        exact avg_mono fun G _ _ => hge _ fun _ => ind_nonneg _
      have h6 : avg ((range P).erase y) (g-1) (fun G => avg U K fun A => ind (¬ A ∪ insert y G ∈ D)) ≤ μ₀ := by
        refine le_of_mul_le_mul_left ?_ (mul_pos hp0 hπ0)
        calc _ = p * (π * avg ((range P).erase y) (g-1) (fun G => avg U K fun A => ind (¬ A ∪ insert y G ∈ D))) := by ring
          _ ≤ p * _ := mul_le_mul_of_nonneg_left h5 hp0.le
          _ ≤ δ := h4
          _ ≤ μ₀ * p * π := h
          _ = _ := by ring
      simp only [ind_compl] at h6
      have h7 : ∀ G, avg U K (fun A => 1 - ind (A ∪ insert y G ∈ D)) = 1 - avg U K fun A => ind (A ∪ insert y G ∈ D) :=
        fun G => by rw [avg_sub, avg_const hKU]
      simp only [h7] at h6
      rw [avg_sub, avg_const (hrow y hy)] at h6
      have h8 : μ₀ ≤ 1/640 := by
        have := B.e1; have := B.a1
        have : α^2 ≤ 1 := by nlinarith
        rw [hμ]; nlinarith
      have := B.e1
      linarith

/-- a member of larger rank has many labels in a long window, and then many sets are missing -/
theorem long_window (hG : Big α ε z₀ r) (ht : r ≤ 100*t) {E : Finset ℕ} (hE : E ∈ D) {j : ℕ} (hj : 1 ≤ j)
    (hEj : (E \ range P).card = K + j) :
    ∃ y ≤ n - P, ε*r/2 < y ∧ α^2*ε/640 * (g/P) * Real.exp (-(2*y/r)) < δ ∧
      (j:ℝ) + α*y ≤ (E ∩ Ico P (P+y)).card + z₀ := by
  classical
  have hr8 := B.r8; have a0 := B.a0; have a1 := B.a1; have hM := B.hMt; have hPn := B.Pn
  have b1 := hG.b1; have b2 := hG.b2
  let Q : ℕ → Prop := fun y => (j:ℝ) + α*y ≤ (E ∩ Ico P (P+y)).card + z₀
  set Y := Nat.findGreatest Q (n-P) with hY
  have hYn : Y ≤ n - P := Nat.findGreatest_le _
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hz0 : (0:ℝ) ≤ z₀ := Nat.cast_nonneg _
  have ht' : (r:ℝ) ≤ 100*t := by exact_mod_cast ht
  have hYb : α * Y ≤ K + z₀ := by
    rcases Nat.eq_zero_or_pos Y with h | h
    · rw [h]; simp; positivity
    · have h1 : Q Y := Nat.findGreatest_of_ne_zero hY.symm h.ne'
      have h2 := cut_high (P := P) Y E
      have h3 : ((E ∩ Ico P (P+Y)).card : ℝ) ≤ K + j := by exact_mod_cast (by omega : (E ∩ Ico P (P+Y)).card ≤ K + j)
      have h1 : (j:ℝ) + α*Y ≤ (E ∩ Ico P (P+Y)).card + z₀ := h1
      linarith
  have hY4 : (Y:ℝ) ≤ (n-P : ℕ) / 4 := by
    rw [hM]
    have h1 : α * (4*Y) ≤ α * (t + r*K) := by nlinarith
    have := le_of_mul_le_mul_left h1 a0
    linarith
  have hKM : (K:ℝ) * r ≤ (n-P : ℕ) := by rw [hM]; nlinarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  have hMpos : (0:ℝ) < (n-P : ℕ) := by rw [hM]; nlinarith
  have hYK : Y + K ≤ n - P := by
    have : (Y:ℝ) + K ≤ (n-P : ℕ) := by nlinarith
    exact_mod_cast this
  obtain ⟨h1, h2⟩ := B.no_partners hYK (by linarith) (by
    rintro ⟨A, G, k1, k2, k3⟩
    obtain ⟨y, y1, y2⟩ := wit_block (s := r-1) (h := 1) (by have := B.hr; omega) B.F B.Pn
      (fun i => ⟨(k1 i).2.2.2.2.1, (k1 i).2.1, (k1 i).2.2.1, (k1 i).2.2.2.2.2⟩) k2 hE hEj (by omega)
    rcases Nat.lt_or_ge Y y with h | h
    · refine Nat.findGreatest_is_greatest (P := Q) h y1 ?_
      have h3 := k3 y y1
      have h4 : (y:ℝ) + j ≤ (∑ i, (A i ∩ Ico P (P+y)).card : ℕ) + (E ∩ Ico P (P+y)).card := by
        exact_mod_cast (by omega : y + j ≤ ∑ i, (A i ∩ Ico P (P+y)).card + (E ∩ Ico P (P+y)).card)
      change (j:ℝ) + α*y ≤ (E ∩ Ico P (P+y)).card + z₀
      linarith
    · have h3 : ∀ i, (A i ∩ Ico P (P+y)).card = 0 := fun i => by
        rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]
        refine disjoint_left.mpr fun x hx hx' => ?_
        have := mem_Ico.mp ((k1 i).1 hx); have := mem_Ico.mp hx'; omega
      have h4 : (E ∩ Ico P (P+y)).card ≤ y := by
        have := card_le_card (inter_subset_right (s₁ := E) (s₂ := Ico P (P+y)))
        rwa [Nat.card_Ico, Nat.add_sub_cancel_left] at this
      simp only [h3, sum_const_zero] at y2; omega)
  have hYr : ε*r/2 < Y := by
    have h3 := choose_avoid (n-P) K Y hYn
    have h4 := choose_pos' (V := range (n-P)) (a := K) (by rw [card_range]; omega)
    rw [card_range] at h4
    rw [← le_div_iff₀ h4] at h3
    have h5 : (Y:ℝ) * K / (n-P : ℕ) ≤ Y / r := by
      rw [div_le_div_iff₀ hMpos (by linarith)]
      have : (0:ℝ) ≤ Y := Nat.cast_nonneg _
      nlinarith
    have h6 : ε/2 < Y/r := by linarith
    rw [lt_div_iff₀ (by linarith)] at h6; linarith
  have hY0 : Y ≠ 0 := by
    have := B.e0
    have : (0:ℝ) < Y := lt_of_le_of_lt (by positivity) hYr
    exact_mod_cast this.ne'
  refine ⟨Y, hYn, hYr, lt_of_le_of_lt ?_ h2, Nat.findGreatest_of_ne_zero hY.symm hY0⟩
  have h3 := choose_steps (N := n-P) (K := K) (ρ := 4/(3*r)) Y hYn (by rw [div_le_one (by linarith)]; linarith) (by
    intro i hi
    have hi' : (i:ℝ) ≤ Y := by exact_mod_cast hi.le
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith)
  have h4 := choose_pos' (V := range (n-P)) (a := K) (by rw [card_range]; omega)
  rw [card_range] at h4
  rw [← le_div_iff₀ h4] at h3
  have h5 : Real.exp (-(2*Y/r)) ≤ (1 - 4/(3*r))^Y := by
    have h6 : Real.exp (-(2/r)) ≤ 1 - 4/(3*r) := by
      have h7 : (2:ℝ)/r ≤ 1/4 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h8 : (0:ℝ) < 2/r := by positivity
      have h9 := Real.abs_exp_sub_one_sub_id_le (x := -(2/r)) (by rw [abs_neg, abs_of_pos h8]; linarith)
      have h10 := le_abs_self (Real.exp (-(2/r)) - 1 - -(2/r))
      have h11 : (4:ℝ)/(3*r) = 2/3 * (2/r) := by field_simp; norm_num
      rw [h11]; nlinarith
    calc _ = Real.exp (-(2/r))^Y := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h6 _
  have := B.e0; have := B.Ppos
  gcongr
  exact h5.trans h3

end Bd
end First45
