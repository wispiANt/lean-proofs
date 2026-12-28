module

public import Joined.First45.Bad
public import Joined.First45.Cover
public import BoundProof.First45.Choice
public import Joined.One31.PartFin

@[expose] public section

open Finset LastStretch One31
namespace First45

theorem ind_compl (A : Prop) : ind (¬ A) = 1 - ind A := by
  by_cases h : A
  · rw [ind_of h, ind_not (not_not.mpr h)]; ring
  · rw [ind_not h, ind_of h]; ring

theorem ng_ind (G : Finset ℕ → Prop) (A : Finset ℕ) : ng G A = ind (¬ G A) := by
  by_cases h : G A
  · rw [ng_of h, ind_not (not_not.mpr h)]
  · rw [ng_not h, ind_of h]

/-- an average over the subsets of a smaller ground set -/
theorem avg_subset {U V : Finset ℕ} {a : ℕ} {f : Finset ℕ → ℝ} (hU : U ⊆ V) (ha : a ≤ U.card) (hf : ∀ A, 0 ≤ f A) :
    (1 - ((V.card - U.card : ℕ) : ℝ) * a / V.card) * avg U a f ≤ avg V a f := by
  have hc := card_le_card hU
  have h1 := choose_avoid V.card a (V.card - U.card) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hc] at h1
  have hV := choose_pos' (V := V) (a := a) (by omega)
  have hU' := choose_pos' ha
  have h2 : ∑ A ∈ U.powersetCard a, f A ≤ ∑ A ∈ V.powersetCard a, f A :=
    sum_le_sum_of_subset_of_nonneg (powersetCard_mono hU) fun A _ _ => hf A
  have h3 : 0 ≤ ∑ A ∈ U.powersetCard a, f A := sum_nonneg fun A _ => hf A
  unfold avg
  rw [← mul_div_assoc, div_le_div_iff₀ hU' hV]
  calc _ = ((1 - ((V.card - U.card : ℕ) : ℝ) * a / V.card) * V.card.choose a) * ∑ A ∈ U.powersetCard a, f A := by ring
    _ ≤ U.card.choose a * ∑ A ∈ U.powersetCard a, f A := mul_le_mul_of_nonneg_right h1 h3
    _ ≤ U.card.choose a * ∑ A ∈ V.powersetCard a, f A := by gcongr
    _ = _ := by ring

open Classical in
theorem card_ind {V : Finset ℕ} {K : ℕ} (hK : K ≤ V.card) (Q : Finset ℕ → Prop) :
    (((V.powersetCard K).filter Q).card : ℝ) = V.card.choose K * avg V K (fun A => ind (Q A)) := by
  have := choose_pos' hK
  unfold avg
  rw [mul_div_cancel₀ _ this.ne', card_filter]
  push_cast
  refine sum_congr rfl fun A _ => ?_
  by_cases h : Q A
  · rw [ind_of h, ite_eq_left h]
  · rw [ind_not h, ite_eq_right h]

variable {α ε : ℝ} {z₀ r r' P n K Y g : ℕ}

/-- data of Lemma 2.5 -/
structure Pdat (α ε : ℝ) (z₀ r r' P n K Y g : ℕ) (R : Finset ℕ → Finset ℕ → Prop) : Prop where
  a0 : 0 < α
  a1 : α ≤ 1/4
  e0 : 0 < ε
  e1 : ε ≤ 1/2
  hz : 4/α * Real.log (40/α^2) ≤ z₀
  hr : 8 ≤ r
  hn : P + Y + K ≤ n
  hK : (r:ℝ) * K ≤ (1 - 2*α) * (n - P)
  hg : 1 ≤ g
  hg5 : (g:ℝ) ≤ 5/8 * P
  hrg : (1 + 2*α) * P ≤ r * g
  r1 : (r:ℝ) - α * r / 4 ≤ r'
  r2 : r' ≤ r
  shift : ∀ A G, G ⊆ range P → R A G → ∀ x ∈ G, ∀ y < x, y ∉ G → R A (insert y (G.erase x))
  miss : avg (range P) g (fun G => avg (Ico (P+Y) n) K (fun A => ind (¬ R A G))) ≤ α^2 * ε / 640
  deg : ∀ y < P, ε/4 ≤ avg ((range P).erase y) (g-1) (fun G => avg (Ico (P+Y) n) K (fun A => ind (R A (insert y G))))

namespace Pdat
variable {R : Finset ℕ → Finset ℕ → Prop} (D : Pdat α ε z₀ r r' P n K Y g R)
include D

theorem cV : K ≤ (Ico (P+Y) n).card := by have := D.hn; rw [Nat.card_Ico]; omega

theorem gP : g ≤ P := by
  have h := D.hg5
  have : (g:ℝ) ≤ P := by linarith [(Nat.cast_nonneg P : (0:ℝ) ≤ P)]
  exact_mod_cast this

set_option maxHeartbeats 800000 in
/-- the exteriors -/
theorem exteriors : ∃ l b : ℕ, l + b = r' ∧ (b:ℝ) ≤ α * ε * r / 16 ∧ ∃ (B : Fin l → Finset ℕ) (C : Fin b → Finset ℕ),
    (∀ i, B i ⊆ range P ∧ (B i).card = g ∧ 1 - α/8 ≤ avg (Ico (P+Y) n) K (fun A => ind (R A (B i)))) ∧
    (∀ i, C i ⊆ range P ∧ (C i).card = g ∧ ε/4 ≤ avg (Ico (P+Y) n) K (fun A => ind (R A (C i)))) ∧
    ∀ y < P, (∃ i, y ∈ B i) ∨ ∃ i, y ∈ C i := by
  have a0 := D.a0; have a1 := D.a1; have e0 := D.e0; have e1 := D.e1
  have hg := D.hg; have gP := D.gP
  have hP : 0 < P := by omega
  have hP' : (0:ℝ) < P := by exact_mod_cast hP
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hr8 : (8:ℝ) ≤ r := by exact_mod_cast D.hr
  set V := Ico (P+Y) n with hV
  set φ : Finset ℕ → ℝ := fun G => avg V K (fun A => ind (¬ R A G)) with hφ
  let Rob : Finset ℕ → Prop := fun G => φ G ≤ α/8
  have hφ0 : ∀ G, 0 ≤ φ G := fun G => avg_nonneg fun _ _ _ => ind_nonneg _
  have hsh : ∀ G ⊆ range P, ∀ x ∈ G, ∀ y < x, y ∉ G → φ (insert y (G.erase x)) ≤ φ G := by
    intro G hG x hx y hy hyG
    refine avg_mono fun A _ _ => ?_
    by_cases h : R A G
    · rw [ind_not (not_not.mpr (D.shift A G hG h x hx y hy hyG))]; exact ind_nonneg _
    · rw [ind_of h]; exact ind_le _
  -- few sets are not robust
  set μ₁ : ℝ := α * ε / 80 with hμ
  have m0 : 0 < μ₁ := by positivity
  have m1 : μ₁ ≤ 1/640 := by
    have : α * ε ≤ 1/4 * (1/2) := by gcongr
    linarith
  have hrob : avg (range P) g (ng Rob) ≤ μ₁ := by
    have : avg (range P) g (ng Rob) ≤ avg (range P) g (fun G => 8/α * φ G) := by
      refine avg_mono fun G _ _ => ?_
      by_cases h : Rob G
      · rw [ng_of h]; have := hφ0 G; positivity
      · rw [ng_not h]
        have h : α/8 < φ G := not_le.mp h
        calc (1:ℝ) = 8/α * (α/8) := by field_simp
          _ ≤ _ := by gcongr
    rw [avg_mul_left] at this
    refine this.trans ((mul_le_mul_of_nonneg_left D.miss (by positivity)).trans_eq ?_)
    rw [hμ]; field_simp; norm_num
  have hinc : Inc (range P) (ng Rob) := by
    intro G hG x hx y hy hyG hxy
    by_cases h : Rob (insert y (G.erase x))
    · have hy' : y ∉ G.erase x := fun h => hyG (mem_of_mem_erase h)
      have hs := hsh _ (insert_subset hy ((erase_subset _ _).trans hG)) y (mem_insert_self _ _) x hxy
        (by rw [mem_insert]; exact fun h => h.elim hxy.ne (notMem_erase _ _))
      rw [erase_insert hy', insert_erase hx] at hs
      rw [ng_of (hs.trans h)]; exact ng_nonneg _
    · rw [ng_not h]; exact ng_le _
  let dg : ℕ → ℝ := fun y => avg ((range P).erase y) (g-1) (fun G => ng Rob (insert y G))
  have hdg : ∀ x y, x < y → y < P → dg x ≤ dg y := fun x y h1 h2 =>
    deg_mono hinc (mem_range.mpr (h1.trans h2)) (mem_range.mpr h2) h1 (by rw [card_range]; omega)
  set Z := (range P).filter fun y => 1/2 < dg y with hZ
  set b := Z.card with hb
  have hbP : b ≤ P := (card_le_card (filter_subset _ _)).trans_eq (card_range P)
  have hZt : ∀ y < P - b, dg y ≤ 1/2 := by
    intro y hy
    by_contra h
    push Not at h
    have : Ico y P ⊆ Z := by
      intro x hx
      obtain ⟨x1, x2⟩ := mem_Ico.mp hx
      refine mem_filter.mpr ⟨mem_range.mpr x2, ?_⟩
      rcases x1.eq_or_lt with rfl | x1
      · exact h
      · exact h.trans_le (hdg _ _ x1 x2)
    have := card_le_card this
    rw [Nat.card_Ico] at this; omega
  have hbp : (b:ℝ) * g / P ≤ 5 * μ₁ := by
    have h := bad_labels (V := range P) (Z := Z) (a := g-1) (f := ng Rob) (δ := μ₁) (κ := 1/2) (c := 2) (filter_subset _ _)
      (by rw [card_range]; omega) ng_nonneg ng_le (by norm_num) (by rwa [Nat.sub_add_cancel hg])
      (fun y hy => by have := (mem_filter.mp hy).2; linarith)
    have e : ((g-1 : ℕ):ℝ) + 1 = g := by rw [Nat.cast_sub hg]; push_cast; ring
    rw [e, card_range, ← hb] at h
    have h0 : 0 ≤ (g:ℝ) * b / P := by positivity
    have e2 : (b:ℝ) * g / P = g * b / P := by ring
    rw [e2]
    have h4 : (g:ℝ) * b / P * (1/4 - 1/640) ≤ μ₁ := by
      calc _ ≤ (g:ℝ) * b / P * (1 - 1/2 - μ₁ - 1/(2*2)) := mul_le_mul_of_nonneg_left (by linarith) h0
        _ ≤ _ := by linarith
    nlinarith
  have hbr : (b:ℝ) ≤ 5 * μ₁ * r := by
    rw [div_le_iff₀ hP'] at hbp
    have h1 := D.hrg
    have h2 : (P:ℝ) ≤ r * g := by nlinarith
    have : (b:ℝ) * g ≤ 5 * μ₁ * r * g := by nlinarith
    exact le_of_mul_le_mul_right this (by linarith)
  have hbg : (b:ℝ) ≤ 5 * μ₁ * P := by
    rw [div_le_iff₀ hP'] at hbp
    nlinarith [(Nat.cast_nonneg b : (0:ℝ) ≤ b)]
  have hbr2 : (b:ℝ) ≤ α * ε * r / 16 := by rw [hμ] at hbr; linarith
  have hαε : α * ε * r / 16 ≤ α * r / 32 := by
    have : 0 ≤ α * r := by positivity
    nlinarith
  have hl : (1 - α/2) * r ≤ (r':ℝ) - b := by linarith [D.r1]
  have hbr' : b ≤ r' := by
    have : (b:ℝ) ≤ r' := by nlinarith
    exact_mod_cast this
  obtain ⟨l, hl'⟩ : ∃ l, l + b = r' := ⟨r' - b, by omega⟩
  have hlR : (l:ℝ) = r' - b := by rw [← hl']; push_cast; ring
  rw [← hlR] at hl
  have hl2 : 2 ≤ l := by
    have : (2:ℝ) ≤ l := by nlinarith
    exact_mod_cast this
  have hgq : g ≤ P - b := by
    have h1 := D.hg5
    have : (g:ℝ) + b ≤ P := by nlinarith
    have : g + b ≤ P := by exact_mod_cast this
    omega
  have hlg : P - b ≤ l * g := by
    have h1 := D.hrg
    have h2 : (P:ℝ) ≤ l * g := by
      calc (P:ℝ) ≤ (1 - α/2) * ((1 + 2*α) * P) := by nlinarith [mul_pos a0 hP']
        _ ≤ (1 - α/2) * (r * g) := by gcongr; linarith
        _ = (1 - α/2) * r * g := by ring
        _ ≤ _ := by gcongr
    have : P ≤ l * g := by exact_mod_cast h2
    omega
  have k1 : (1 - 5*μ₁) * avg (range (P-b)) g (ng Rob) ≤ μ₁ := by
    have h := avg_subset (U := range (P-b)) (V := range P) (a := g) (range_mono (Nat.sub_le _ _)) (by rwa [card_range]) (ng_nonneg (D := Rob))
    rw [card_range, card_range, Nat.sub_sub_self hbP] at h
    refine le_trans ?_ (h.trans hrob)
    exact mul_le_mul_of_nonneg_right (by linarith) (avg_nonneg fun _ _ _ => ng_nonneg _)
  have k2 : (1 - 5*μ₁) * avg (range (P-b-1)) (g-1) (fun A => ng Rob (insert (P-b-1) A)) ≤ 1/2 := by
    have h := avg_subset (U := range (P-b-1)) (V := (range P).erase (P-b-1)) (a := g-1) (f := fun A => ng Rob (insert (P-b-1) A))
      (fun x hx => by have := mem_range.mp hx; exact mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩)
      (by rw [card_range]; omega) (fun _ => ng_nonneg _)
    rw [card_range, card_erase_of_mem (mem_range.mpr (by omega)), card_range, show P - 1 - (P - b - 1) = b by omega] at h
    refine le_trans ?_ (h.trans (hZt (P-b-1) (by omega)))
    refine mul_le_mul_of_nonneg_right ?_ (avg_nonneg fun _ _ _ => ng_nonneg _)
    have : (b:ℝ) * (g-1 : ℕ) / (P-1 : ℕ) ≤ b * g / P := by
      rcases Nat.eq_zero_or_pos (P-1) with h0 | h0
      · rw [h0]; simp; positivity
      have h0' : (0:ℝ) < (P-1 : ℕ) := by exact_mod_cast h0
      rw [div_le_div_iff₀ h0' hP', Nat.cast_sub hg, Nat.cast_sub (by omega : 1 ≤ P)]
      have : (g:ℝ) ≤ P := by exact_mod_cast gP
      have : (0:ℝ) ≤ b := Nat.cast_nonneg _
      push_cast
      nlinarith
    linarith
  have w1 : 0 ≤ avg (range (P-b)) g (ng Rob) := avg_nonneg fun _ _ _ => ng_nonneg _
  have w2 : 0 ≤ avg (range (P-b-1)) (g-1) (fun A => ng Rob (insert (P-b-1) A)) := avg_nonneg fun _ _ _ => ng_nonneg _
  have w3 : avg (range (P-b)) g (ng Rob) ≤ 1/600 := by nlinarith
  have w4 : avg (range (P-b-1)) (g-1) (fun A => ng Rob (insert (P-b-1) A)) ≤ 0.51 := by nlinarith
  obtain ⟨B, B1, B2⟩ := cover Rob hg hgq hl2 hlg
    (fun A hA _ h x hx y hy hyA => (hsh A (hA.trans (range_mono (Nat.sub_le _ _))) x hx y hy hyA).trans h)
    (w3.trans (by norm_num)) (by linarith only [w3, w4])
  have hC : ∀ i : Fin b, ∃ G : Finset ℕ, G ⊆ range P ∧ G.card = g ∧ P - b + i ∈ G ∧ ε/4 ≤ avg V K (fun A => ind (R A G)) := by
    intro i
    have hi := i.isLt
    have hyP : P - b + i < P := by omega
    have h := D.deg _ hyP
    have h' : avg ((range P).erase (P-b+i)) (g-1) (fun G => -(avg V K (fun A => ind (R A (insert (P-b+i) G))))) ≤ -(ε/4) := by
      have e : (fun G => -(avg V K (fun A => ind (R A (insert (P-b+i) G))))) =
          fun G => (-1) * avg V K (fun A => ind (R A (insert (P-b+i) G))) := by funext; ring
      rw [e, avg_mul_left]; linarith
    obtain ⟨G, g1, g2, g3⟩ := exists_le_avg (by rw [card_erase_of_mem (mem_range.mpr hyP), card_range]; omega) h'
    refine ⟨insert (P-b+i) G, insert_subset (mem_range.mpr hyP) (g1.trans (erase_subset _ _)), ?_, mem_insert_self _ _, by linarith⟩
    rw [card_insert_of_notMem fun h => (mem_erase.mp (g1 h)).1 rfl, g2]; omega
  choose C c1 c2 c3 c4 using hC
  refine ⟨l, b, hl', hbr2, B, C, fun i => ⟨(B1 i).1.trans (range_mono (Nat.sub_le _ _)), (B1 i).2.1, ?_⟩,
    fun i => ⟨c1 i, c2 i, c4 i⟩, fun y hy => ?_⟩
  · have h : avg V K (fun A => ind (¬ R A (B i))) ≤ α/8 := (B1 i).2.2
    simp only [ind_compl] at h
    rw [avg_sub, avg_const D.cV] at h; linarith
  · rcases lt_or_ge y (P-b) with h | h
    · exact .inl (B2 y h)
    · refine .inr ⟨⟨y - (P-b), by omega⟩, ?_⟩
      have := c3 ⟨y - (P-b), by omega⟩
      simp only at this
      rwa [show P - b + (y - (P - b)) = y by omega] at this

open Classical in
/-- **Lemma 2.5** -/
theorem partners : ∃ A G : Fin r' → Finset ℕ,
    (∀ i, A i ⊆ Ico (P+Y) n ∧ (A i).card = K ∧ G i ⊆ range P ∧ (G i).card = g ∧ R (A i) (G i)) ∧
    (∀ y < P, ∃ i, y ∈ G i) ∧
    ∀ y ≤ n - P, ((∑ i, (A i ∩ Ico P (P+y)).card : ℕ) : ℝ) ≤ (1 - α) * y + z₀ := by
  have a0 := D.a0; have a1 := D.a1; have e0 := D.e0
  obtain ⟨l, b, hlb, hb, B, C, hB, hC, hcov⟩ := D.exteriors
  set V := Ico (P+Y) n with hV
  have cV := D.cV
  have hVc : V.card = n - (P+Y) := Nat.card_Ico _ _
  have hCh := choose_pos' cV
  let G : Fin l ⊕ Fin b → Finset ℕ := Sum.elim B C
  let κ : Fin l ⊕ Fin b → ℝ := Sum.elim (fun _ => 1 + α/4) (fun _ => 4/ε)
  let T : Fin l ⊕ Fin b → Finset (Finset ℕ) := fun i => (V.powersetCard K).filter fun A => R A (G i)
  have hr : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have hκs : ∑ i, κ i ≤ r * (1 + α/2) := by
    simp only [κ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (l:ℝ) ≤ r := by exact_mod_cast (by have := D.r2; omega : l ≤ r)
    have h2 : (b:ℝ) * (4/ε) ≤ α * r / 4 := by
      calc _ ≤ α * ε * r / 16 * (4/ε) := by gcongr
        _ = _ := by field_simp; ring
    nlinarith
  have hκ1 : ∀ i, 1 ≤ κ i := by
    rintro (i | i)
    · simp only [κ, Sum.elim_inl]; linarith
    · simp only [κ, Sum.elim_inr]; rw [le_div_iff₀ e0]; linarith [D.e1]
  have hκ0 : 0 ≤ ∑ i, κ i := sum_nonneg fun i _ => zero_le_one.trans (hκ1 i)
  have hTc : ∀ i, (V.card.choose K : ℝ) ≤ κ i * (T i).card := by
    rintro (i | i)
    · have hc : ((T (.inl i)).card : ℝ) = V.card.choose K * avg V K (fun A => ind (R A (B i))) := card_ind cV fun A => R A (B i)
      rw [hc]; simp only [κ, Sum.elim_inl]
      have := (hB i).2.2
      calc (V.card.choose K : ℝ) = (V.card.choose K : ℝ) * 1 := by ring
        _ ≤ V.card.choose K * ((1 + α/4) * (1 - α/8)) := by gcongr; nlinarith
        _ ≤ V.card.choose K * ((1 + α/4) * avg V K (fun A => ind (R A (B i)))) := by gcongr
        _ = _ := by ring
    · have hc : ((T (.inr i)).card : ℝ) = V.card.choose K * avg V K (fun A => ind (R A (C i))) := card_ind cV fun A => R A (C i)
      rw [hc]; simp only [κ, Sum.elim_inr]
      have := (hC i).2.2
      calc (V.card.choose K : ℝ) = V.card.choose K * (4/ε * (ε/4)) := by field_simp
        _ ≤ V.card.choose K * (4/ε * avg V K (fun A => ind (R A (C i)))) := by gcongr
        _ = _ := by ring
  let W : ℕ → Finset ℕ := fun y => V ∩ Ico P (P+y)
  have hMn : ((n - P : ℕ) : ℝ) = n - P := Nat.cast_sub (by have := D.hn; omega)
  have hWd : ∀ y : ℕ, 1 ≤ y → y ≤ n - P → (∑ i, κ i) * (K * (W y).card / V.card) ≤ (1 - 3/2*α) * y := by
    intro y y1 y2
    have hy0 : (0:ℝ) < y := by exact_mod_cast y1
    have hM : (0:ℝ) < (n - P : ℕ) := by exact_mod_cast (by omega : 0 < n - P)
    have h1 : ((W y).card : ℝ) / V.card ≤ y / (n - P : ℕ) := by
      have hWc : (W y).card ≤ y - Y := by
        have : W y ⊆ Ico (P+Y) (P+y) := fun x hx => by
          obtain ⟨h1, h2⟩ := mem_inter.mp hx
          have := mem_Ico.mp h1; have := mem_Ico.mp h2
          exact mem_Ico.mpr ⟨by omega, by omega⟩
        exact (card_le_card this).trans_eq (by rw [Nat.card_Ico]; omega)
      rcases Nat.eq_zero_or_pos V.card with h0 | h0
      · rw [h0]; simp; positivity
      have h0' : (0:ℝ) < V.card := by exact_mod_cast h0
      rw [div_le_div_iff₀ h0' hM]
      have : (W y).card * (n - P) ≤ y * V.card := by
        refine (Nat.mul_le_mul_right _ hWc).trans ?_
        rw [hVc]
        obtain ⟨M, hM⟩ : ∃ M, n = P + M := ⟨n - P, by omega⟩
        subst hM
        rw [Nat.add_sub_cancel_left] at y2 ⊢
        rw [show P + M - (P + Y) = M - Y by omega]
        rcases Nat.le_total y Y with h | h
        · simp [Nat.sub_eq_zero_of_le h]
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
        obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le y2
        have e1 : Y + u - Y = u := by omega
        have e2 : Y + u + v - Y = u + v := by omega
        rw [e1, e2]; nlinarith [Nat.zero_le (Y * v)]
      exact_mod_cast this
    calc _ = (∑ i, κ i) * (K * ((W y).card / V.card)) := by rw [mul_div_assoc]
      _ ≤ (r * (1 + α/2)) * (K * (y / (n - P : ℕ))) := by gcongr
      _ = (r * K) * ((1 + α/2) * (y / (n - P : ℕ))) := by ring
      _ ≤ ((1 - 2*α) * (n - P)) * ((1 + α/2) * (y / (n - P : ℕ))) := mul_le_mul_of_nonneg_right D.hK (by positivity)
      _ = (1 - 2*α) * (1 + α/2) * y := by rw [← hMn]; field_simp
      _ ≤ _ := by gcongr; nlinarith
  obtain ⟨A, A1, A2⟩ := interiors (M := n - P) a0 a1 D.hz cV T (fun i => filter_subset _ _) κ hκ1 hTc W
    (fun y => inter_subset_left) hWd
  let e : Fin r' ≃ Fin l ⊕ Fin b := (finCongr hlb.symm).trans finSumFinEquiv.symm
  have hA : ∀ i, A i ⊆ V ∧ (A i).card = K ∧ R (A i) (G i) := fun i => by
    obtain ⟨h1, h2⟩ := mem_filter.mp (A1 i)
    exact ⟨(mem_powersetCard.mp h1).1, (mem_powersetCard.mp h1).2, h2⟩
  have hG : ∀ i, G i ⊆ range P ∧ (G i).card = g := by
    rintro (i | i)
    · exact ⟨(hB i).1, (hB i).2.1⟩
    · exact ⟨(hC i).1, (hC i).2.1⟩
  refine ⟨fun i => A (e i), fun i => G (e i), fun i => ⟨(hA _).1, (hA _).2.1, (hG _).1, (hG _).2, (hA _).2.2⟩, ?_, ?_⟩
  · intro y hy
    have : ∃ i, y ∈ G i := by
      rcases hcov y hy with ⟨i, h⟩ | ⟨i, h⟩
      · exact ⟨.inl i, h⟩
      · exact ⟨.inr i, h⟩
    obtain ⟨i, hi⟩ := this
    exact ⟨e.symm i, by simpa using hi⟩
  · intro y hy
    rw [Equiv.sum_comp e (fun i => (A i ∩ Ico P (P+y)).card)]
    rcases Nat.eq_zero_or_pos y with rfl | y1
    · simp
    have h := A2 y y1 hy
    have : ∀ i, A i ∩ W y = A i ∩ Ico P (P+y) := fun i => by
      rw [← inter_assoc, inter_eq_left.mpr (hA i).1]
    simpa only [this] using h

end Pdat
end First45
