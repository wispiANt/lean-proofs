module

public import BoundProof.First45.Fam

@[expose] public section

open Finset LastStretch One31
namespace First45

/-- the average over a larger ground set, for a function with values in `[0,1]` -/
theorem avg_superset {U V : Finset ℕ} {a : ℕ} {f : Finset ℕ → ℝ} (hU : U ⊆ V) (ha : a ≤ U.card)
    (hf : ∀ A, 0 ≤ f A) (hf1 : ∀ A, f A ≤ 1) :
    avg V a f ≤ avg U a f + ((V.card - U.card : ℕ) : ℝ) * a / V.card := by
  have hc := card_le_card hU
  have h1 := choose_avoid V.card a (V.card - U.card) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hc] at h1
  have hV := choose_pos' (V := V) (a := a) (by omega)
  have hU' := choose_pos' ha
  have hle : (U.card.choose a : ℝ) ≤ V.card.choose a := by exact_mod_cast Nat.choose_le_choose a hc
  have hs := powersetCard_mono (n := a) hU
  have h2 : ∑ A ∈ V.powersetCard a, f A ≤ ∑ A ∈ U.powersetCard a, f A + (V.card.choose a - U.card.choose a) := by
    rw [← sum_sdiff hs, add_comm]
    gcongr
    refine (sum_le_sum fun A _ => hf1 A).trans_eq ?_
    rw [sum_const, card_sdiff_of_subset hs, card_powersetCard, card_powersetCard, nsmul_eq_mul, mul_one,
      Nat.cast_sub (Nat.choose_le_choose a hc)]
  have h3 : 0 ≤ ∑ A ∈ U.powersetCard a, f A := sum_nonneg fun A _ => hf A
  set q := ((V.card - U.card : ℕ) : ℝ) * a / V.card
  unfold avg
  rw [div_le_iff₀ hV]
  have h4 : ∑ A ∈ U.powersetCard a, f A ≤ (∑ A ∈ U.powersetCard a, f A) / U.card.choose a * V.card.choose a := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hU']; gcongr
  linarith

/-- the proportion of `D` among the sets of rank `K` that contain `y` -/
noncomputable def dgr (n P K g : ℕ) (D : Finset (Finset ℕ)) (y : ℕ) : ℝ :=
  avg ((range P).erase y) (g-1) fun G => avg (Ico P n) K fun A => ind (A ∪ insert y G ∈ D)

/-- the missing proportion at rank `K` -/
noncomputable def mis (n P K g : ℕ) (D : Finset (Finset ℕ)) : ℝ :=
  avg (range P) g fun G => avg (Ico P n) K fun A => ind (¬ A ∪ G ∈ D)

/-- data of Theorem R without the lower bound for `r` -/
structure Rd (α ε δ : ℝ) (z₀ r t n K g P₀ : ℕ) (D : Finset (Finset ℕ)) : Prop where
  a0 : 0 < α
  a1 : α ≤ 1/4
  hz : 4/α * Real.log (40/α^2) ≤ z₀
  he : ε * (40 * (z₀ + 2)) = α
  d0 : 0 ≤ δ
  d1 : δ ≤ α^2 * ε / 2560
  d2 : δ * (10^6 * (z₀ + 2)^2) ≤ α^2
  hr : 8 ≤ r
  F : Fam r t n (K+g) D
  hn : P₀ + (t + r*K) = n
  hg : 1 ≤ g
  H1 : (r:ℝ) * K ≤ (1 - 2*α) * (t + r*K)
  H2 : (1 + 2*α) * P₀ ≤ r * g
  H3 : (g:ℝ) ≤ 3/5 * P₀
  miss : mis n P₀ K g D ≤ δ

variable {α ε δ : ℝ} {z₀ r t n K g P₀ : ℕ} {D : Finset (Finset ℕ)}

theorem left_un {d P : ℕ} (F : Fam r t n d D) {A G : Finset ℕ} (hA : A ⊆ Ico P n) (hG : G ⊆ range P) (h : A ∪ G ∈ D)
    {x y : ℕ} (hx : x ∈ G) (hy : y < x) (hyG : y ∉ G) : A ∪ insert y (G.erase x) ∈ D := by
  have hxA : x ∉ A := fun h' => disjoint_left.mp (un_disj hA hG) h' hx
  have hyA : y ∉ A := fun h' => by have := mem_Ico.mp (hA h'); have := mem_range.mp (hG hx); omega
  have := F.left _ h x (mem_union_right _ hx) y hy (by rw [mem_union]; exact fun h => h.elim hyA hyG)
  have e : A ∪ insert y (G.erase x) = insert y ((A ∪ G).erase x) := by
    rw [erase_union_distrib, erase_eq_of_notMem hxA, union_insert]
  rwa [e]

/-- the missing proportion of an exterior part increases when labels go up -/
theorem inc_mis {d P : ℕ} (F : Fam r t n d D) (U : Finset ℕ) (hU : U ⊆ Ico P n) (K : ℕ) :
    Inc (range P) (fun G => avg U K fun A => ind (¬ A ∪ G ∈ D)) := by
  intro G hG x hx y hy hyG hxy
  refine avg_mono fun A hA _ => ?_
  by_cases h : A ∪ insert y (G.erase x) ∈ D
  · have hy' : y ∉ G.erase x := fun h => hyG (mem_of_mem_erase h)
    have := left_un F (hA.trans hU) (insert_subset hy ((erase_subset _ _).trans hG)) h (mem_insert_self _ _) hxy
      (by rw [mem_insert]; exact fun h => h.elim hxy.ne (notMem_erase _ _))
    rw [erase_insert hy', insert_erase hx] at this
    rw [ind_not (not_not.mpr this)]; exact ind_nonneg _
  · rw [ind_of h]; exact ind_le _

namespace Rd
variable (R : Rd α ε δ z₀ r t n K g P₀ D)
include R

theorem c1 : (2:ℝ) ≤ z₀ + 2 := by linarith [(Nat.cast_nonneg z₀ : (0:ℝ) ≤ z₀)]
theorem e0 : 0 < ε := by
  have h1 := R.he; have h2 := R.a0; have h3 := R.c1
  by_contra h; push Not at h
  have : ε * (40 * ((z₀:ℝ) + 2)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by linarith)
  linarith
theorem e1 : ε ≤ 1/320 := by
  have h1 := R.he; have h2 := R.a1; have h3 := R.c1; have h4 := R.e0
  nlinarith
theorem d3 : δ ≤ ε / 40960 := by
  have h1 := R.d1; have h2 := R.a1; have h3 := R.a0; have h4 := R.e0
  have : α^2 ≤ 1/16 := by nlinarith
  have := mul_le_mul_of_nonneg_right this h4.le
  linarith
theorem d4 : δ ≤ 1/1000000 := by have := R.d3; have := R.e1; linarith
theorem r8 : (8:ℝ) ≤ r := by exact_mod_cast R.hr
theorem g1 : (1:ℝ) ≤ g := by exact_mod_cast R.hg
theorem p0 : (0:ℝ) < P₀ := by have := R.H3; have := R.g1; linarith
theorem gP : g ≤ P₀ := by
  have := R.H3; have := R.p0
  have : (g:ℝ) ≤ P₀ := by linarith
  exact_mod_cast this
theorem Kn : K ≤ n - P₀ := by
  have := R.hn; have := R.hr
  have : 1 * K ≤ r * K := Nat.mul_le_mul_right _ (by omega)
  omega

/-- `dgr` in terms of the missing proportion -/
theorem dgr_eq {P : ℕ} (hP : P ≤ P₀) (hg : g ≤ P) {y : ℕ} (hy : y < P) : dgr n P K g D y =
    1 - avg ((range P).erase y) (g-1) (fun G => avg (Ico P n) K fun A => ind (¬ A ∪ insert y G ∈ D)) := by
  have hc : K ≤ (Ico P n).card := by have := R.Kn; rw [Nat.card_Ico]; omega
  simp only [ind_compl, dgr]
  have : ∀ G, avg (Ico P n) K (fun A => 1 - ind (A ∪ insert y G ∈ D)) = 1 - avg (Ico P n) K fun A => ind (A ∪ insert y G ∈ D) :=
    fun G => by rw [avg_sub, avg_const hc]
  simp only [this]
  rw [avg_sub, avg_const (by rw [card_erase_of_mem (mem_range.mpr hy), card_range]; omega)]; ring

theorem dgr_anti {x y : ℕ} (hxy : x < y) (hy : y < P₀) : dgr n P₀ K g D y ≤ dgr n P₀ K g D x := by
  have gP := R.gP; have hg := R.hg
  rw [R.dgr_eq le_rfl gP hy, R.dgr_eq le_rfl gP (hxy.trans hy)]
  have := deg_mono (inc_mis R.F (Ico P₀ n) Subset.rfl K) (mem_range.mpr (hxy.trans hy)) (mem_range.mpr hy) hxy
    (a := g-1) (by rw [card_range]; omega)
  linarith

/-- the bad labels are `P₀ - b, …, P₀ - 1` -/
theorem bad_block : ∃ b P : ℕ, P + b = P₀ ∧ (b:ℝ) * g ≤ 2*δ * P₀ ∧ (∀ y < P, ε ≤ dgr n P₀ K g D y) ∧
    ∀ y, P ≤ y → y < P₀ → dgr n P₀ K g D y ≤ ε := by
  have gP := R.gP; have hg := R.hg
  set Z := (range P₀).filter fun y => dgr n P₀ K g D y < ε with hZ
  have hb : Z.card ≤ P₀ := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  refine ⟨Z.card, P₀ - Z.card, by omega, ?_, ?_, ?_⟩
  · have h := bad_labels (V := range P₀) (Z := Z) (a := g-1) (f := fun G => avg (Ico P₀ n) K fun A => ind (¬ A ∪ G ∈ D))
      (δ := δ) (κ := ε) (c := 1) (filter_subset _ _) (by rw [card_range]; omega)
      (fun G => avg_nonneg fun _ _ _ => ind_nonneg _)
      (fun G => avg_le (by have := R.Kn; rwa [Nat.card_Ico]) fun _ _ _ => ind_le _) one_pos
      (by rw [Nat.sub_add_cancel hg]; exact R.miss) (fun y hy => by
        obtain ⟨h1, h2⟩ := mem_filter.mp hy
        rw [R.dgr_eq le_rfl gP (mem_range.mp h1)] at h2; linarith)
    have e : ((g-1 : ℕ):ℝ) + 1 = g := by rw [Nat.cast_sub hg]; push_cast; ring
    rw [e, card_range] at h
    have h0 : 0 ≤ (g:ℝ) * Z.card / P₀ := by positivity
    have h1 : (g:ℝ) * Z.card / P₀ * (1/4) ≤ δ/2 := by
      refine le_trans ?_ (h.trans (by linarith))
      refine mul_le_mul_of_nonneg_left ?_ h0
      have := R.e1; have := R.d4; linarith
    have h2 : (g:ℝ) * Z.card / P₀ ≤ 2*δ := by linarith
    rw [div_le_iff₀ R.p0] at h2; linarith
  · intro y hy
    by_contra h
    push Not at h
    have : Ico y P₀ ⊆ Z := by
      intro x hx
      obtain ⟨x1, x2⟩ := mem_Ico.mp hx
      refine mem_filter.mpr ⟨mem_range.mpr x2, ?_⟩
      rcases x1.eq_or_lt with rfl | x1
      · exact h
      · exact (R.dgr_anti x1 x2).trans_lt h
    have := card_le_card this
    rw [Nat.card_Ico] at this; omega
  · intro y hy1 hy2
    by_contra h
    push Not at h
    have : Z ⊆ Ico (y+1) P₀ := by
      intro x hx
      obtain ⟨x1, x2⟩ := mem_filter.mp hx
      refine mem_Ico.mpr ⟨?_, mem_range.mp x1⟩
      by_contra hxy
      rcases (by omega : x < y ∨ x = y) with h1 | rfl
      · have := R.dgr_anti h1 hy2; linarith
      · linarith
    have := card_le_card this
    rw [Nat.card_Ico] at this; omega

end Rd

/-- the data of a block with its `b` bad labels -/
structure Bd (α ε δ : ℝ) (z₀ r t n K g P₀ b P : ℕ) (D : Finset (Finset ℕ)) : Prop extends Rd α ε δ z₀ r t n K g P₀ D where
  hb : P + b = P₀
  bg : (b:ℝ) * g ≤ 2*δ * P₀
  good : ∀ y < P, ε ≤ dgr n P₀ K g D y
  bad : ∀ y, P ≤ y → y < P₀ → dgr n P₀ K g D y ≤ ε

namespace Bd
variable {b P : ℕ} (B : Bd α ε δ z₀ r t n K g P₀ b P D)
include B

theorem hbR : (P:ℝ) + b = P₀ := by exact_mod_cast B.hb
theorem hnR : (P₀:ℝ) + (t + r*K) = n := by exact_mod_cast B.hn
theorem br : (b:ℝ) ≤ 2*δ*r := by
  have h1 := B.bg; have h2 := B.H2; have h3 := B.d0; have h4 := B.g1; have h5 := B.a0; have h6 := B.p0
  have : (P₀:ℝ) ≤ r * g := by nlinarith
  have : (b:ℝ) * g ≤ 2*δ*r * g := by nlinarith
  exact le_of_mul_le_mul_right this (by linarith)
theorem bP : (b:ℝ) ≤ 2*δ*P₀ := by
  have h1 := B.bg; have h4 := B.g1; nlinarith [(Nat.cast_nonneg b : (0:ℝ) ≤ b)]
theorem Pge : (1 - 2*δ) * P₀ ≤ P := by have := B.bP; have := B.hbR; linarith
theorem Ppos : (0:ℝ) < P := by have h1 := B.Pge; have h2 := B.d4; have h3 := B.p0; nlinarith
theorem g58 : (g:ℝ) ≤ 5/8 * P := by have h1 := B.Pge; have h2 := B.d4; have h3 := B.p0; have h4 := B.H3; nlinarith
theorem gP' : g ≤ P := by
  have := B.g58; have := B.Ppos
  have : (g:ℝ) ≤ P := by linarith
  exact_mod_cast this
theorem bpp : (b:ℝ) * (g/P) ≤ 4*δ := by
  rw [← mul_div_assoc, div_le_iff₀ B.Ppos]
  have h1 := B.Pge; have h2 := B.d4; have h3 := B.p0; have h4 := B.bg; have h5 := B.d0
  nlinarith [mul_nonneg h5 h3.le]
theorem Pn : P + (b + (t + r*K)) = n := by have := B.hn; have := B.hb; omega
theorem Kr : (r:ℝ) * K ≤ (1 - 2*α) * (n - P) := by
  have h1 := B.H1; have h2 := B.hnR; have h3 := B.hbR; have h4 := B.a1
  have h5 : 0 ≤ (b:ℝ) := Nat.cast_nonneg _
  nlinarith
theorem KM : (K:ℝ) / (n - P : ℕ) ≤ 1 / r := by
  have h1 := B.Kr; have h2 := B.r8; have h3 := B.a0
  rcases Nat.eq_zero_or_pos (n-P) with h | h
  · rw [h]; simp
  have h' : (0:ℝ) < (n - P : ℕ) := by exact_mod_cast h
  rw [div_le_div_iff₀ h' (by linarith), Nat.cast_sub (by have := B.Pn; omega)]
  rw [Nat.cast_sub (by have := B.Pn; omega)] at h'
  nlinarith
theorem avoidK : (b:ℝ) * K / (n - P : ℕ) ≤ 2*δ := by
  have h1 := B.KM; have h2 := B.br; have h3 := B.r8; have h4 := B.d0
  calc _ = (b:ℝ) * (K / (n - P : ℕ)) := by ring
    _ ≤ (2*δ*r) * (1/r) := by gcongr
    _ = _ := by field_simp
theorem subU : Ico P₀ n ⊆ Ico P n := Ico_subset_Ico_left (by have := B.hb; omega)
theorem cU : (Ico P n).card - (Ico P₀ n).card = b := by
  rw [Nat.card_Ico, Nat.card_Ico]; have := B.hn; have := B.hb; omega

/-- a mean over the parts in the larger block -/
theorem inner_le {f : Finset ℕ → ℝ} (h0 : ∀ A, 0 ≤ f A) (h1 : ∀ A, f A ≤ 1) :
    avg (Ico P n) K f ≤ avg (Ico P₀ n) K f + 2*δ := by
  have h := avg_superset (a := K) B.subU (by have := B.Kn; rwa [Nat.card_Ico]) h0 h1
  rw [B.cU, Nat.card_Ico] at h
  have := B.avoidK; linarith

theorem inner_ge {f : Finset ℕ → ℝ} (h0 : ∀ A, 0 ≤ f A) :
    (1 - 2*δ) * avg (Ico P₀ n) K f ≤ avg (Ico P n) K f := by
  have h := avg_subset (a := K) B.subU (by have := B.Kn; rwa [Nat.card_Ico]) h0
  rw [B.cU, Nat.card_Ico] at h
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (avg_nonneg fun _ _ _ => h0 _)) h
  have := B.avoidK; linarith

/-- the missing proportion at the new rank `K` -/
theorem miss' : mis n P K g D ≤ 4*δ := by
  have h1 : mis n P K g D ≤ avg (range P) g (fun G => (avg (Ico P₀ n) K fun A => ind (¬ A ∪ G ∈ D)) + 2*δ) :=
    avg_mono fun G _ _ => B.inner_le (fun _ => ind_nonneg _) fun _ => ind_le _
  have gc : g ≤ (range P).card := by rw [card_range]; exact B.gP'
  rw [avg_add, avg_const gc] at h1
  have h2 := avg_subset (U := range P) (V := range P₀) (a := g) (f := fun G => avg (Ico P₀ n) K fun A => ind (¬ A ∪ G ∈ D))
    (range_mono (by have := B.hb; omega)) gc (fun _ => avg_nonneg fun _ _ _ => ind_nonneg _)
  rw [card_range, card_range, show P₀ - P = b by have := B.hb; omega] at h2
  have h3 : (b:ℝ) * g / P₀ ≤ 2*δ := by rw [div_le_iff₀ B.p0]; exact B.bg
  have h4 := h2.trans B.miss
  have h5 : 0 ≤ avg (range P) g (fun G => avg (Ico P₀ n) K fun A => ind (¬ A ∪ G ∈ D)) :=
    avg_nonneg fun _ _ _ => avg_nonneg fun _ _ _ => ind_nonneg _
  have h6 := B.d4; have h7 := B.d0
  have h8 : (1 - 2*δ) * avg (range P) g (fun G => avg (Ico P₀ n) K fun A => ind (¬ A ∪ G ∈ D)) ≤ δ :=
    (mul_le_mul_of_nonneg_right (by linarith) h5).trans h4
  nlinarith

theorem dgr' {y : ℕ} (hy : y < P) : ε/2 ≤ dgr n P K g D y := by
  have gP := B.gP'; have hg := B.hg; have hb := B.hb
  have h1 := B.good y hy
  have hc : g - 1 ≤ ((range P).erase y).card := by rw [card_erase_of_mem (mem_range.mpr hy), card_range]; omega
  have h2 : avg ((range P).erase y) (g-1) (fun G => (1 - 2*δ) * avg (Ico P₀ n) K fun A => ind (A ∪ insert y G ∈ D)) ≤
      dgr n P K g D y := avg_mono fun G _ _ => B.inner_ge fun _ => ind_nonneg _
  rw [avg_mul_left] at h2
  have h3 := avg_superset (U := (range P).erase y) (V := (range P₀).erase y) (a := g-1)
    (f := fun G => avg (Ico P₀ n) K fun A => ind (A ∪ insert y G ∈ D)) (erase_subset_erase _ (range_mono (by omega))) hc
    (fun _ => avg_nonneg fun _ _ _ => ind_nonneg _)
    (fun G => avg_le (by have := B.Kn; rwa [Nat.card_Ico]) fun _ _ _ => ind_le _)
  rw [card_erase_of_mem (mem_range.mpr hy), card_erase_of_mem (mem_range.mpr (by omega)), card_range, card_range,
    show P₀ - 1 - (P - 1) = b by omega] at h3
  have h4 : (b:ℝ) * (g-1 : ℕ) / (P₀-1 : ℕ) ≤ 2*δ := by
    refine le_trans ?_ (show (b:ℝ) * g / P₀ ≤ 2*δ by rw [div_le_iff₀ B.p0]; exact B.bg)
    rcases Nat.eq_zero_or_pos (P₀-1) with h0 | h0
    · rw [h0]; simp; positivity
    have h0' : (0:ℝ) < (P₀-1 : ℕ) := by exact_mod_cast h0
    rw [div_le_div_iff₀ h0' B.p0, Nat.cast_sub hg, Nat.cast_sub (by omega : 1 ≤ P₀)]
    have : (g:ℝ) ≤ P₀ := by exact_mod_cast B.gP
    have : (0:ℝ) ≤ b := Nat.cast_nonneg _
    push_cast
    nlinarith
  have h5 := B.d3; have h6 := B.e0; have h7 := B.d0; have h8 := B.d4
  change ε ≤ avg ((range P₀).erase y) (g-1) _ at h1
  nlinarith

/-- the data for Lemma 2.5 -/
theorem pdat {r' : ℕ} (h1 : (r:ℝ) - α * r / 4 ≤ r') (h2 : r' ≤ r) :
    Pdat α ε z₀ r r' P n K 0 g (fun A G => A ⊆ Ico P n ∧ A ∪ G ∈ D) := by
  have hrK : 1 * K ≤ r * K := Nat.mul_le_mul_right _ (by have := B.hr; omega)
  have e : ∀ G : Finset ℕ, ∀ y, avg (Ico (P+0) n) K (fun A => ind (A ⊆ Ico P n ∧ A ∪ insert y G ∈ D)) =
      avg (Ico P n) K (fun A => ind (A ∪ insert y G ∈ D)) := fun G y =>
    avg_congr fun A hA _ => by
      congr 1; exact propext ⟨fun h => h.2, fun h => ⟨hA, h⟩⟩
  refine ⟨B.a0, B.a1, B.e0, by linarith [B.e1], B.hz, B.hr, by have := B.Pn; omega, B.Kr, B.hg, B.g58, ?_, h1, h2, ?_, ?_, ?_⟩
  · have h1 := B.H2; have h2 := B.hbR; have h3 := B.a0
    have : (0:ℝ) ≤ b := Nat.cast_nonneg _
    nlinarith
  · intro A G hG h x hx y hy hyG
    exact ⟨h.1, left_un B.F h.1 hG h.2 hx hy hyG⟩
  · have h3 : avg (range P) g (fun G => avg (Ico (P+0) n) K fun A => ind (¬ (A ⊆ Ico P n ∧ A ∪ G ∈ D))) = mis n P K g D :=
      avg_congr fun G _ _ => avg_congr fun A hA _ => by
        congr 1; exact propext ⟨fun h h' => h ⟨hA, h'⟩, fun h h' => h h'.2⟩
    rw [h3]
    have := B.miss'; have := B.d1; linarith
  · intro y hy
    simp only [e]
    have h := B.dgr' hy; have := B.e0
    unfold dgr at h; linarith

end Bd
end First45
