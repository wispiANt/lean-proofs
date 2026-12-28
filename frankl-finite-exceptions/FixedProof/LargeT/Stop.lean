module

public import FixedProof.LargeT.Step
public import FixedProof.LargeT.Gain

@[expose] public section

open Finset
namespace LargeT
variable {r : ℕ} {c : ℝ} {n t d m : ℕ} {ρ a b w : ℝ}

/-- sizes before and after removing the label `m`, for all rows at once -/
structure Sizes (n d m : ℕ) (b s τ : ℝ) (S : Fin r → Finset (Finset ℕ)) (x : Fin r → ℝ) : Prop where
  upos : ∀ i, (0:ℝ) < (lift n d m (S i)).card
  x0 : ∀ i, 0 ≤ x i
  x1 : ∀ i, x i ≤ 1
  hv : ∀ i, ((lift n d m (plus m (S i))).card : ℝ) = (1 - x i) * (lift n d m (S i)).card
  hi : ∀ i, ((lift n d (m+1) (S i)).card : ℝ) ≤ (1 - b * x i + s * x i + τ) * (lift n d m (S i)).card
  lo : ∀ i, (1 - b * x i - s * x i - τ) * (lift n d m (S i)).card ≤ ((lift n d (m+1) (S i)).card : ℝ)
  sh : ∀ i, (((lift n d (m+1) (S i)).filter fun A => m ∈ A).card : ℝ) ≤
    ((b + s) * (1 - x i) + τ) * (lift n d m (S i)).card
  nu : ∀ i, lift n d (m+1) (S i) ⊆ lift n d m (S i)
  vu : ∀ i, lift n d m (plus m (S i)) ⊆ lift n d m (S i)

theorem sizes (r : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ c ^ 2 / 16) (hε2 : 10 * r * ε ≤ c ^ 2 / 8) :
    ∃ T : ℕ, ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → T ≤ t →
    ∀ m : ℕ, |((m + 1 : ℕ) : ℝ) - w| ≤ 2 * ε * t → ∀ S : Fin r → Finset (Finset ℕ), Tm t (m+1) S →
    (Om r n t d : ℝ) ≤ 2 * ∏ i, ((lift n d (m+1) (S i)).card : ℝ) →
    ∃ x : Fin r → ℝ, Sizes n d m b (18 / c * ε) ((2 / c + 1) * (ε / t)) S x := by
  obtain ⟨T₁, h1⟩ := share r hc hε hε1 hε2
  obtain ⟨T₂, h2⟩ := Om_pos r hc
  refine ⟨T₁ + T₂, fun n t d ρ a b w P ht m hm S hS hO => ?_⟩
  have h1 := h1 n t d ρ a b w P (by omega) m hm S hS hO
  have O0 := h2 n t d ρ a b w P (by omega)
  have st := fun i => step_sizes (hS.dom i) (hS.sub i) (h1 i)
  have npos : ∀ i, (0:ℝ) < (lift n d (m+1) (S i)).card := fun i => by
    have hp : 0 < ∏ i, ((lift n d (m+1) (S i)).card : ℝ) := by linarith
    refine lt_of_le_of_ne (by positivity) fun e => ?_
    rw [prod_eq_zero (mem_univ i) e.symm] at hp; exact hp.false
  have upos : ∀ i, (0:ℝ) < (lift n d m (S i)).card := fun i =>
    lt_of_lt_of_le (npos i) (Nat.cast_le.mpr (card_le_card (st i).2.2.2.1))
  have hv : ∀ i, ((lift n d m (plus m (S i))).card : ℝ) =
      (1 - (1 - (lift n d m (plus m (S i))).card / (lift n d m (S i)).card)) * (lift n d m (S i)).card := fun i => by
    rw [sub_sub_cancel, div_mul_cancel₀ _ (upos i).ne']
  refine ⟨fun i => 1 - (lift n d m (plus m (S i))).card / (lift n d m (S i)).card, upos, fun i => ?_, fun i => ?_, hv,
    fun i => ?_, fun i => ?_, fun i => ?_, fun i => (st i).2.2.2.1, fun i => (st i).2.2.2.2⟩
  · have : ((lift n d m (plus m (S i))).card : ℝ) / (lift n d m (S i)).card ≤ 1 := by
      rw [div_le_one (upos i)]; exact_mod_cast (st i).1
    linarith
  · have : (0:ℝ) ≤ ((lift n d m (plus m (S i))).card : ℝ) / (lift n d m (S i)).card :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  · have h3 := (abs_le.mp (st i).2.1).2
    have := hv i
    generalize (1 - ((lift n d m (plus m (S i))).card : ℝ) / (lift n d m (S i)).card) = x at this ⊢
    rw [this] at h3; linarith
  · have h3 := (abs_le.mp (st i).2.1).1
    have := hv i
    generalize (1 - ((lift n d m (plus m (S i))).card : ℝ) / (lift n d m (S i)).card) = x at this ⊢
    rw [this] at h3; linarith
  · have h3 := (st i).2.2.1
    have := hv i
    generalize (1 - ((lift n d m (plus m (S i))).card : ℝ) / (lift n d m (S i)).card) = x at this ⊢
    rw [this] at h3; linarith

theorem chain {E N F U Y : ℝ} (hE : 0 ≤ E) (hU : 0 ≤ U) (h1 : N ≤ F * U) (h2 : E * F ≤ Y) : E * N ≤ Y * U :=
  calc E * N ≤ E * (F * U) := mul_le_mul_of_nonneg_left h1 hE
    _ = (E * F) * U := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 hU

theorem prod_dom {U N f : Fin r → ℝ} (h0 : ∀ i, 0 ≤ N i) (h : ∀ i, N i ≤ f i * U i) :
    ∏ i, N i ≤ (∏ i, f i) * ∏ i, U i := by
  rw [← prod_mul_distrib]; exact prod_le_prod₀ (fun i _ => h0 i) fun i _ => h i

theorem Sizes.prod_step {s τ : ℝ} {S : Fin r → Finset (Finset ℕ)} {x : Fin r → ℝ} (h : Sizes n d m b s τ S x) (l : Fin r) :
    ∏ i, ((lift n d m (if i = l then plus m (S i) else minus m (S i))).card : ℝ) =
      (1 - x l) * ∏ i, ((lift n d m (S i)).card : ℝ) := by
  rw [← mul_prod_erase univ _ (mem_univ l), ← mul_prod_erase univ (fun i => ((lift n d m (S i)).card : ℝ)) (mem_univ l)]
  rw [ite_eq_left rfl, h.hv l, mul_assoc]
  congr 2
  refine prod_congr rfl fun i hi => ?_
  rw [ite_eq_right (ne_of_mem_erase hi), lift_minus]

theorem Sizes.row_dist (P : Par r c n t d ρ a b w) {s τ X : ℝ} (hs1 : s ≤ 1 / 8) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 8)
    {S : Fin r → Finset (Finset ℕ)} {x : Fin r → ℝ} (h : Sizes n d m b s τ S x)
    {i : Fin r} (hxX : x i ≤ X) (hX : X ≤ c / 8) (l : Fin r) :
    dd (lift n d (m+1) (S i)) (lift n d m (if i = l then plus m (S i) else minus m (S i))) ≤
      (6 * X + 2 * τ) * (lift n d (m+1) (S i)).card := by
  have b1 := P.b1; have b0 := P.b0; have c1 := P.c1
  have lo := h.lo i
  have u0 := h.upos i
  have x0 := h.x0 i
  have hv := h.hv i
  have nu := h.nu i
  have vu := h.vu i
  have cn := Nat.cast_sub (R := ℝ) (card_le_card nu)
  have cv := Nat.cast_sub (R := ℝ) (card_le_card vu)
  have hX0 : 0 ≤ X := x0.trans hxX
  have d1 : dd (lift n d (m+1) (S i)) (lift n d m (S i)) = (lift n d m (S i)).card - (lift n d (m+1) (S i)).card := by
    unfold dd; rw [sdiff_eq_empty_iff_subset.mpr nu, card_empty, card_sdiff_of_subset nu, cn]; push_cast; ring
  have d2 : dd (lift n d m (S i)) (lift n d m (plus m (S i))) = (lift n d m (S i)).card - (lift n d m (plus m (S i))).card := by
    unfold dd; rw [sdiff_eq_empty_iff_subset.mpr vu, card_empty, card_sdiff_of_subset vu, cv]; push_cast; ring
  have d3 := dd_tri (lift n d (m+1) (S i)) (lift n d m (S i)) (lift n d m (if i = l then plus m (S i) else minus m (S i)))
  have d4 : dd (lift n d m (S i)) (lift n d m (if i = l then plus m (S i) else minus m (S i))) ≤ X * (lift n d m (S i)).card := by
    split
    · rw [d2, hv]
      have := mul_le_mul_of_nonneg_right hxX u0.le
      linarith
    · rw [lift_minus]; unfold dd; rw [sdiff_eq_empty_iff_subset.mpr Subset.rfl, card_empty, Nat.cast_zero, add_zero]
      exact mul_nonneg hX0 u0.le
  rw [d1] at d3
  refine d3.trans ?_
  generalize ((lift n d m (S i)).card : ℝ) = U at *
  generalize ((lift n d (m+1) (S i)).card : ℝ) = N at *
  have e1 : b * x i + s * x i ≤ 2 * X := by nlinarith
  have e2 : (1 / 2) * U ≤ N := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ u0.le) lo
    linarith
  have e3 : (b * x i + s * x i) * U ≤ 2 * X * U := mul_le_mul_of_nonneg_right e1 u0.le
  calc _ ≤ (6 * X + 2 * τ) * (1 / 2 * U) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left e2 (by positivity)

/-- removal of one label while all `x i` are small -/
theorem one_step (P : Par r c n t d ρ a b w) {s τ X : ℝ} (hs : 0 ≤ s) (hsr : s * r ≤ c / 4) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1 / 8)
    {S : Fin r → Finset (Finset ℕ)} (hS : Tm t (m+1) S) {x : Fin r → ℝ} (h : Sizes n d m b s τ S x)
    (k : Fin r) (hk : x k = X) (hX : X ≤ c / 8) (hmax : ∀ i, x i ≤ X) :
    ∃ S' : Fin r → Finset (Finset ℕ), Tm t m S' ∧
      Real.exp (c / 4 * X - r * τ) * ∏ i, ((lift n d (m+1) (S i)).card : ℝ) ≤ ∏ i, ((lift n d m (S' i)).card : ℝ) ∧
      ∀ i, dd (lift n d (m+1) (S i)) (lift n d m (S' i)) ≤ (6 * X + 2 * τ) * (lift n d (m+1) (S i)).card := by
  have r3 := P.r3
  have hr := P.r3'
  have c0 := P.c0; have c1 := P.c1; have b1 := P.b1; have b0 := P.b0
  have hs1 : s ≤ 1 / 8 := by nlinarith
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  obtain ⟨l, hl⟩ := Finite.exists_min x
  have hX0 : 0 ≤ X := hk ▸ h.x0 k
  refine ⟨_, hS.step l, ?_, fun i => ?_⟩
  · have g := gain (τ := τ) c0 c1 P.bc P.blo hs hsr l k hl hk (fun i => ⟨h.x0 i, hmax i⟩) (by linarith) fun i => by
      have := h.x1 i; have := h.x0 i
      have : b * x i ≤ 1 * 1 := mul_le_mul b1.le (h.x1 i) (h.x0 i) (by norm_num)
      have : 0 ≤ s * x i := by positivity
      linarith
    rw [h.prod_step l]
    have hu : 0 ≤ ∏ i, ((lift n d m (S i)).card : ℝ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
    have g2 : ∏ i, ((lift n d (m+1) (S i)).card : ℝ) ≤ (∏ i, (1 - b * x i + s * x i + τ)) *
        ∏ i, ((lift n d m (S i)).card : ℝ) := prod_dom (fun _ => Nat.cast_nonneg _) h.hi
    exact chain (Real.exp_pos _).le hu g2 g
  · exact h.row_dist P hs1 hτ hτ1 (hmax i) hX l

theorem share_num {a b c σ s τ x B κ U N Y : ℝ} (c0 : 0 < c) (a0 : 0 < a) (a1 : a ≤ 1) (hB : a * (1 - b + B) = B)
    (hbx : b * x ≤ 1 - c) (σ0 : 0 ≤ σ) (hσ : σ ≤ c / 2) (hκ : 0 ≤ κ) (hh : b * (1 - x) ≤ B + κ) (h1 : s * x + τ ≤ σ)
    (h2 : s * (1 - x) + τ ≤ σ) (hU : 0 ≤ U) (hN : (1 - b * x - s * x - τ) * U ≤ N) (hY : Y ≤ ((b + s) * (1 - x) + τ) * U) :
    Y ≤ (a + 2 / c * (κ + 2 * σ)) * N := by
  have e4 : 0 ≤ 2 / c * (κ + 2 * σ) := by positivity
  have e2 : c / 2 ≤ 1 - b * x - σ := by linarith
  have e5 : κ + 2 * σ ≤ 2 / c * (κ + 2 * σ) * (1 - b * x - σ) := by
    calc κ + 2 * σ = 2 / c * (κ + 2 * σ) * (c / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left e2 e4
  have e7 : a * σ ≤ σ := by nlinarith
  have e8 : a * (B + κ - b * (1 - x)) ≤ B + κ - b * (1 - x) := mul_le_of_le_one_left (by linarith) a1
  have e9 : 0 ≤ a * κ := by positivity
  have e10 : b * (1 - x) + σ ≤ (a + 2 / c * (κ + 2 * σ)) * (1 - b * x - s * x - τ) := by
    calc b * (1 - x) + σ ≤ (a + 2 / c * (κ + 2 * σ)) * (1 - b * x - σ) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc Y ≤ (b * (1 - x) + σ) * U := hY.trans (mul_le_mul_of_nonneg_right (by linarith) hU)
    _ ≤ ((a + 2 / c * (κ + 2 * σ)) * (1 - b * x - s * x - τ)) * U := mul_le_mul_of_nonneg_right e10 hU
    _ = (a + 2 / c * (κ + 2 * σ)) * ((1 - b * x - s * x - τ) * U) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)

/-- the shares when some `x i` is not small -/
theorem stop_share (P : Par r c n t d ρ a b w) {s τ φ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ) (hφ : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (hσ : r * (s + τ) ≤ c / 2) (hκ : 2 * (r * (s + τ) / c) + 4 * φ ≤ c ^ 2 / 16)
    (hm : m ≤ n) {S : Fin r → Finset (Finset ℕ)} (hS : Tm t (m+1) S) {x : Fin r → ℝ} (h : Sizes n d m b s τ S x)
    (hO : (Om r n t d : ℝ) ≤ Real.exp φ * ∏ i, ((lift n d (m+1) (S i)).card : ℝ))
    (k : Fin r) (hX : c / 8 ≤ x k) (i : Fin r) :
    (((lift n d (m+1) (S i)).filter fun A => m ∈ A).card : ℝ) ≤
      (a + 2 / c * ((2 * (r * (s + τ) / c) + 4 * φ) / (c ^ 3 / 16) + 2 * (s + τ))) * (lift n d (m+1) (S i)).card := by
  have r3 := P.r3
  have hr := P.r3'
  have c0 := P.c0; have c1 := P.c1; have b1 := P.b1; have b0 := P.b0; have bhi := P.bhi; have bc := P.bc
  have a0 := P.a0; have a13 := P.a13
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  obtain ⟨l, hl⟩ := Finite.exists_min x
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = s + τ := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := by rw [hσd]; positivity
  rw [← hσd] at hσ hκ ⊢
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = 2 * (r * σ / c) + 4 * φ := ⟨_, rfl⟩
  rw [← hκd] at hκ ⊢
  have κ0 : 0 ≤ κ := by rw [hκd]; positivity
  have bx : ∀ i, 0 ≤ b * x i ∧ b * x i ≤ 1 - c := fun i => by
    have := h.x0 i; have := h.x1 i
    refine ⟨by positivity, ?_⟩
    nlinarith
  -- Lemma 10
  have key : 1 - x l ≤ Real.exp φ * ∏ i, (1 - b * x i + σ) := by
    have hu : 0 < ∏ i, ((lift n d m (S i)).card : ℝ) := prod_pos fun i _ => h.upos i
    refine le_of_mul_le_mul_right ?_ hu
    rw [← h.prod_step l]
    refine (((hS.step l).rows hm).le').trans (hO.trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (prod_dom (fun i => Nat.cast_nonneg _) fun i => (h.hi i).trans ?_) (Real.exp_pos _).le
    refine mul_le_mul_of_nonneg_right ?_ (h.upos i).le
    have : s * x i ≤ s * 1 := mul_le_mul_of_nonneg_left (h.x1 i) hs
    rw [hσd]; linarith
  have p0 : 0 ≤ ∏ i, (1 - b * x i) := prod_nonneg fun i _ => by linarith [(bx i).2]
  have p1 : ∏ i, (1 - b * x i) ≤ 1 := prod_le_one₀ (fun i _ => by linarith [(bx i).2]) fun i _ => by linarith [(bx i).1]
  have key2 : 1 - x l ≤ ∏ i, (1 - b * x i) + κ := by
    have h1 := prod_perturb c0 σ0 (by linarith : r * σ ≤ c) (u := fun i => 1 - b * x i)
      (fun i => by linarith [(bx i).2]) (fun i => by linarith [(bx i).1])
    have h2 : Real.exp φ ≤ 1 + 2 * φ := by
      have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := φ) (by rwa [abs_of_nonneg hφ]))).2
      nlinarith
    have h3 : 0 ≤ r * σ / c := by positivity
    have h4 : r * σ / c ≤ 1 / 2 := by rw [div_le_iff₀ c0]; linarith
    calc _ ≤ _ := key
      _ ≤ (1 + 2 * φ) * (∏ i, (1 - b * x i) + 2 * (r * σ / c)) := by
          refine mul_le_mul h2 h1 (prod_nonneg fun i _ => by linarith [(bx i).2]) (by positivity)
      _ ≤ _ := by
          rw [hκd]
          have : 2 * φ * (∏ i, (1 - b * x i) + 2 * (r * σ / c)) ≤ 2 * φ * 2 := by gcongr; linarith
          linarith
  have xl : c ^ 3 / 16 ≤ b * x l := by
    have h1 : ∏ i, (1 - b * x i) ≤ 1 - b * x k := by
      rw [← mul_prod_erase univ _ (mem_univ k)]
      refine mul_le_of_le_one_right (by linarith [(bx k).2]) (prod_le_one₀ (fun i _ => by linarith [(bx i).2]) fun i _ => by linarith [(bx i).1])
    have h2 : c * (c / 8) ≤ b * x k := mul_le_mul bc hX (by positivity) b0.le
    have h3 : c ^ 2 / 16 ≤ x l := by linarith
    calc c ^ 3 / 16 = c * (c ^ 2 / 16) := by ring
      _ ≤ _ := mul_le_mul bc h3 (by positivity) b0.le
  have pw : ∏ i, (1 - b * x i) ≤ (1 - b * x l) ^ r := by
    have : ∏ i, (1 - b * x i) ≤ ∏ _i : Fin r, (1 - b * x l) :=
      prod_le_prod₀ (fun i _ => by linarith [(bx i).2]) fun i _ => by
        have : b * x l ≤ b * x i := by gcongr; exact hl i
        linarith
    simpa using this
  have hid : (1 - b + b / ρ ^ r) * ρ = 1 ∧ a = b / ρ ^ r * ρ := by
    have hρ : 0 < ρ := by linarith [P.rho1]
    have h1 := P.top; have h2 := P.ratio
    have h3 : a * ρ ^ r = b * ρ := by
      have h4 : 1 - b ≠ 0 := by linarith
      apply mul_right_cancel₀ h4
      rw [h1] at h2; linarith
    have h4 : a = b / ρ ^ r * ρ := by field_simp; linarith
    refine ⟨?_, h4⟩
    rw [add_mul, ← h4]; linarith
  have root := root_bound r3 P.rho1 b0 b1 hid.1 (h.x0 l) (by positivity) xl κ0 (key2.trans (by linarith))
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁, κ₁ = κ / (c ^ 3 / 16) := ⟨_, rfl⟩
  rw [← hκ₁] at root ⊢
  have κ₁0 : 0 ≤ κ₁ := by rw [hκ₁]; positivity
  have hh : b * (1 - x i) ≤ b / ρ ^ r + κ₁ := by
    refine le_trans ?_ root
    have := hl i
    gcongr
  have h0 : 0 ≤ b * (1 - x i) := mul_nonneg b0.le (by linarith [h.x1 i])
  have sx : s * x i + τ ≤ σ := by
    have : s * x i ≤ s * 1 := by gcongr; exact h.x1 i
    rw [hσd]; linarith
  have sx' : s * (1 - x i) + τ ≤ σ := by
    have : 0 ≤ s * x i := mul_nonneg hs (h.x0 i)
    rw [hσd]; linarith
  have hσ2 : σ ≤ c / 2 := by nlinarith
  have hB : a * (1 - b + b / ρ ^ r) = b / ρ ^ r := by
    calc _ = b / ρ ^ r * ((1 - b + b / ρ ^ r) * ρ) := by rw [hid.2]; ring
      _ = _ := by rw [hid.1, mul_one]
  exact share_num c0 a0 (by linarith) hB (bx i).2 σ0 hσ2 κ₁0 hh sx sx' (h.upos i).le (h.lo i) (h.sh i)

end LargeT
