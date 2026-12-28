module

public import FixedProof.Last.Mean
public import FixedProof.Last.RowSplitB

@[expose] public section

/-! Lemma 30, steps (4) and (5): for `L = D S` the cutoff is close to an affine function of the bases. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- the positions `[a, b)` -/
def seg (n a b : ℕ) : Finset (Fin n) := univ.filter fun x => a ≤ x.val ∧ x.val < b
@[simp] theorem mem_seg {a b : ℕ} {x : Fin n} : x ∈ seg n a b ↔ a ≤ x.val ∧ x.val < b := by simp [seg]

theorem card_seg'' {a b : ℕ} (hb : b ≤ n) : (seg n a b).card = b - a := by
  rw [← Nat.card_Ico a b, ← card_map Fin.valEmbedding (s := seg n a b)]
  congr 1; ext y; simp only [mem_map, mem_seg, Fin.valEmbedding_apply, mem_Ico]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hy; exact ⟨⟨y, by omega⟩, hy, rfl⟩

theorem seg_in {a b : ℕ} (hb : b ≤ m) : seg n a b ⊆ inside n m := fun x hx => by rw [mem_seg] at hx; rw [mem_inside]; omega
theorem seg_out {a b : ℕ} (ha : m ≤ a) : seg n a b ⊆ (inside n m)ᶜ := fun x hx => by rw [mem_seg] at hx; rw [mem_compl, mem_inside]; omega

/-- the bases of the rows exist -/
theorem exists_base {f i : ℕ} (hi : i < r) (hm : r * K ≤ m) (hn : m + r * f ≤ n) : ∃ g, Base n m K f i g := by
  have h1 : (i + 1) * K ≤ m := (Nat.mul_le_mul_right K hi).trans hm
  have h2 : m + (i + 1) * f ≤ n := by have := Nat.mul_le_mul_right f hi; rw [Nat.succ_eq_add_one] at this; omega
  have k1 : K ≤ (i + 1) * K := Nat.le_mul_of_pos_left _ (by omega)
  have k2 : f ≤ (i + 1) * f := Nat.le_mul_of_pos_left _ (by omega)
  have a1 : seg n 0 K ⊆ inside n m := seg_in (by omega)
  have a2 : seg n (i * K) ((i + 1) * K) ⊆ inside n m := seg_in h1
  have a3 : seg n m (m + f) ⊆ (inside n m)ᶜ := seg_out le_rfl
  have a4 : seg n (m + i * f) (m + (i + 1) * f) ⊆ (inside n m)ᶜ := seg_out (by omega)
  have inn : ∀ {S : Finset (Fin n)}, S ⊆ inside n m → S ∩ inside n m = S ∧ S \ inside n m = ∅ := fun h =>
    ⟨inter_eq_left.mpr h, sdiff_eq_empty_iff_subset.mpr h⟩
  have oun : ∀ {S : Finset (Fin n)}, S ⊆ (inside n m)ᶜ → S ∩ inside n m = ∅ ∧ S \ inside n m = S := fun {S} h => by
    have : Disjoint S (inside n m) := disjoint_left.mpr fun x h1 h2 => mem_compl.mp (h h1) h2
    exact ⟨disjoint_iff_inter_eq_empty.mp this, sdiff_eq_self_of_disjoint this⟩
  have dj : ∀ {S T : Finset (Fin n)}, S ⊆ inside n m → T ⊆ (inside n m)ᶜ → Disjoint S T := fun h1 h2 =>
    disjoint_left.mpr fun x a b => mem_compl.mp (h2 b) (h1 a)
  obtain ⟨π, hπ, h⟩ := exists_perm_sets (m := m) ![seg n 0 K, seg n m (m + f)] ![seg n (i * K) ((i + 1) * K), seg n (m + i * f) (m + (i + 1) * f)]
    (by intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact dj a1 a3 | exact (dj a1 a3).symm)
    (by intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact dj a2 a4 | exact (dj a2 a4).symm)
    (by
      intro j; fin_cases j
      · change (seg n 0 K ∩ _).card = (seg n _ _ ∩ _).card
        rw [(inn a1).1, (inn a2).1, card_seg'' (by omega), card_seg'' (by omega), Nat.succ_mul]; omega
      · change (seg n m (m + f) ∩ _).card = (seg n _ _ ∩ _).card
        rw [(oun a3).1, (oun a4).1])
    (by
      intro j; fin_cases j
      · change (seg n 0 K \ _).card = (seg n _ _ \ _).card
        rw [(inn a1).2, (inn a2).2]
      · change (seg n m (m + f) \ _).card = (seg n _ _ \ _).card
        rw [(oun a3).2, (oun a4).2, card_seg'' (by omega), card_seg'' (by omega), Nat.succ_mul]; omega)
  have p0 : π • seg n 0 K = seg n (i * K) ((i + 1) * K) := h 0
  have p1 : π • seg n m (m + f) = seg n (m + i * f) (m + (i + 1) * f) := h 1
  refine ⟨π, hπ, fun x => ?_, fun x => ?_⟩
  · have : π x ∈ π • seg n 0 K ↔ x ∈ seg n 0 K := smul_mem_smul_finset_iff π
    rw [p0, mem_seg, mem_seg] at this; rw [this]; omega
  · have : π x ∈ π • seg n m (m + f) ↔ x ∈ seg n m (m + f) := smul_mem_smul_finset_iff π
    rw [p1, mem_seg, mem_seg] at this; exact this.symm

theorem Base.mul {f i : ℕ} {g ω : Equiv.Perm (Fin n)} (hg : Base n m K f i g) (hω : ω ∈ stab n m (seg n 0 K) (seg n m (m + f))) :
    Base n m K f i (g * ω) := by
  obtain ⟨h1, h2, h3⟩ := mem_stab.mp hω
  refine ⟨(sides n m).mul_mem hg.side h1, fun x => ?_, fun x => ?_⟩
  · rw [Equiv.Perm.mul_apply, ← hg.inn]
    have : ω x ∈ ω • seg n 0 K ↔ x ∈ seg n 0 K := smul_mem_smul_finset_iff ω
    rw [h2, mem_seg, mem_seg] at this; omega
  · rw [Equiv.Perm.mul_apply, ← hg.out]
    have : ω x ∈ ω • seg n m (m + f) ↔ x ∈ seg n m (m + f) := smul_mem_smul_finset_iff ω
    rw [h3, mem_seg, mem_seg] at this; exact this.symm

theorem Base.disj {f i j : ℕ} {g g' : Equiv.Perm (Fin n)} (hg : Base n m K f i g) (hg' : Base n m K f j g') (hij : i ≠ j) :
    Disjoint (g • seg n 0 K) (g' • seg n 0 K) ∧ Disjoint (g • seg n m (m + f)) (g' • seg n m (m + f)) := by
  have key : ∀ {c z : ℕ}, i * c ≤ z → z < (i + 1) * c → j * c ≤ z → z < (j + 1) * c → False := fun {c z} h1 h2 h3 h4 => by
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have := Nat.mul_le_mul_right c h; simp only [Nat.succ_eq_add_one] at this; omega
    · have := Nat.mul_le_mul_right c h; simp only [Nat.succ_eq_add_one] at this; omega
  constructor <;> refine disjoint_left.mpr fun x h1 h2 => ?_ <;> rw [mem_smul_iff, mem_seg] at h1 h2
  · have a1 := (hg.inn _).mp h1.2; have a2 := (hg'.inn _).mp h2.2
    rw [show g (g⁻¹ x) = x from g.apply_symm_apply x] at a1; rw [show g' (g'⁻¹ x) = x from g'.apply_symm_apply x] at a2
    exact key a1.1 a1.2 a2.1 a2.2
  · have a1 := (hg.out _).mp h1; have a2 := (hg'.out _).mp h2
    rw [show g (g⁻¹ x) = x from g.apply_symm_apply x] at a1; rw [show g' (g'⁻¹ x) = x from g'.apply_symm_apply x] at a2
    exact key (c := f) (z := x.val - m) (by omega) (by omega) (by omega) (by omega)

theorem cutoff_abs (hr : 3 ≤ r) (L : ℕ) (σ : Equiv.Perm (Fin n)) : |(cutoff r m d K L F σ : ℝ)| ≤ r * L := by
  have h1 := cutoff_ge (r := r) (m := m) (d := d) (K := K) (F := F) L σ
  have h2 := cutoff_le (r := r) (m := m) (d := d) (K := K) (F := F) L σ
  have h3 : ((r - 1 : ℕ) : ℤ) * L ≤ r * L := by gcongr; omega
  have h4 : (L : ℤ) ≤ r * L := le_mul_of_one_le_left (by omega) (by omega)
  have : |cutoff r m d K L F σ| ≤ (r : ℤ) * L := abs_le.mpr ⟨by linarith, by linarith⟩
  exact_mod_cast this

namespace Cut

/-- step (4) for given numbers -/
theorem rows_sq_le (c : Cut r n t u d m K h η F) (hs : 1000000 * r * η ≤ 1) {S C κ : ℝ} {D L : ℕ} (hS : 1 ≤ S) (hC : 0 ≤ C)
    (hD : 1 ≤ D) (hLS : (L : ℝ) = D * S) (hκ : S * HH h m ≤ κ) (hκD : 100 * r ^ 2 * D * κ ≤ 1)
    (hf : ∀ y : ℕ, y * HH h m ≤ 1 → (acc m d F (K + (y + 1)) + (1 - acc m d F (K - y))) * (1 + y / S) ^ 3 ≤ C ∧
      upper m d K F y * (1 + y / S) ^ 3 ≤ C * (y + S) * weight n d m K)
    {g : ℕ → Equiv.Perm (Fin n)} (hg : ∀ i < r, Base n m K ((n - m) / r) i (g i)) :
    avg n m (fun σ => (∑ i ∈ range r, (cutoff r m d K L F (σ * g i) : ℝ)) ^ 2) ≤
      (r ^ 3 * C / D + (1920 * r ^ 7 * D ^ 3 + 8000 * r ^ 5 * Real.exp (2000 * r ^ 2) * D * C) * κ) * S ^ 2 := by
  have r3 := c.r3; have r0 : (0 : ℝ) < r := by linarith
  have P0 := c.P0; have H0 := c.HH0; have w0 := c.W0; have hr := c.hr
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have κ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  have b1 : (((r - 1 : ℕ) : ℝ)) ≤ r := by exact_mod_cast Nat.sub_le r 1
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ L := by rw [hLS]; nlinarith
    exact_mod_cast this
  have SP : S ≤ κ * √(m : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left c.P_le_HH (by linarith : 0 ≤ S)
    have h2 := h1.trans hκ
    rwa [mul_one_div, div_le_iff₀ P0] at h2
  have sP : 1 ≤ √(m : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast c.m0'
  have hLm : 100 * (r : ℝ) ^ 2 * L ≤ m := by
    calc _ = 100 * (r : ℝ) ^ 2 * D * S := by rw [hLS]; ring
      _ ≤ 100 * (r : ℝ) ^ 2 * D * (κ * √(m : ℝ)) := by gcongr
      _ = (100 * (r : ℝ) ^ 2 * D * κ) * √(m : ℝ) := by ring
      _ ≤ 1 * √(m : ℝ) := by gcongr
      _ ≤ √(m : ℝ) * √(m : ℝ) := by gcongr
      _ = m := Real.mul_self_sqrt (by positivity)
  have hLH : (((r - 1) * L : ℕ) : ℝ) * HH h m ≤ 1 := by
    push_cast; rw [hLS]
    calc _ = ((r - 1 : ℕ) : ℝ) * D * (S * HH h m) := by ring
      _ ≤ r * D * κ := by gcongr
      _ ≤ 100 * r ^ 2 * D * κ := by gcongr; nlinarith
      _ ≤ 1 := hκD
  have LH : (L : ℝ) * HH h m ≤ 1 := le_trans (by gcongr; exact_mod_cast Nat.le_mul_of_pos_left _ (by omega)) hLH
  have h1 := c.rows_pos hL1 hLm hg
  have h2 := c.mean_ge hs hS hC hLH fun y hy => (hf y (le_trans (by gcongr) hLH)).1
  have h3 := (hf L LH).2
  have yS : (L : ℝ) / S = D := by rw [hLS]; field_simp
  rw [yS] at h3
  have U1 : upper m d K F L / weight n d m K ≤ C * S / D ^ 2 := by
    rw [div_le_div_iff₀ w0 (by positivity)]
    have a : (0 : ℝ) < 1 + D := by linarith
    have : upper m d K F L * (1 + D) ^ 2 ≤ C * S * weight n d m K := by
      refine le_of_mul_le_mul_right ?_ a
      calc _ = upper m d K F L * (1 + D) ^ 3 := by ring
        _ ≤ _ := h3
        _ = _ := by rw [hLS]; ring
    refine le_trans ?_ this
    have := upper_nonneg (F := F) (m := m) c.hKd L
    gcongr; linarith
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (2000 * (r : ℝ) ^ 2) := ⟨_, rfl⟩
  have E0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  rw [← hE] at h2 ⊢
  -- the mean of each row
  have mean : avg n m (fun σ => ∑ i ∈ range r, (cutoff r m d K L F (σ * g i) : ℝ)) = r * avg n m fun σ => (cutoff r m d K L F σ : ℝ) := by
    rw [avg_sum, sum_congr rfl fun i hi => avg_mul_right (hg i (mem_range.mp hi)).side fun σ => (cutoff r m d K L F σ : ℝ), sum_const, card_range, nsmul_eq_mul]
  have pt : ∀ σ ∈ sides n m, (∑ i ∈ range r, (cutoff r m d K L F (σ * g i) : ℝ)) ^ 2 ≤
      r ^ 2 * L * (2 * max (∑ i ∈ range r, (cutoff r m d K L F (σ * g i) : ℝ)) 0 - ∑ i ∈ range r, (cutoff r m d K L F (σ * g i) : ℝ)) := fun σ _ => by
    have : |∑ i ∈ range r, (cutoff r m d K L F (σ * g i) : ℝ)| ≤ r ^ 2 * L := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => cutoff_abs hr L _).trans (le_of_eq ?_))
      rw [sum_const, card_range, nsmul_eq_mul]; ring
    generalize ∑ i ∈ range r, (cutoff r m d K L F (σ * g i) : ℝ) = X at this ⊢
    obtain ⟨x1, x2⟩ := abs_le.mp this
    rcases le_total 0 X with x | x
    · rw [max_eq_left x]; nlinarith
    · rw [max_eq_right x]; nlinarith
  refine (avg_mono pt).trans ?_
  rw [avg_mul, avg_sub, avg_mul, mean]
  have g1 : 960 * (r : ℝ) ^ 5 * L ^ 2 / √(m : ℝ) ≤ 960 * r ^ 5 * D ^ 2 * κ * S := by
    rw [div_le_iff₀ P0, hLS]
    calc _ = 960 * (r : ℝ) ^ 5 * D ^ 2 * S * S := by ring
      _ ≤ 960 * (r : ℝ) ^ 5 * D ^ 2 * S * (κ * √(m : ℝ)) := by gcongr
      _ = _ := by ring
  have g2 : 8000 * (r : ℝ) ^ 2 * E * HH h m * C * S ^ 2 ≤ 8000 * r ^ 2 * E * C * κ * S := by
    calc _ = 8000 * (r : ℝ) ^ 2 * E * C * S * (S * HH h m) := by ring
      _ ≤ 8000 * (r : ℝ) ^ 2 * E * C * S * κ := by gcongr
      _ = _ := by ring
  have g3 : -(avg n m fun σ => (cutoff r m d K L F σ : ℝ)) ≤ C * S / D ^ 2 + 8000 * r ^ 2 * E * C * κ * S := by linarith
  calc _ ≤ (r : ℝ) ^ 2 * L * (2 * (960 * r ^ 5 * D ^ 2 * κ * S) + r * (C * S / D ^ 2 + 8000 * r ^ 2 * E * C * κ * S)) := by
        have := mul_le_mul_of_nonneg_left g3 r0.le
        gcongr _ * ?_
        linarith [h1.trans g1]
    _ = _ := by rw [hLS]; field_simp; ring

end Cut

/-- Lemma 30, steps (1) to (5): with `L = D S` the cutoff is close to an affine function of the bases, and its mean is small -/
theorem Cut.affine (hr : 3 ≤ r) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F → η ≤ η₀ →
      ∃ (a : ℝ) (c c' : Fin n → ℝ), avg n m (fun σ => ((cutoff r m d K (D * transition r m d K F δ₀) F σ : ℝ) -
        (a + lin c (σ • seg n 0 K) + lin c' (σ • seg n m (m + (n - m) / r)))) ^ 2) ≤ ε * (transition r m d K F δ₀ : ℝ) ^ 2 ∧
        avg n m (fun σ => (cutoff r m d K (D * transition r m d K F δ₀) F σ : ℝ)) ^ 2 ≤ ε * (transition r m d K F δ₀ : ℝ) ^ 2 := by
  obtain ⟨δ₁, h1, H⟩ := Cut.tails_poly hr
  refine ⟨δ₁, h1, fun δ₀ δ0 hδ ε ε0 => ?_⟩
  obtain ⟨C, C0, G⟩ := H 1 le_rfl 3
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  refine ⟨⌈2 * r ^ 3 * C / ε⌉₊ + 1, by omega, fun D hD => ?_⟩
  have D1 : 1 ≤ D := by omega
  have D1' : (1 : ℝ) ≤ D := by exact_mod_cast D1
  have D2 : 2 * r ^ 3 * C / ε ≤ D := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * r ^ 3 * C / ε⌉₊ ≤ D))
  obtain ⟨B, hB⟩ : ∃ B, B = 1920 * (r : ℝ) ^ 7 * D ^ 3 + 8000 * r ^ 5 * Real.exp (2000 * r ^ 2) * D * C := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (1 / (100 * (r : ℝ) ^ 2 * D)) (ε / (2 * B)) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κ1 : 100 * (r : ℝ) ^ 2 * D * κ ≤ 1 := by
    calc _ ≤ 100 * (r : ℝ) ^ 2 * D * (1 / (100 * (r : ℝ) ^ 2 * D)) := by gcongr; rw [hκ]; exact min_le_left _ _
      _ = 1 := by field_simp
  have κ2 : B * κ ≤ ε / 2 := by
    calc _ ≤ B * (ε / (2 * B)) := by gcongr; rw [hκ]; exact min_le_right _ _
      _ = _ := by field_simp
  have κ3 : κ ≤ 1 := by
    have : (1 : ℝ) ≤ 100 * r ^ 2 * D := by nlinarith [mul_le_mul r3 r3 (by norm_num) r0.le]
    nlinarith
  obtain ⟨η₀, h0, T⟩ := G δ₀ κ δ0 hδ κ0 κ3
  refine ⟨η₀, h0, fun {n t u d m K h η F} c hle => ?_⟩
  obtain ⟨a1, t1, -, t3, -, base⟩ := T c hle
  have S1 : (1 : ℝ) ≤ transition r m d K F δ₀ := by exact_mod_cast t1
  set S := transition r m d K F δ₀
  have hmn := c.mn; have hm := c.hm; have ht := c.ht
  obtain ⟨f, hf⟩ : ∃ f, f = (n - m) / r := ⟨_, rfl⟩
  have rf : r * f ≤ n - m := by rw [hf]; exact Nat.mul_div_le _ _
  have hrK : r * K ≤ m := by omega
  rw [← hf]
  choose g hg using fun i : Fin r => exists_base (n := n) (m := m) (K := K) (f := f) i.2 hrK (by omega)
  have rk3 : 3 * K ≤ r * K := Nat.mul_le_mul_right K hr
  have rf3 : 3 * f ≤ r * f := Nat.mul_le_mul_right f hr
  have cI : (inside n m).card = m := card_inside hmn
  have cJ : ((inside n m)ᶜ).card = n - m := by rw [card_compl, Fintype.card_fin, cI]
  have cU : (seg n 0 K).card = K := by rw [card_seg'' (by omega)]; omega
  have cV : (seg n m (m + f)).card = f := by rw [card_seg'' (by omega)]; omega
  have b0 : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
  have cfb : ∀ {M A : ℕ}, r * A ≤ M → 0 < M → ∀ j, Lev.cf M A A j ≤ (1 / ((r - 1 : ℕ) : ℝ)) ^ j := fun {M A} h1 h2 j => by
    have h3 : 3 * A ≤ r * A := Nat.mul_le_mul_right A hr
    refine (Lev.cf_le (by omega) (by omega)).trans (pow_le_pow_left₀ (by positivity) ?_ j)
    have : 0 < M - A := by omega
    rw [div_le_div_iff₀ (by exact_mod_cast this) b0, one_mul]
    have : A * (r - 1) ≤ M - A := by rw [Nat.mul_sub, mul_one, mul_comm A r]; omega
    exact_mod_cast this
  have hnm : 0 < n - m := by have := c.hdm; have := c.hd0; omega
  obtain ⟨a, c₁, c₂, hA⟩ := rows_form hr rfl rfl (U := seg n 0 K) (V := seg n m (m + f)) (seg_in (by omega)) (seg_out le_rfl)
    (by rw [cU, cI]; omega) (by rw [cV, cJ]; omega) (by rw [cU, cI]; exact cfb hrK (by omega)) (by rw [cV, cJ]; exact cfb rf hnm)
    (fun σ => (cutoff r m d K (D * S) F σ : ℝ)) (fun i => (hg i).side) (fun i j hij => ((hg i).disj (hg j) fun e => hij (Fin.ext e)).1)
    (fun i j hij => ((hg i).disj (hg j) fun e => hij (Fin.ext e)).2)
  refine ⟨a, c₁, c₂, ?_⟩
  have each : ∀ ω : Fin r → stab n m (seg n 0 K) (seg n m (m + f)),
      avg n m (fun σ => (∑ i, (cutoff r m d K (D * S) F (σ * (g i * (ω i).1)) : ℝ)) ^ 2) ≤ ε * (S : ℝ) ^ 2 := fun ω => by
    have := c.rows_sq_le a1 (S := S) (C := C) (κ := κ) (D := D) (L := D * S) S1 C0.le D1 (by push_cast; ring) t3 κ1 (fun y hy => base y hy)
      (g := fun i => if hi : i < r then g ⟨i, hi⟩ * (ω ⟨i, hi⟩).1 else 1) (fun i hi => by
        rw [dite_eq_left hi, ← hf]; exact (hg ⟨i, hi⟩).mul (ω ⟨i, hi⟩).2)
    have e : ∀ σ : Equiv.Perm (Fin n), ∑ i ∈ range r, (cutoff r m d K (D * S) F (σ * if hi : i < r then g ⟨i, hi⟩ * (ω ⟨i, hi⟩).1 else 1) : ℝ) =
        ∑ i, (cutoff r m d K (D * S) F (σ * (g i * (ω i).1)) : ℝ) := fun σ => by
      rw [← Fin.sum_univ_eq_sum_range fun i => (cutoff r m d K (D * S) F (σ * if hi : i < r then g ⟨i, hi⟩ * (ω ⟨i, hi⟩).1 else 1) : ℝ)]
      exact sum_congr rfl fun i _ => by rw [dite_eq_left i.2]
    simp only [e] at this
    refine this.trans ?_
    rw [← hB]
    have : (r : ℝ) ^ 3 * C / D ≤ ε / 2 := by
      rw [div_le_iff₀ ε0] at D2
      rw [div_le_iff₀ (by positivity)]; linarith
    gcongr; linarith
  have E1 : 𝔼 ω : Fin r → stab n m (seg n 0 K) (seg n m (m + f)),
      avg n m (fun σ => (∑ i, (cutoff r m d K (D * S) F (σ * (g i * (ω i).1)) : ℝ)) ^ 2) ≤ ε * (S : ℝ) ^ 2 :=
    expect_le univ_nonempty fun ω _ => each ω
  have r2 : 2 / (r : ℝ) ≤ 1 := by rw [div_le_one r0]; linarith
  have E0 : 0 ≤ 𝔼 ω : Fin r → stab n m (seg n 0 K) (seg n m (m + f)),
      avg n m (fun σ => (∑ i, (cutoff r m d K (D * S) F (σ * (g i * (ω i).1)) : ℝ)) ^ 2) :=
    expect_nonneg fun ω _ => avg_nonneg fun σ _ => sq_nonneg _
  refine ⟨hA.trans ?_, ?_⟩
  · calc _ ≤ 1 * (ε * (S : ℝ) ^ 2) := by gcongr
      _ = _ := one_mul _
  · have h1 := each fun _ => 1
    have h2 := avg_sq_le (n := n) (m := m) fun σ => ∑ i, (cutoff r m d K (D * S) F (σ * (g i * ((fun _ => 1 : Fin r → stab n m (seg n 0 K) (seg n m (m + f))) i).1)) : ℝ)
    have h3 : avg n m (fun σ => ∑ i, (cutoff r m d K (D * S) F (σ * (g i * ((fun _ => 1 : Fin r → stab n m (seg n 0 K) (seg n m (m + f))) i).1)) : ℝ)) =
        r * avg n m fun σ => (cutoff r m d K (D * S) F σ : ℝ) := by
      rw [avg_sum, sum_congr rfl fun i _ => avg_mul_right ((sides n m).mul_mem (hg i).side (mem_stab.mp (1 : stab n m (seg n 0 K) (seg n m (m + f))).2).1) fun σ => (cutoff r m d K (D * S) F σ : ℝ),
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h3] at h2
    have h4 := h2.trans h1
    refine le_trans ?_ h4
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)

end Last
