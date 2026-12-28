module

public import FixedProof.Last.Charge
public import Joined.Last.Pair

@[expose] public section

/-! Lemma 28 (b): `p_j ≤ 16 (r-1)⁴ d_l²` for `j = (r-1) l + i`, `1 ≤ i ≤ r-1`. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- the `d`-sets containing `S` with the same labels in `[m]` -/
def enl (m d : ℕ) (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  univ.filter fun B => S ⊆ B ∧ B.card = d ∧ B ∩ inside n m = S ∩ inside n m

theorem mem_enl {S B : Finset (Fin n)} : B ∈ enl m d S ↔ S ⊆ B ∧ B.card = d ∧ B ∩ inside n m = S ∩ inside n m := by
  simp [enl]

theorem enl_smul {S : Finset (Fin n)} {σ : Equiv.Perm (Fin n)} (h : σ ∈ sides n m) (Φ : Finset (Fin n) → ℝ) :
    𝔼 B ∈ enl m d (σ • S), Φ B = 𝔼 B ∈ enl m d S, Φ (σ • B) := by
  classical
  have : enl m d (σ • S) = (enl m d S).image (σ • ·) := by
    ext B; simp only [mem_image, mem_enl]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨σ⁻¹ • B, ⟨fun x hx => ?_, ?_, ?_⟩, smul_inv_smul _ _⟩
      · rw [mem_smul_iff, inv_inv]; exact h1 (mem_smul'.mpr hx)
      · rw [card_smul', h2]
      · rw [smul_inter_inside ((sides n m).inv_mem h), h3, smul_inter_inside h, inv_smul_smul]
    · rintro ⟨B, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨smul_finset_subset_smul_finset h1, by rw [card_smul', h2],
        by rw [smul_inter_inside h, smul_inter_inside h, h3]⟩
  rw [this, expect_image (fun _ _ _ _ e => MulAction.injective σ e)]

theorem enl_nonempty {S : Finset (Fin n)} (hm : m ≤ n) (hS : S.card ≤ d) (hd : d ≤ (S ∩ inside n m).card + (n - m)) :
    (enl m d S).Nonempty := by
  have h1 := card_sdiff_add_card_inter S (inside n m)
  have h2 : (S ∪ (inside n m)ᶜ).card = (S ∩ inside n m).card + (n - m) := by
    rw [show S ∪ (inside n m)ᶜ = (S ∩ inside n m) ∪ (inside n m)ᶜ by ext x; simp only [mem_union, mem_inter, mem_compl]; tauto,
      card_union_of_disjoint (by rw [disjoint_left]; intro x hx; simp only [mem_inter, mem_compl] at hx ⊢; tauto), card_outside hm]
  obtain ⟨B, g1, g2, g3⟩ := exists_subsuperset_card_eq (subset_union_left (s₁ := S) (s₂ := (inside n m)ᶜ)) hS (h2 ▸ hd)
  refine ⟨B, mem_enl.mpr ⟨g1, g3, ?_⟩⟩
  ext x; simp only [mem_inter]
  have a := @g1 x; have b := @g2 x; simp only [mem_union, mem_compl] at b; tauto

/-- a private enlargement of a uniform set is uniform in its rank -/
theorem enl_avg {S : Finset (Fin n)} (hm : m ≤ n) (hS : S.card ≤ d) (hd : d ≤ (S ∩ inside n m).card + (n - m))
    (Φ : Finset (Fin n) → ℝ) :
    avg n m (fun σ => 𝔼 B ∈ enl m d (σ • S), Φ B) = 𝔼 X ∈ slice n m d (S ∩ inside n m).card, Φ X := by
  rw [avg_congr fun σ hσ => enl_smul hσ Φ, avg_comm, ← expect_const (enl_nonempty hm hS hd) (𝔼 X ∈ slice n m d _, Φ X)]
  refine expect_congr rfl fun B hB => ?_
  obtain ⟨_, h2, h3⟩ := mem_enl.mp hB
  exact avg_slice (mem_slice.mpr ⟨h2, by rw [h3]⟩) Φ

theorem ind_enl {S : Finset (Fin n)} (F : Finset (Finset (Fin n))) :
    0 ≤ 𝔼 B ∈ enl m d S, ind F B ∧ 𝔼 B ∈ enl m d S, ind F B ≤ 1 := by
  refine ⟨expect_nonneg fun _ _ => ind_nonneg _ _, ?_⟩
  rcases (enl m d S).eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · exact expect_le h fun _ _ => ind_le_one _ _

/-- rows that cover too much are not all accepted -/
theorem rows_reject (hf : Feasible r t F) (S : Fin r → Finset (Fin n)) (hS : n < (univ.biUnion S).card + t) :
    ∃ i, 𝔼 B ∈ enl m d (S i), ind F B = 0 := by
  by_contra hc; push Not at hc
  have : ∀ i, ∃ B ∈ enl m d (S i), B ∈ F := fun i => by
    by_contra h; push Not at h
    exact hc i (expect_eq_zero fun B hB => ite_eq_right (h B hB))
  choose B h1 h2 using this
  have h3 := hf B h2
  have h4 : univ.biUnion S ⊆ univ.biUnion B := biUnion_mono fun i _ => (mem_enl.mp (h1 i)).1
  have := card_le_card h4; omega

theorem smul_biUnion' (σ : Equiv.Perm (Fin n)) (S : Fin r → Finset (Fin n)) :
    (univ.biUnion fun i => σ • S i).card = (univ.biUnion S).card := by
  rw [← card_smul' σ (univ.biUnion S)]; congr 1
  ext x; simp only [mem_biUnion, mem_univ, true_and, mem_smul_iff]

/-- the first row lies in `F` only if another one does not -/
theorem rows_union [NeZero r] (hf : Feasible r t F) (S : Fin r → Finset (Fin n)) (hS : n < (univ.biUnion S).card + t)
    (σ : Equiv.Perm (Fin n)) : 𝔼 B ∈ enl m d (σ • S 0), ind F B ≤
      ∑ i ∈ univ.erase (0 : Fin r), (𝔼 B ∈ enl m d (σ • S 0), ind F B) * (1 - 𝔼 B ∈ enl m d (σ • S i), ind F B) := by
  obtain ⟨i, hi⟩ := rows_reject (m := m) (d := d) hf (fun i => σ • S i) (by rw [smul_biUnion']; exact hS)
  have h0 := ind_enl (m := m) (d := d) (S := σ • S 0) F
  have nn : ∀ i ∈ univ.erase (0 : Fin r),
      0 ≤ (𝔼 B ∈ enl m d (σ • S 0), ind F B) * (1 - 𝔼 B ∈ enl m d (σ • S i), ind F B) := fun i _ =>
    mul_nonneg h0.1 (by linarith [(ind_enl (m := m) (d := d) (S := σ • S i) F).2])
  by_cases h : i = 0
  · rw [← h, hi]; simp
  · refine le_trans (le_of_eq ?_) (single_le_sum nn (mem_erase.mpr ⟨h, mem_univ i⟩))
    simp only [hi]; ring

theorem card_seg_le {lo hi : ℕ} : (univ.filter fun x : Fin n => lo ≤ x.val ∧ x.val < hi).card ≤ hi - lo := by
  rw [← Nat.card_Ico lo hi]
  exact card_le_card_of_injOn (fun x => x.val) (fun x hx => by simpa using hx) fun x _ y _ h => Fin.ext h

theorem interval_cover {A B b y : ℕ} (h1 : A ≤ y) (h2 : y < A + b * B) : ∃ i < b, A + i * B ≤ y ∧ y < A + (i + 1) * B := by
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with rfl | h
    · omega
    · exact h
  refine ⟨(y - A) / B, (Nat.div_lt_iff_lt_mul hB).mpr (by omega), ?_, ?_⟩
  · have := Nat.div_mul_le_self (y - A) B; omega
  · have := Nat.lt_div_mul_add (a := y - A) hB; rw [add_mul, one_mul]; omega

/-- a row: an interval inside and an interval outside -/
def row (n m lo hi lo' hi' : ℕ) : Finset (Fin n) :=
  univ.filter fun x => (x.val < m ∧ lo ≤ x.val ∧ x.val < hi) ∨ (m + lo' ≤ x.val ∧ x.val < m + hi')

theorem mem_row {lo hi lo' hi' : ℕ} {x : Fin n} : x ∈ row n m lo hi lo' hi' ↔
    (x.val < m ∧ lo ≤ x.val ∧ x.val < hi) ∨ (m + lo' ≤ x.val ∧ x.val < m + hi') := by simp [row]

theorem row_in {lo hi lo' hi' : ℕ} (hm : m ≤ n) (h : hi ≤ m) : (row n m lo hi lo' hi' ∩ inside n m).card = hi - lo := by
  rw [← card_seg' (n := n) (lo := lo) (hi := hi) (by omega)]; congr 1
  ext x; simp only [mem_inter, mem_row, mem_inside, mem_filter, mem_univ, true_and]; omega

theorem row_out {lo hi lo' hi' : ℕ} : (row n m lo hi lo' hi' \ inside n m).card ≤ hi' - lo' := by
  refine le_trans (card_le_card fun x hx => ?_) (card_seg_le (n := n) (lo := m + lo') (hi := m + hi') |>.trans (by omega))
  simp only [mem_sdiff, mem_row, mem_inside, mem_filter, mem_univ, true_and] at hx ⊢; omega

theorem row_disjoint {lo hi lo' hi' l₁ h₁ l₁' h₁' : ℕ} (h : hi ≤ l₁ ∨ h₁ ≤ lo) (h' : hi' ≤ l₁' ∨ h₁' ≤ lo') :
    Disjoint (row n m lo hi lo' hi') (row n m l₁ h₁ l₁' h₁') := by
  rw [disjoint_left]; intro x hx hy; rw [mem_row] at hx hy; omega

namespace Cut
variable (c : Cut r n t u d m K h η F)
include c

theorem m_ge : 90000 ≤ m := by
  have h1 := c.large
  have h2 := c.η0
  have h3 := c.η1
  have h4 := c.m0'
  have h5 : (1 : ℝ) ≤ 1 / 300 * (1 / 300 * m) := by
    refine h1.trans ?_
    have := c.hhη; have := c.hh; gcongr; linarith
  have : (90000 : ℝ) ≤ m := by linarith
  exact_mod_cast this

theorem N_ge : 18432 ≤ n - m := by
  have h1 : (90000 : ℝ) ≤ m := by exact_mod_cast c.m_ge
  have h2 := c.hN; have h3 := c.η1
  have : (18432 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by rw [c.N_cast]; nlinarith
  exact_mod_cast this

theorem r_le_t : r ≤ t := by
  have h1 := c.t_ge; have h2 := c.large; have h3 := c.η1; have h4 := c.r3; have h5 := c.η0
  have h6 : 300 ≤ h * m := by
    by_contra h'; push Not at h'
    have : η * (h * m) < 1 / 300 * 300 := by
      have : 0 < h * m := by have := c.hh; have := c.m0'; positivity
      calc _ ≤ 1 / 300 * (h * m) := by gcongr
        _ < _ := by gcongr
    linarith
  have : (r : ℝ) ≤ t := by
    refine le_trans ?_ h1
    have : 0 ≤ (1 - η) * r := mul_nonneg (by linarith) (by linarith)
    calc (r : ℝ) ≤ (1 - 1 / 300) * r * 300 := by linarith
      _ ≤ (1 - η) * r * (h * m) := by gcongr
      _ = _ := by ring
  exact_mod_cast this

/-- sizes for offsets up to `m / (8000 r)` -/
theorem sizes {j : ℕ} (hj : (j : ℝ) ≤ m / (8000 * r)) :
    100 * (K + j) ≤ 35 * m ∧ 100 * (d - K + j) ≤ 35 * (n - m) ∧ j ≤ K ∧ K + j ≤ d := by
  have h1 := c.m0'; have h2 := c.r3; have h3 := c.η1; have h4 := c.η0; have h5 := c.hN; have hh := c.hh; have hη := c.hhη
  have hKd : (K : ℝ) ≤ d := by exact_mod_cast c.hKd
  have ht : (0 : ℝ) ≤ t := by positivity
  have hj1 : (j : ℝ) ≤ m / 24000 := hj.trans (by gcongr; linarith)
  have hj2 : (j : ℝ) ≤ m / (32 * r) := hj.trans (by gcongr; norm_num)
  have e1 : (K : ℝ) ≤ m / 3 := by
    rw [c.Kr]; have : (m : ℝ) / r ≤ m / 3 := by gcongr
    have : 0 ≤ (t : ℝ) / r := by positivity
    linarith
  have e2 : (d : ℝ) - K ≤ (n - m) / 3 + (1 + η) * h * (n - m) := by
    rw [c.dKr]
    have hN := c.N0'
    have a : ((n : ℝ) - m) / r ≤ (n - m) / 3 := by gcongr
    have b : ((t : ℝ) + u) / r ≤ (1 + η) * h * (n - m) := by
      rw [div_le_iff₀ (by linarith)]; have := c.tu_le; linarith
    linarith
  have e3 : (1 + η) * h * (n - m) ≤ 1 / 200 * (n - m) := by
    have hN := c.N0'
    gcongr; nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (100 : ℝ) * (K + j) ≤ 35 * m := by linarith
    exact_mod_cast this
  · have : (100 : ℝ) * (((d - K : ℕ) : ℝ) + j) ≤ 35 * ((n - m : ℕ) : ℝ) := by
      rw [c.N_cast, Nat.cast_sub c.hKd]; nlinarith
    exact_mod_cast this
  · have := hj2.trans c.K_ge; exact_mod_cast this
  · have : (K : ℝ) + j ≤ d := by
      have a : ((n : ℝ) - m) / r ≤ d - K := by
        rw [c.dKr]; have : 0 ≤ ((t : ℝ) + u) / r := by positivity
        linarith
      have b : (m : ℝ) / (32 * r) ≤ (n - m) / r := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (m : ℝ) * 1 ≤ (n - m) * 32 := by nlinarith
        nlinarith
      linarith
    exact_mod_cast this

/-- Lemma 28 (b) -/
theorem square {l i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ r - 1) (hj : (((r - 1) * l + i : ℕ) : ℝ) ≤ m / (8000 * r)) :
    acc m d F (K + ((r - 1) * l + i)) ≤ 16 * (r : ℝ) ^ 4 * (1 - acc m d F (K - l)) ^ 2 := by
  classical
  obtain ⟨j, hjdef⟩ : ∃ j, j = (r - 1) * l + i := ⟨_, rfl⟩
  rw [← hjdef] at hj ⊢
  have hr := c.hr; have hm := c.hm; have hu := c.hu; have hdm := c.hdm; have hKd := c.hKd
  have hrt := c.r_le_t; have hmn := c.mn
  have : NeZero r := ⟨by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
  have hb' : r - 1 = b := by omega
  rw [hb'] at hjdef h2
  have b2 : 2 ≤ b := by omega
  have hlj : l ≤ j := by nlinarith
  obtain ⟨s1, s2, s3, s4⟩ := c.sizes hj
  have hlK : l ≤ K := by omega
  -- targets
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = d - K - j := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, T₁ = d - K + l := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = K - l := ⟨_, rfl⟩
  have tot1 : K + j + b * κ + t = m + i := by
    have : b * κ + b * l = b * K := by rw [← mul_add]; congr 1; omega
    rw [hm, hb]; nlinarith
  have tot2 : n - m + i ≤ T₀ + b * T₁ + t := by
    have e1 : b * T₁ = b * (d - K) + b * l := by rw [hT₁]; ring
    have e2 : (b + 1) * (d - K) + (b + 1) * K = u + n := by
      rw [hu, hb, ← mul_add]; congr 1; omega
    have e3 : (b + 1) * K + t = m := by rw [hm, hb]; ring
    have e4 : (b + 1) * (d - K) = b * (d - K) + (d - K) := by ring
    omega
  have tot3 : n - m ≤ T₀ + b * T₁ := by
    have e1 : b * T₁ = b * (d - K) + b * l := by rw [hT₁]; ring
    have e2 : (b + 1) * (d - K) + (b + 1) * K = u + n := by
      rw [hu, hb, ← mul_add]; congr 1; omega
    have e3 : (b + 1) * K + t = m := by rw [hm, hb]; ring
    have e4 : (b + 1) * (d - K) = b * (d - K) + (d - K) := by ring
    omega
  -- rows
  let S : Fin r → Finset (Fin n) := fun x => if x.val = 0 then row n m 0 (K + j) 0 T₀ else
    row n m (K + j + (x.val - 1) * κ) (K + j + (x.val - 1 + 1) * κ) (T₀ + (x.val - 1) * T₁) (T₀ + (x.val - 1 + 1) * T₁)
  have S0 : S 0 = row n m 0 (K + j) 0 T₀ := by simp [S]
  have Si : ∀ x : Fin r, x ≠ 0 → S x = row n m (K + j + (x.val - 1) * κ) (K + j + (x.val - 1 + 1) * κ)
      (T₀ + (x.val - 1) * T₁) (T₀ + (x.val - 1 + 1) * T₁) := fun x hx =>
    ite_eq_right fun h => hx (Fin.ext (by simpa using h))
  have top : ∀ x : Fin r, x ≠ 0 → K + j + (x.val - 1 + 1) * κ ≤ m := fun x hx => by
    have : (x.val - 1 + 1) * κ ≤ b * κ := Nat.mul_le_mul_right _ (by have := x.2; omega)
    omega
  have in0 : (S 0 ∩ inside n m).card = K + j := by rw [S0, row_in hmn (by omega)]; omega
  have ini : ∀ x : Fin r, x ≠ 0 → (S x ∩ inside n m).card = κ := fun x hx => by
    rw [Si x hx, row_in hmn (top x hx), add_mul]; omega
  have out0 : (S 0 \ inside n m).card ≤ T₀ := by rw [S0]; exact row_out.trans (by omega)
  have outi : ∀ x : Fin r, x ≠ 0 → (S x \ inside n m).card ≤ T₁ := fun x hx => by
    rw [Si x hx]; exact row_out.trans (by rw [add_mul]; omega)
  have cover : n < (univ.biUnion S).card + t := by
    have h : (univ.filter fun x : Fin n => 0 ≤ x.val ∧ x.val < K + j + b * κ) ∪ (inside n m)ᶜ ⊆ univ.biUnion S := fun y hy => by
      rw [mem_biUnion]
      rcases mem_union.mp hy with hy | hy
      · simp only [mem_filter, mem_univ, true_and] at hy
        by_cases h0 : y.val < K + j
        · exact ⟨0, mem_univ _, by rw [S0, mem_row]; omega⟩
        · obtain ⟨a, a1, a2, a3⟩ := interval_cover (by omega : K + j ≤ y.val) hy.2
          have hx : (⟨a + 1, by omega⟩ : Fin r) ≠ 0 := fun h => by have := congrArg Fin.val h; simp at this
          refine ⟨⟨a + 1, by omega⟩, mem_univ _, ?_⟩
          rw [Si _ hx, mem_row]; simp only [Nat.add_sub_cancel]; omega
      · simp only [mem_compl, mem_inside] at hy
        by_cases h0 : y.val - m < T₀
        · exact ⟨0, mem_univ _, by rw [S0, mem_row]; omega⟩
        · obtain ⟨a, a1, a2, a3⟩ := interval_cover (by omega : T₀ ≤ y.val - m) (by have := y.2; omega : y.val - m < T₀ + b * T₁)
          have hx : (⟨a + 1, by omega⟩ : Fin r) ≠ 0 := fun h => by have := congrArg Fin.val h; simp at this
          refine ⟨⟨a + 1, by omega⟩, mem_univ _, ?_⟩
          rw [Si _ hx, mem_row]; simp only [Nat.add_sub_cancel]; omega
    have h' := card_le_card h
    rw [card_union_of_disjoint (by
      rw [disjoint_left]; intro x hx hy
      simp only [mem_filter, mem_univ, true_and, mem_compl, mem_inside] at hx hy; omega), card_seg' (by omega), card_outside hmn] at h'
    omega
  -- averages
  have cS : ∀ x, (S x).card = (S x \ inside n m).card + (S x ∩ inside n m).card := fun x => (card_sdiff_add_card_inter _ _).symm
  have A0 : avg n m (fun σ => 𝔼 B ∈ enl m d (σ • S 0), ind F B) = acc m d F (K + j) := by
    have h3 := cS 0
    rw [in0] at h3
    rw [enl_avg hmn (by omega) (by omega), in0, acc_eq hmn (by omega) (by omega) (by omega)]
  have Ai : ∀ x : Fin r, x ≠ 0 → avg n m (fun σ => 1 - 𝔼 B ∈ enl m d (σ • S x), ind F B) = 1 - acc m d F (K - l) := fun x hx => by
    have h3 := cS x; have h4 := outi x hx
    rw [ini x hx] at h3
    rw [avg_sub, avg_const, enl_avg hmn (by omega) (by rw [ini x hx]; omega), ini x hx, acc_eq hmn (by omega) (by omega) (by omega), ← hκ]
  obtain ⟨p, hp⟩ : ∃ p, p = acc m d F (K + j) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 1 - acc m d F (K - l) := ⟨_, rfl⟩
  have p0 : 0 ≤ p := hp ▸ acc_nonneg _ _
  have e0 : 0 ≤ e := he ▸ by linarith [acc_le_one (m := m) (d := d) F (K - l)]
  rw [← hp, ← he]
  rw [← hp] at A0; rw [← he] at Ai
  obtain ⟨φ, φ0, hφ⟩ := Hyp.root4 p0
  obtain ⟨ψ, ψ0, hψ⟩ : ∃ ψ, 0 ≤ ψ ∧ ψ ^ 2 = e := ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt e0⟩
  have pair : ∀ x : Fin r, x ≠ 0 → avg n m (fun σ => (𝔼 B ∈ enl m d (σ • S 0), ind F B) *
      (1 - 𝔼 B ∈ enl m d (σ • S x), ind F B)) ≤ 2 * φ ^ 3 * ψ := fun x hx => by
    have hdis : Disjoint (S 0) (S x) := by
      rw [S0, Si x hx]; exact row_disjoint (.inl (by omega)) (.inl (by omega))
    have o1 := outi x hx
    have h := pair_bound hdis (by have := c.m_ge; omega) c.N_ge (by rw [in0]; omega) (by omega)
      (by rw [ini x hx]; omega) (by omega) (fun X => 𝔼 B ∈ enl m d X, ind F B) (fun X => 1 - 𝔼 B ∈ enl m d X, ind F B)
      (fun X => ind_enl F) (fun X => by have := ind_enl (m := m) (d := d) (S := X) F; constructor <;> linarith)
    rw [A0, Ai x hx, ← hφ, ← hψ] at h
    exact le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (h.trans (le_of_eq (by ring)))
  have main : p ≤ r * (2 * φ ^ 3 * ψ) := by
    calc p = _ := A0.symm
      _ ≤ avg n m fun σ => ∑ x ∈ univ.erase (0 : Fin r), (𝔼 B ∈ enl m d (σ • S 0), ind F B) *
          (1 - 𝔼 B ∈ enl m d (σ • S x), ind F B) := avg_mono fun σ _ => rows_union c.feasible S cover σ
      _ = ∑ x ∈ univ.erase (0 : Fin r), avg n m fun σ => (𝔼 B ∈ enl m d (σ • S 0), ind F B) *
          (1 - 𝔼 B ∈ enl m d (σ • S x), ind F B) := avg_sum _ _
      _ ≤ (univ.erase (0 : Fin r)).card • (2 * φ ^ 3 * ψ) := sum_le_card_nsmul _ _ _ fun x hx => pair x (ne_of_mem_erase hx)
      _ ≤ _ := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
        gcongr; exact Nat.sub_le _ _
  have h5 : φ ≤ 2 * r * ψ := by
    rcases φ0.eq_or_lt with h | h
    · rw [← h]; positivity
    · rw [← hφ] at main
      have : φ ^ 3 * φ ≤ φ ^ 3 * (2 * r * ψ) := by linarith only [main]
      exact le_of_mul_le_mul_left this (by positivity)
  calc p = φ ^ 4 := hφ.symm
    _ ≤ (2 * r * ψ) ^ 4 := by gcongr
    _ = 16 * r ^ 4 * (ψ ^ 2) ^ 2 := by ring
    _ = _ := by rw [hψ]

end Cut
end Last
