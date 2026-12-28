module

public import FixedProof.Last.Sums
public import FixedProof.Last.CrossAvg

@[expose] public section

/-! A member of `F` below the cut that is evenly spread, and the crossing bound for members above the cut: this gives (8.2). -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- the number of labels of `X` among the last `y` labels of `[m]` -/
def inT (m : ℕ) (X : Finset (Fin n)) (y : ℕ) : ℕ := ((X ∩ inside n m).filter fun x => m - 1 - x.val < y).card
/-- the number of labels of `X` among the first `y` labels outside `[m]` -/
def outT (m : ℕ) (X : Finset (Fin n)) (y : ℕ) : ℕ := ((X ∩ (inside n m)ᶜ).filter fun x => x.val - m < y).card

theorem cut_in {X : Finset (Fin n)} {y : ℕ} (hy : y < m) :
    (X ∩ inside n (m - y)).card + inT m X y = (X ∩ inside n m).card := by
  unfold inT
  rw [← card_filter_add_card_filter_not (s := X ∩ inside n m) (fun x => m - 1 - x.val < y), add_comm]
  congr 2; ext x; by_cases hx : x ∈ X <;> simp only [mem_inter, mem_filter, mem_inside, hx, true_and, false_and]; omega

theorem cut_out {X : Finset (Fin n)} {y : ℕ} : (X ∩ inside n (m + y)).card = (X ∩ inside n m).card + outT m X y := by
  unfold outT
  rw [← card_union_of_disjoint (by rw [disjoint_left]; intro x h1 h2; simp only [mem_filter, mem_inter, mem_compl] at h1 h2; tauto)]
  congr 1; ext x; simp only [mem_inter, mem_union, mem_filter, mem_inside, mem_compl]
  by_cases hx : x ∈ X <;> simp only [hx, true_and, false_and, or_false]; omega

/-- evenly spread sets -/
def Spread (n m : ℕ) (a b ε D : ℝ) (X : Finset (Fin n)) : Prop :=
  (∀ y < m, (inT m X y : ℝ) ≤ (a + ε) * y + D) ∧ ∀ y < n - m, (b - ε) * y - D ≤ (outT m X y : ℝ)

theorem split3 (p q r : Prop) {_ : Decidable p} {_ : Decidable q} {_ : Decidable r} {_ : Decidable (p ∧ q ∧ r)} : (if p then (1 : ℝ) else 0) ≤
    ((if q then 0 else 1) + (if r then 0 else 1)) + if p ∧ q ∧ r then 1 else 0 := by
  by_cases p <;> by_cases q <;> by_cases r <;> simp [*]

/-- a uniform set of rank at most `K` is evenly spread with probability at least `1 - 2 exp (-8 θ ε D)` -/
theorem spread_avg {A : Finset (Fin n)} {ε D θ : ℝ} (hm0 : 0 < m) (hN0 : 0 < n - m)
    (h1 : (A ∩ inside n m).card ≤ K) (h2 : d - K ≤ (A ∩ (inside n m)ᶜ).card)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hD : 0 ≤ D) (hθ : 0 ≤ θ) (hθ1 : θ * (1 + 6 / (ε * m)) ≤ 1)
    (hθ2 : θ * (1 + 6 / (ε * (n - m : ℕ))) ≤ 1) (hK : K ≤ d) :
    avg n m (fun σ => ind F (σ • A)) ≤ 2 * Real.exp (-(8 * θ * ε * D)) +
      avg n m (fun σ => by classical exact if σ • A ∈ F ∧ Spread n m (K / m) ((d - K) / (n - m : ℕ)) ε D (σ • A) then 1 else 0) := by
  classical
  have hmn : m ≤ n := by omega
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm0
  have N0 : (0 : ℝ) < (n - m : ℕ) := by exact_mod_cast hN0
  have a1 := crossing_avg (n := n) (m := m) (.inl rfl) (inside_code hmn).1 hm0 (inside_code hmn).2 A (.inl rfl) hD hε hε1 hθ hθ1
    (fun σ => if ∀ y < m, (inT m (σ • A) y : ℝ) ≤ (K / m + ε) * y + D then 0 else 1) (fun σ _ => by split <;> norm_num) (fun σ _ H => by
      rw [ite_eq_left]
      intro y hy
      have h3 := H y hy
      rw [one_mul] at h3
      have h4 : ((A ∩ inside n m).card : ℝ) / m ≤ K / m := by gcongr
      have h5 : ((A ∩ inside n m).card : ℝ) / m * y ≤ K / m * y := by gcongr
      have h6 : 0 ≤ D * (y / m) := by positivity
      change (inT m (σ • A) y : ℝ) - _ < _ at h3
      linarith)
  have a2 := crossing_avg (n := n) (m := m) (.inr rfl) (outside_code hmn).1 hN0 (outside_code hmn).2 A (.inr rfl) hD hε hε1 hθ hθ2
    (fun σ => if ∀ y < n - m, ((d - K) / (n - m : ℕ) - ε) * y - D ≤ (outT m (σ • A) y : ℝ) then 0 else 1)
    (fun σ _ => by split <;> norm_num) (fun σ _ H => by
      rw [ite_eq_left]
      intro y hy
      have h3 := H y hy
      have hc : (d : ℝ) - K ≤ (A ∩ (inside n m)ᶜ).card := by rw [← Nat.cast_sub hK]; exact_mod_cast h2
      have h4 : ((d : ℝ) - K) / (n - m : ℕ) * y ≤ ((A ∩ (inside n m)ᶜ).card : ℝ) / (n - m : ℕ) * y := by gcongr
      have h6 : 0 ≤ D * (y / (n - m : ℕ)) := by positivity
      change -1 * ((outT m (σ • A) y : ℝ) - _) < _ at h3
      linarith)
  rw [two_mul]
  refine le_trans ?_ (add_le_add (add_le_add a1 a2) le_rfl)
  rw [← avg_add, ← avg_add]
  refine avg_mono fun σ _ => ?_
  unfold ind Spread
  exact split3 _ _ _

namespace Cut
variable (c : Cut r n t u d m K h η F)
include c

/-- an evenly spread member of rank `K - l` -/
theorem partner {l : ℕ} (hl : l ≤ K) {ε D θ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hD : 0 ≤ D) (hθ : 0 ≤ θ)
    (hθ1 : θ * (1 + 6 / (ε * m)) ≤ 1) (hθ2 : θ * (1 + 6 / (ε * (n - m : ℕ))) ≤ 1)
    (hp : 2 * Real.exp (-(8 * θ * ε * D)) < acc m d F (K - l)) (hdl : d - K + l ≤ n - m) :
    ∃ G ∈ F, (G ∩ inside n m).card = K - l ∧ Spread n m (K / m) ((d - K) / (n - m : ℕ)) ε D G := by
  classical
  have hmn := c.mn
  have hKd := c.hKd
  have hKm : K ≤ m := by have := c.hm; have := c.hr; nlinarith
  have hS := start_mem_slice (n := n) (m := m) (d := d) (a := K - l) hmn (by omega) (by omega) (by omega)
  obtain ⟨s1, s2⟩ := mem_slice.mp hS
  have s3 := card_sdiff_inside hS
  have h1 := spread_avg (F := F) (K := K) (d := d) (A := start n m d (K - l)) c.m0 c.N0 (by omega)
    (by rw [← sdiff_eq_inter_compl, s3]; omega) hε hε1 hD hθ hθ1 hθ2 hKd
  by_contra hc; push Not at hc
  have h2 : avg n m (fun σ => if σ • start n m d (K - l) ∈ F ∧
      Spread n m (K / m) ((d - K) / (n - m : ℕ)) ε D (σ • start n m d (K - l)) then (1 : ℝ) else 0) = 0 := by
    refine (avg_congr fun σ hσ => ite_eq_right ?_).trans (avg_const 0)
    rintro ⟨g1, g2⟩
    exact hc _ g1 (by rw [smul_inter_inside hσ, card_smul', s2]) g2
  have h3 : avg n m (fun σ => ind F (σ • start n m d (K - l))) = acc m d F (K - l) := (acc_avg F _).symm
  rw [h3] at h1
  have h4 := h1.trans_eq (congrArg _ h2)
  linarith

/-- a member above the cut crosses -/
theorem cross {A G : Finset (Fin n)} (hA : A ∈ F) (hG : G ∈ F) {j l : ℕ} (hj : (A ∩ inside n m).card = K + j) (hl : l ≤ K)
    (hGl : (G ∩ inside n m).card = K - l) {ε D α a : ℝ} (hs : Spread n m (K / m) ((d - K) / (n - m : ℕ)) ε D G)
    (ha : a = j - (r - 1) * l - (r - 1) * D) (h1 : α ≤ t / m - (r - 1) * ε - (r - 1) * (l + D) / m)
    (h2 : α ≤ (t + u) / (n - m : ℕ) - (r - 1) * ε - (r - 1) * (l + D) / (n - m : ℕ)) :
    (∃ y < m, a * (1 - y / m) + α * y ≤ (inT m A y : ℝ) - (K + j) / m * y) ∨
    ∃ y < n - m, a * (1 - y / (n - m : ℕ)) + α * y ≤ -1 * ((outT m A y : ℝ) - (d - K - j) / (n - m : ℕ) * y) := by
  have r3 := c.r3
  have m0 := c.m0'
  have N0 : (0 : ℝ) < (n - m : ℕ) := by exact_mod_cast c.N0
  have hr := c.hr
  have : NeZero r := ⟨by omega⟩
  have hmn := c.mn
  have hmr := c.hmr
  have hur := c.hur
  have hNc := c.N_cast
  obtain ⟨x, hx, hc⟩ := common_cut' c.sized c.shifted c.feasible c.ht (by have := c.hm; omega) (by have := c.hu; omega)
    (fun i => if i = 0 then A else G) (fun i => by split <;> assumption)
  have hsum : ∑ i : Fin r, ((if i = 0 then A else G) ∩ inside n x).card = (A ∩ inside n x).card + (r - 1) * (G ∩ inside n x).card := by
    rw [← add_sum_erase _ _ (mem_univ 0)]
    simp only [ite_true]
    rw [sum_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi)], sum_const, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [hsum] at hc
  have hc' : ((A ∩ inside n x).card : ℝ) + (r - 1) * (G ∩ inside n x).card + t ≤ x := by
    have : (((A ∩ inside n x).card + (r - 1) * (G ∩ inside n x).card + t : ℕ) : ℝ) ≤ x := by exact_mod_cast hc
    push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at this; exact this
  have hGl' : ((G ∩ inside n m).card : ℝ) = K - l := by rw [hGl, Nat.cast_sub hl]
  have hj' : ((A ∩ inside n m).card : ℝ) = K + j := by rw [hj]; push_cast; ring
  rcases lt_or_ge x m with hxm | hxm
  · left
    obtain ⟨y, rfl⟩ : ∃ y, x = m - y := ⟨m - x, by omega⟩
    have hx0 : 0 < m - y := by have := c.ht; omega
    refine ⟨y, by omega, ?_⟩
    have e1 := cut_in (n := n) (X := A) (y := y) (m := m) (by omega)
    have e2 := cut_in (n := n) (X := G) (y := y) (m := m) (by omega)
    have e1' : ((A ∩ inside n (m - y)).card : ℝ) = K + j - inT m A y := by rw [← hj', ← e1]; push_cast; ring
    have e2' : ((G ∩ inside n (m - y)).card : ℝ) = K - l - inT m G y := by rw [← hGl', ← e2]; push_cast; ring
    rw [e1', e2', Nat.cast_sub (by omega)] at hc'
    have g := mul_le_mul_of_nonneg_left (hs.1 y (by omega)) (by linarith : (0 : ℝ) ≤ r - 1)
    have h3 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg y : (0 : ℝ) ≤ y)
    have key : a * (1 - y / m) + (t / m - (r - 1) * ε - (r - 1) * (l + D) / m) * y =
        j - (r - 1) * l + y - (r - 1) * ((K / m + ε) * y + D) - (K + j) / m * y := by
      rw [ha]; field_simp; rw [hmr]; ring
    linarith
  · right
    obtain ⟨y, rfl⟩ : ∃ y, x = m + y := ⟨x - m, by omega⟩
    refine ⟨y, by omega, ?_⟩
    rw [cut_out, cut_out] at hc'
    push_cast at hc'
    rw [hGl', hj'] at hc'
    have g := mul_le_mul_of_nonneg_left (hs.2 y (by omega)) (by linarith : (0 : ℝ) ≤ r - 1)
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg y : (0 : ℝ) ≤ y)
    have hN : ((n - m : ℕ) : ℝ) = r * (d - K) - t - u := by rw [hNc]; linarith
    have key : a * (1 - y / (n - m : ℕ)) + ((t + u) / (n - m : ℕ) - (r - 1) * ε - (r - 1) * (l + D) / (n - m : ℕ)) * y =
        j - (r - 1) * l - y + (r - 1) * (((d - K) / (n - m : ℕ) - ε) * y - D) + (d - K - j) / (n - m : ℕ) * y := by
      rw [ha]; field_simp; rw [hN]; ring
    linarith

/-- the crossing bound for `p_j` -/
theorem cross_acc {G : Finset (Fin n)} (hG : G ∈ F) {j l : ℕ} (hjd : K + j ≤ d) (hjm : K + j ≤ m) (hl : l ≤ K)
    (hGl : (G ∩ inside n m).card = K - l) {ε D α a θ : ℝ} (hs : Spread n m (K / m) ((d - K) / (n - m : ℕ)) ε D G)
    (ha : a = j - (r - 1) * l - (r - 1) * D) (h1 : α ≤ t / m - (r - 1) * ε - (r - 1) * (l + D) / m)
    (h2 : α ≤ (t + u) / (n - m : ℕ) - (r - 1) * ε - (r - 1) * (l + D) / (n - m : ℕ))
    (ha0 : 0 ≤ a) (hα : 0 < α) (hα1 : α ≤ 1) (hθ : 0 ≤ θ) (hθ1 : θ * (1 + 6 / (α * m)) ≤ 1)
    (hθ2 : θ * (1 + 6 / (α * (n - m : ℕ))) ≤ 1) :
    acc m d F (K + j) ≤ 2 * Real.exp (-(8 * θ * α * a)) := by
  classical
  have hmn := c.mn
  have hdm := c.hdm
  have hKd := c.hKd
  have hS := start_mem_slice (n := n) (m := m) (d := d) (a := K + j) hmn hjm hjd (by omega)
  obtain ⟨s1, s2⟩ := mem_slice.mp hS
  have s3 := card_sdiff_inside hS
  rw [sdiff_eq_inter_compl] at s3
  have s3' : (((start n m d (K + j)) ∩ (inside n m)ᶜ).card : ℝ) = d - K - j := by
    rw [s3, Nat.cast_sub hjd]; push_cast; ring
  have s2' : (((start n m d (K + j)) ∩ inside n m).card : ℝ) = K + j := by rw [s2]; push_cast; ring
  set A := start n m d (K + j)
  have a1 := crossing_avg (n := n) (m := m) (.inl rfl) (inside_code hmn).1 c.m0 (inside_code hmn).2 A (.inl rfl) ha0 hα hα1 hθ hθ1
    (fun σ => if ∃ y < m, a * (1 - y / m) + α * y ≤ (inT m (σ • A) y : ℝ) - (K + j) / m * y then 1 else 0)
    (fun σ _ => by split <;> norm_num) (fun σ _ H => by
      rw [ite_eq_right]
      rintro ⟨y, hy, h3⟩
      have h4 := H y hy
      rw [s2', one_mul] at h4
      exact absurd h4 (not_lt.mpr h3))
  have a2 := crossing_avg (n := n) (m := m) (.inr rfl) (outside_code hmn).1 c.N0 (outside_code hmn).2 A (.inr rfl) ha0 hα hα1 hθ hθ2
    (fun σ => if ∃ y < n - m, a * (1 - y / (n - m : ℕ)) + α * y ≤
      -1 * ((outT m (σ • A) y : ℝ) - (d - K - j) / (n - m : ℕ) * y) then 1 else 0)
    (fun σ _ => by split <;> norm_num) (fun σ _ H => by
      rw [ite_eq_right]
      rintro ⟨y, hy, h3⟩
      have h4 := H y hy
      rw [s3'] at h4
      exact absurd h4 (not_lt.mpr h3))
  rw [acc_avg, two_mul]
  refine le_trans ?_ (add_le_add a1 a2)
  rw [← avg_add]
  refine avg_mono fun σ hσ => ?_
  unfold ind
  rw [chain_eq]
  by_cases hF : σ • start n m d (K + j) ∈ F
  · rw [ite_eq_left hF]
    rcases c.cross hF hG (by rw [smul_inter_inside hσ, card_smul', s2]) hl hGl hs ha h1 h2 with h | h
    · rw [ite_eq_left h]; split <;> norm_num
    · rw [ite_eq_left h]; split <;> norm_num
  · rw [ite_eq_right hF]; split <;> split <;> norm_num

end Cut
end Last
