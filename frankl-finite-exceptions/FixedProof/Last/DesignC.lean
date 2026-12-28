module

public import FixedProof.Last.DesignB

@[expose] public section

/-! Lemma 30, step (3): the mean of the positive part of the sum of the cutoffs of `r` rows with disjoint bases. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- `g` takes the first `K` inside and the first `f` outside positions to the bases of row `i` -/
structure Base (n m K f i : ℕ) (g : Equiv.Perm (Fin n)) : Prop where
  side : g ∈ sides n m
  inn : ∀ x, x.val < K ↔ i * K ≤ (g x).val ∧ (g x).val < (i + 1) * K
  out : ∀ x, (m ≤ x.val ∧ x.val < m + f) ↔ m + i * f ≤ (g x).val ∧ (g x).val < m + (i + 1) * f

/-- the cutoff as a sum over the offsets -/
theorem cutoff_eq (L : ℕ) (σ : Equiv.Perm (Fin n)) : (cutoff r m d K L F σ : ℝ) =
    -((r - 1 : ℕ) * L : ℝ) + ∑ j ∈ Ioc (-((r - 1 : ℕ) * L : ℤ)) L, ind F (chain m d σ (rank K j)) := by
  unfold cutoff ind; rw [sum_boole]; push_cast; ring

namespace Cut

/-- `E (Σ T_i)₊ ≤ C L² / P` -/
theorem rows_pos (c : Cut r n t u d m K h η F) {L : ℕ} (hL1 : 1 ≤ L) (hL : 100 * (r : ℝ) ^ 2 * L ≤ m)
    {g : ℕ → Equiv.Perm (Fin n)} (hg : ∀ i < r, Base n m K ((n - m) / r) i (g i)) :
    avg n m (fun σ => max (∑ i ∈ range r, (cutoff r m d K L F (σ * g i) : ℝ)) 0) ≤ 960 * r ^ 5 * L ^ 2 / √(m : ℝ) := by
  classical
  have hs := (c.small hL1 hL).1
  obtain ⟨s1, s2, s3, s4⟩ := hs
  have hr := c.hr; have r3 := c.r3; have m0 := c.m0'
  have hKd := c.hKd; have hm := c.hm; have hu := c.hu; have hmn := c.mn
  obtain ⟨b, hb⟩ : ∃ b, b = (r - 1) * L := ⟨_, rfl⟩
  have hbZ : ((r - 1 : ℕ) * L : ℤ) = b := by rw [hb]; push_cast; ring
  have hbR : ((r - 1 : ℕ) * L : ℝ) = b := by rw [hb]; push_cast; ring
  have hLb : L ≤ b := by rw [hb]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hbr : b ≤ r * L := by rw [hb]; exact Nat.mul_le_mul_right L (Nat.sub_le r 1)
  rw [← hb] at s2 s4
  have hfe : (n - m) / r ≤ d - K := Nat.div_le_of_le_mul (by rw [Nat.mul_sub]; omega)
  -- the paths of required sets
  have paths : ∀ i j, ∃ D : ℕ → Finset (Fin n), i < r → -(b : ℤ) < j → j ≤ L →
      (∀ k, SameRank m (g i • start n m d (rank K j)) (D k) ∧ req n m K (d - K) ((n - m) / r) L i j ((k : ℤ) - (r * b : ℕ)) ⊆ D k) ∧
      (g i • start n m d (rank K j) \ D 0).card ≤ 4 * (r * b) + 4 * b + r * (L + 1) ∧ ∀ k, (D k \ D (k + 1)).card ≤ 2 := fun i j => by
    by_cases hij : i < r ∧ -(b : ℤ) < j ∧ j ≤ L
    · obtain ⟨hi, h1, h2⟩ := hij
      obtain ⟨p1, p2, p3⟩ := c.share hL1 hL (by rw [hbZ]; exact h1) h2 (hg i hi).side
      have p4 := card_sdiff_add_card_inter (g i • start n m d (rank K j)) (inside n m)
      obtain ⟨D, d1, d2, d3⟩ := path (m := m) (g i • start n m d (rank K j))
        (fun k => req n m K (d - K) ((n - m) / r) L i j ((k : ℤ) - (r * b : ℕ))) (fun k => by
          have e1 := req_in_card (n := n) (m := m) (e := d - K) (f := (n - m) / r) (L := L) (i := i) (D := (k : ℤ) - (r * b : ℕ)) (by omega : -(K : ℤ) ≤ j)
          have e2 := req_out_card (n := n) (m := m) (K := K) (e := d - K) (f := (n - m) / r) (i := i) (D := (k : ℤ) - (r * b : ℕ)) h2 s3
          constructor <;> omega)
      refine ⟨D, fun _ _ _ => ⟨d1, d2.trans ?_, fun k => (d3 k).trans ?_⟩⟩
      · exact req_near (hg i hi).inn (hg i hi).out (by omega) hi hKd rfl hfe hLb s2 h1.le h2 s3 (by
          rw [abs_le]; constructor <;> omega)
      · have := req_step (n := n) (m := m) (K := K) (e := d - K) (f := (n - m) / r) (L := L) (i := i) (j := j) (D := (k : ℤ) - (r * b : ℕ))
        rwa [show (k : ℤ) - (r * b : ℕ) + 1 = (k + 1 : ℕ) - (r * b : ℕ) by push_cast; ring] at this
    · exact ⟨fun _ => ∅, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hij⟩
  choose D hD using paths
  let G : ℕ → ℤ → Equiv.Perm (Fin n) → Prop := fun i j σ => σ • g i • start n m d (rank K j) ∈ F ∧ ∀ k ≤ 2 * (r * b), σ • D i j k ∈ F
  let J := Ioc (-(b : ℤ)) L
  let T' : ℕ → Equiv.Perm (Fin n) → ℤ := fun i σ => -(b : ℤ) + (J.filter fun j => G i j σ).card
  -- the rows of the design
  have low : ∀ σ ∈ sides n m, ∑ i ∈ range r, T' i σ ≤ 0 := fun σ hσ => by
    by_contra hpos; push Not at hpos
    have cJ : ∀ i, (J.filter fun j => G i j σ).card ≤ L + b := fun i => by
      have := card_filter_le J fun j => G i j σ
      rw [Int.card_Ioc] at this; omega
    have ne : ∀ i < r, (J.filter fun j => G i j σ).Nonempty := fun i hi => by
      by_contra h; rw [not_nonempty_iff_eq_empty] at h
      have h1 : T' i σ = -(b : ℤ) := by simp only [T', h, card_empty]; simp
      have h2 : ∑ k ∈ (range r).erase i, T' k σ ≤ ∑ _k ∈ (range r).erase i, (L : ℤ) := sum_le_sum fun k _ => by
        have := cJ k; simp only [T']; omega
      rw [sum_const, card_erase_of_mem (mem_range.mpr hi), card_range, nsmul_eq_mul, hbZ] at h2
      rw [← add_sum_erase _ _ (mem_range.mpr hi), h1] at hpos; omega
    have mx : ∀ i, ∃ l : ℤ, i < r → l ∈ J ∧ G i l σ ∧ T' i σ ≤ l := fun i => by
      by_cases hi : i < r
      · refine ⟨(J.filter fun j => G i j σ).max' (ne i hi), fun _ => ?_⟩
        have h1 := max'_mem _ (ne i hi)
        set l := (J.filter fun j => G i j σ).max' (ne i hi)
        obtain ⟨h2, h3⟩ := mem_filter.mp h1
        refine ⟨h2, h3, ?_⟩
        have h4 : (J.filter fun j => G i j σ) ⊆ Ioc (-(b : ℤ)) l := fun j hj =>
          mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hj).1).1, le_max' _ _ hj⟩
        have h5 := card_le_card h4
        rw [Int.card_Ioc] at h5
        have := (mem_Ioc.mp h2).1
        simp only [T']; omega
      · exact ⟨0, fun h => absurd h hi⟩
    choose l hl using mx
    refine c.no_rows (c.small hL1 hL).1 hσ l (fun i hi => ?_) ?_ (fun i hi D₀ hD₀ => ?_)
    · rw [hbZ]; exact mem_Ioc.mp (hl i hi).1
    · have : ∑ i ∈ range r, T' i σ ≤ ∑ i ∈ range r, l i := sum_le_sum fun i hi => (hl i (mem_range.mp hi)).2.2
      omega
    · rw [← hb] at hD₀
      obtain ⟨j1, j2⟩ := mem_Ioc.mp (hl i hi).1
      obtain ⟨p1, p2, _⟩ := c.share hL1 hL (by rw [hbZ]; exact j1) j2 (hg i hi).side
      obtain ⟨q1, q2⟩ := abs_le.mp hD₀
      obtain ⟨sr, rq⟩ := (hD i (l i) hi j1 j2).1 (D₀ + (r * b : ℕ)).toNat
      rw [show (((D₀ + (r * b : ℕ)).toNat : ℕ) : ℤ) - (r * b : ℕ) = D₀ by omega] at rq
      exact ⟨_, by rw [← sr.card]; exact p1, by rw [← sr.1]; exact p2, rq, (hl i hi).2.1.2 _ (by omega)⟩
  -- each row loses little
  have loss : ∀ i ∈ range r, ∀ j ∈ J, avg n m (fun σ => ind F (chain m d (σ * g i) (rank K j)) - if G i j σ then 1 else 0) ≤
      960 * r ^ 3 * L / √(m : ℝ) := fun i hi j hj => by
    have hi := mem_range.mp hi
    obtain ⟨j1, j2⟩ := mem_Ioc.mp hj
    obtain ⟨_, _, p3⟩ := c.share hL1 hL (by rw [hbZ]; exact j1) j2 (hg i hi).side
    obtain ⟨h1, h2, h3⟩ := hD i j hi j1 j2
    have h4 := path_bound c.shifted p3 (D := D i j) (fun k => (h1 k).1) (2 * (r * b)) _ 2 h2 h3
    have e : ∀ σ, chain m d (σ * g i) (rank K j) = σ • g i • start n m d (rank K j) := fun σ => by rw [chain_eq, mul_smul]
    simp only [e]
    refine h4.trans ?_
    have n1 : 4 * (r * b) + 4 * b + r * (L + 1) + 2 * (r * b) * 2 ≤ 10 * (r ^ 2 * L) := by
      have x1 : r * b ≤ r ^ 2 * L := by rw [sq, mul_assoc]; exact Nat.mul_le_mul_left r hbr
      have x2 : 3 * (r * L) ≤ r ^ 2 * L := by rw [sq, mul_assoc]; exact Nat.mul_le_mul_right _ hr
      have x3 : r * (L + 1) ≤ 2 * (r * L) := by nlinarith
      omega
    have P0 := c.P0
    have q : 6 / √(1 / (128 * (r : ℝ)) * (m / 2)) ≤ 96 * r / √(m : ℝ) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) P0]
      have : √(m : ℝ) = √(256 * r) * √(1 / (128 * (r : ℝ)) * (m / 2)) := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp; norm_num
      rw [this]
      have : √(256 * (r : ℝ)) ≤ 16 * r := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      have s0 := Real.sqrt_nonneg (1 / (128 * (r : ℝ)) * (m / 2))
      nlinarith
    calc _ ≤ ((10 * (r ^ 2 * L) : ℕ) : ℝ) * (96 * r / √(m : ℝ)) := by gcongr
      _ = _ := by push_cast; ring
  have pt : ∀ σ ∈ sides n m, max (∑ i ∈ range r, (cutoff r m d K L F (σ * g i) : ℝ)) 0 ≤
      ∑ i ∈ range r, ∑ j ∈ J, (ind F (chain m d (σ * g i) (rank K j)) - if G i j σ then 1 else 0) := fun σ hσ => by
    have e1 : ∀ i ∈ range r, ∑ j ∈ J, (ind F (chain m d (σ * g i) (rank K j)) - if G i j σ then 1 else 0) =
        (cutoff r m d K L F (σ * g i) : ℝ) - T' i σ := fun i _ => by
      rw [cutoff_eq, sum_sub_distrib, sum_boole, hbR, hbZ]; simp only [T', J]; push_cast; ring
    rw [sum_congr rfl e1, sum_sub_distrib]
    have h1 : ((∑ i ∈ range r, T' i σ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast low σ hσ
    push_cast at h1
    refine max_le (by linarith) ?_
    rw [← sum_sub_distrib]
    refine sum_nonneg fun i hi => ?_
    rw [← e1 i hi]
    refine sum_nonneg fun j _ => ?_
    split
    · next h =>
      have : ind F (chain m d (σ * g i) (rank K j)) = 1 := ite_eq_left (by rw [chain_eq, mul_smul]; exact h.1)
      rw [this, sub_self]
    · rw [sub_zero]; exact ind_nonneg _ _
  refine (avg_mono pt).trans ?_
  simp only [avg_sum]
  refine (sum_le_sum fun i hi => sum_le_sum fun j hj => loss i hi j hj).trans ?_
  have P0 := c.P0
  have cJ : J.card = L + b := by simp only [J]; rw [Int.card_Ioc]; omega
  rw [sum_const, sum_const, card_range, cJ, nsmul_eq_mul, nsmul_eq_mul]
  have x : ((L + b : ℕ) : ℝ) ≤ r * L := by
    have : L + b = r * L := by rw [hb, show L + (r - 1) * L = (1 + (r - 1)) * L by ring]; congr 1; omega
    rw [this]; push_cast; exact le_rfl
  calc _ ≤ (r : ℝ) * (r * L * (960 * r ^ 3 * L / √(m : ℝ))) := by gcongr
    _ = _ := by ring

end Cut
end Last
