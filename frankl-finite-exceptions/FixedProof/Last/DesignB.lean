module

public import FixedProof.Last.Design
public import Joined.Last.Pair
public import FixedProof.Last.WeightC

@[expose] public section

/-! Lemma 30, step (3): `E (Σ T_i)₊ ≤ C L² / P` for `r` rows with disjoint bases. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- lowering the offset of a position set that contains the required set -/
theorem lower_set {e f L i : ℕ} {l l' D : ℤ} {P : Finset (Fin n)} (hP : P.card = d) (hPK : ((P ∩ inside n m).card : ℤ) = K + l)
    (hreq : req n m K e f L i l D ⊆ P) (hl : l' ≤ l) (hK : -(K : ℤ) ≤ l') (he : e = d - K) (hKd : K ≤ d) (hmn : m ≤ n) (heN : (e : ℤ) - l' ≤ n - m)  :
    ∃ P' : Finset (Fin n), P'.card = d ∧ P' ∩ inside n m ⊆ P ∧ P \ inside n m ⊆ P' ∧ req n m K e f L i l' D ⊆ P' := by
  classical
  have ek : (e : ℤ) = d - K := by omega
  have hout : ((P \ inside n m).card : ℤ) = e - l := by
    have := card_sdiff_add_card_inter P (inside n m); omega
  have i1 : req n m K e f L i l' D ∩ inside n m ⊆ P ∩ inside n m := fun x hx => by
    have h1 := req_in.mp hx
    refine mem_inter.mpr ⟨hreq (mem_inter.mp (req_in.mpr ⟨h1.1, h1.2.1, by omega⟩)).1, (mem_inter.mp hx).2⟩
  obtain ⟨A, a1, a2, a3⟩ := exists_subsuperset_card_eq (n := (K + l').toNat) i1 (by have := req_in_card (n := n) (m := m) (e := e) (f := f) (L := L) (i := i) (D := D) hK; omega) (by omega)
  have o1 : P \ inside n m ∪ req n m K e f L i l' D \ inside n m ⊆ (inside n m)ᶜ := fun x hx => by
    simp only [mem_union, mem_sdiff] at hx; rw [mem_compl]; tauto
  have o2 : ((req n m K e f L i l' D \ inside n m) \ (P \ inside n m)).card ≤ (l - l').toNat := by
    have := card_int (i * e - D + (e - l)) (i * e - D + (e - l')) m ((req n m K e f L i l' D \ inside n m) \ (P \ inside n m)) fun x hx => by
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
      obtain ⟨h3, h4⟩ := req_out.mp h1
      have h5 : ¬ outReq e f L i l D ((x.val : ℤ) - m) := fun h => h2 (by
        have := (req_out (K := K)).mpr ⟨h3, h⟩; exact mem_sdiff.mpr ⟨hreq (mem_sdiff.mp this).1, (mem_sdiff.mp this).2⟩)
      unfold outReq at h4 h5
      by_cases h : f + 1 + L ≤ e
      · rw [ite_eq_left h] at h4 h5; exact absurd h4 h5
      · rw [ite_eq_right h] at h4 h5; omega
    omega
  have o3 : (P \ inside n m ∪ req n m K e f L i l' D \ inside n m).card ≤ (e - l').toNat := by
    rw [union_comm, ← card_sdiff_add_card]; omega
  obtain ⟨B, b1, b2, b3⟩ := exists_subsuperset_card_eq o1 o3 (by rw [card_outside hmn]; omega)
  have aI : ∀ x ∈ A, x ∈ P ∧ x ∈ inside n m := fun x hx => mem_inter.mp (a2 hx)
  have bI : ∀ x ∈ B, x ∉ inside n m := fun x hx => mem_compl.mp (b2 hx)
  refine ⟨A ∪ B, ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint (disjoint_left.mpr fun x h1 h2 => bI x h2 (aI x h1).2), a3, b3]; omega
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_inter.mp hx
    rcases mem_union.mp h1 with h | h
    · exact (aI x h).1
    · exact absurd h2 (bI x h)
  · exact fun x hx => mem_union_right _ (b1 (mem_union_left _ hx))
  · intro x hx
    by_cases h : x ∈ inside n m
    · exact mem_union_left _ (a1 (mem_inter.mpr ⟨hx, h⟩))
    · exact mem_union_right _ (b1 (mem_union_right _ (mem_sdiff.mpr ⟨hx, h⟩)))

namespace Cut

/-- the sizes used in the design -/
structure Small (r n m d K L : ℕ) : Prop where
  L1 : 1 ≤ L
  bK : (r - 1) * L ≤ K
  Le : L ≤ d - K
  eN : d - K + (r - 1) * L ≤ n - m

/-- rows whose offsets add up to one or more are not all accepted -/
theorem no_rows (c : Cut r n t u d m K h η F) {L : ℕ} (s : Small r n m d K L) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ sides n m)
    (l : ℕ → ℤ) (hl : ∀ i < r, -((r - 1 : ℕ) * L : ℤ) < l i ∧ l i ≤ L) (hsum : 1 ≤ ∑ i ∈ range r, l i)
    (hacc : ∀ i < r, ∀ D : ℤ, |D| ≤ (r * ((r - 1) * L) : ℕ) → ∃ P : Finset (Fin n), P.card = d ∧ ((P ∩ inside n m).card : ℤ) = K + l i ∧
      req n m K (d - K) ((n - m) / r) L i (l i) D ⊆ P ∧ σ • P ∈ F) : False := by
  classical
  have hr := c.hr; have hm := c.hm; have hu := c.hu; have ht := c.ht; have hKd := c.hKd; have hmn := c.mn
  obtain ⟨s1, s2, s3, s4⟩ := s
  obtain ⟨b, hb⟩ : ∃ b, b = (r - 1) * L := ⟨_, rfl⟩
  have hbZ : ((r - 1 : ℕ) * L : ℤ) = b := by rw [hb]; push_cast; ring
  have b1 : L ≤ b := by rw [hb]; exact Nat.le_mul_of_pos_left _ (by omega)
  rw [← hb] at s2 s4 hacc; rw [hbZ] at hl
  -- lower the offsets
  obtain ⟨l₁, h1, h2⟩ := reduce (ι := Fin r) (fun _ => -(b : ℤ) + 1) (by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; nlinarith) (∑ i ∈ range r, l i - 1).toNat (fun i => l i.val)
    (fun i => by have := (hl i.val i.2).1; omega) (by rw [← Finset.sum_range]; omega)
  obtain ⟨l', hl'⟩ : ∃ l' : ℕ → ℤ, l' = fun i => if h : i < r then l₁ ⟨i, h⟩ else 0 := ⟨_, rfl⟩
  have e1 : ∀ i (h : i < r), l' i = l₁ ⟨i, h⟩ := fun i h => by rw [hl']; exact dite_eq_left h
  have sum1 : ∑ i ∈ range r, l' i = 1 := by
    rw [Finset.sum_range, ← h2]; exact sum_congr rfl fun i _ => e1 i.val i.2
  have bd : ∀ i < r, -(b : ℤ) + 1 ≤ l' i ∧ l' i ≤ l i := fun i h => by rw [e1 i h]; exact h1 ⟨i, h⟩
  have hD : ∀ i < r, |∑ k ∈ range i, l' k| ≤ (r * b : ℕ) := fun i hi => by
    calc _ ≤ ∑ k ∈ range i, |l' k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ range i, (b : ℤ) := sum_le_sum fun k hk => by
          have hk' : k < r := (mem_range.mp hk).trans hi
          have := bd k hk'; have := hl k hk'; rw [abs_le]; omega
      _ ≤ _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; gcongr
  -- the rows
  have rows : ∀ i : Fin r, ∃ P' : Finset (Fin n), σ • P' ∈ F ∧ req n m K (d - K) ((n - m) / r) L i (l' i) (∑ k ∈ range i, l' k) ⊆ P' := fun i => by
    obtain ⟨P, p1, p2, p3, p4⟩ := hacc i i.2 _ (hD i i.2)
    have b2 := bd i i.2
    obtain ⟨P', q1, q2, q3, q4⟩ := lower_set p1 p2 p3 b2.2 (by omega) rfl hKd hmn (by omega)
    refine ⟨P', ?_, q4⟩
    refine down_mem (m := m) c.shifted _ (σ • P) (σ • P') rfl p4 (by rw [card_smul', card_smul', p1, q1]) ?_ ?_
    · rw [smul_inter_inside hσ]; exact smul_finset_subset_smul_finset q2
    · rw [smul_sdiff_inside hσ]; exact smul_finset_subset_smul_finset q3
  choose P' q1 q2 using rows
  have fe := c.feasible (fun i => σ • P' i) q1
  have hbi : univ.biUnion (fun i => σ • P' i) = σ • univ.biUnion P' := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, mem_smul_iff]
  rw [hbi, card_smul'] at fe
  have cov : (univ.filter fun x : Fin n => 0 ≤ x.val ∧ x.val < r * K + 1) ∪ (univ.filter fun x : Fin n => m ≤ x.val ∧ x.val < n) ⊆ univ.biUnion P' := fun x hx => by
    have hx' : x.val < r * K + 1 ∨ m ≤ x.val := by
      simp only [mem_union, mem_filter, mem_univ, true_and] at hx; omega
    obtain ⟨i, hi, hxi⟩ := cover (r := r) (t := t) (u := u) (f := (n - m) / r) (L := L) (e := d - K) hm ht (by
      have := Nat.lt_div_mul_add (a := n - m) (b := r) (by omega); rw [mul_comm r]; exact this) hmn (by
      rw [Nat.mul_sub]; omega) l' sum1 hx'
    exact mem_biUnion.mpr ⟨⟨i, hi⟩, mem_univ _, q2 ⟨i, hi⟩ hxi⟩
  have c1 := card_le_card cov
  rw [card_union_of_disjoint (disjoint_left.mpr fun x h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega), card_seg' (by omega), card_seg' le_rfl] at c1
  omega

/-- sizes for `L ≤ m / (100 r²)` -/
theorem small (c : Cut r n t u d m K h η F) {L : ℕ} (hL1 : 1 ≤ L) (hL : 100 * (r : ℝ) ^ 2 * L ≤ m) :
    Small r n m d K L ∧ (((r - 1) * L : ℕ) : ℝ) ≤ m / (100 * r) ∧ (d : ℝ) - K ≤ 0.4 * (n - m) := by
  have r3 := c.r3; have m0 := c.m0'; have N0 := c.N0'
  have b1 : (((r - 1) * L : ℕ) : ℝ) ≤ m / (100 * r) := by
    have : (((r - 1) * L : ℕ) : ℝ) ≤ r * L := by exact_mod_cast Nat.mul_le_mul_right L (Nat.sub_le r 1)
    refine this.trans ?_
    rw [le_div_iff₀ (by positivity)]; linarith [(by ring : (r : ℝ) * L * (100 * r) = 100 * r ^ 2 * L)]
  have K1 := c.K_ge
  have hdK : ((d - K : ℕ) : ℝ) = d - K := Nat.cast_sub c.hKd
  have hNc := c.N_cast
  have e1 := c.dKr
  have tu := c.tu_le
  have hN := c.hN; have η1 := c.η1; have hh := c.hhη; have h0 := c.hh
  have x1 : (m : ℝ) / (100 * r) ≤ m / (32 * r) := by gcongr; norm_num
  have x2 : (m : ℝ) / (100 * r) ≤ m / 300 := by gcongr; linarith
  have x3 : ((n : ℝ) - m) / r ≤ (n - m) / 3 := by gcongr
  have x4 : ((t : ℝ) + u) / r ≤ 0.01 * (n - m) := by
    rw [div_le_iff₀ (by positivity)]
    refine tu.trans ?_
    have : (1 + η) * h ≤ 0.01 := by nlinarith
    calc (1 + η) * (r * h) * ((n : ℝ) - m) = ((1 + η) * h) * (r * (n - m)) := by ring
      _ ≤ 0.01 * (r * (n - m)) := by gcongr
      _ = _ := by ring
  have x5 : (0 : ℝ) ≤ (t + u) / r := by positivity
  have x6 : (m : ℝ) / (100 * r) ≤ (n - m) / r := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (m : ℝ) ≤ 100 * (n - m) := by nlinarith
    nlinarith
  have x7 : (m : ℝ) ≤ 1.1 * (n - m) := by nlinarith
  refine ⟨⟨hL1, ?_, ?_, ?_⟩, b1, by linarith⟩
  · have : (((r - 1) * L : ℕ) : ℝ) ≤ K := by linarith
    exact_mod_cast this
  · have : (L : ℝ) ≤ (((r - 1) * L : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left _ (by have := c.hr; omega)
    have : (L : ℝ) ≤ (d - K : ℕ) := by rw [hdK]; linarith
    exact_mod_cast this
  · have : ((d - K + (r - 1) * L : ℕ) : ℝ) ≤ (n - m : ℕ) := by rw [Nat.cast_add, hdK, hNc]; linarith
    exact_mod_cast this

/-- Lemma 25 applies to the sets of the chain near the cut -/
theorem share (c : Cut r n t u d m K h η F) {L : ℕ} (hL1 : 1 ≤ L) (hL : 100 * (r : ℝ) ^ 2 * L ≤ m) {j : ℤ}
    (hj1 : -((r - 1 : ℕ) * L : ℤ) < j) (hj2 : j ≤ L) {g : Equiv.Perm (Fin n)} (hg : g ∈ sides n m) :
    (g • start n m d (rank K j)).card = d ∧ ((g • start n m d (rank K j) ∩ inside n m).card : ℤ) = K + j ∧
      Share n m (g • start n m d (rank K j)) (1 / (128 * r)) (m / 2) := by
  obtain ⟨⟨s1, s2, s3, s4⟩, b1, b2⟩ := c.small hL1 hL
  have r3 := c.r3; have m0 := c.m0'; have N0 := c.N0'
  have hKd := c.hKd; have hmn := c.mn
  have hrk : (rank K j : ℤ) = K + j := by unfold rank; omega
  have hLb : L ≤ (r - 1) * L := Nat.le_mul_of_pos_left _ (by have := c.hr; omega)
  have hbZ : ((r - 1 : ℕ) * L : ℤ) = ((r - 1) * L : ℕ) := by push_cast; ring
  rw [hbZ] at hj1
  have K1 := c.K_ge
  have Km : (K : ℝ) ≤ m / 3 := by
    have := c.Kr
    have x : (m : ℝ) / r ≤ m / 3 := by gcongr
    have : (0 : ℝ) ≤ t / r := by positivity
    linarith
  have bR : (((r - 1) * L : ℕ) : ℝ) ≤ m / 300 := b1.trans (by gcongr; linarith)
  have LR : (L : ℝ) ≤ (((r - 1) * L : ℕ) : ℝ) := by exact_mod_cast hLb
  have r1 : ((rank K j : ℕ) : ℝ) ≤ m / 2 := by
    have : ((rank K j : ℕ) : ℝ) ≤ K + L := by exact_mod_cast (by omega : rank K j ≤ K + L)
    linarith
  have r2 : (m : ℝ) / (64 * r) ≤ rank K j := by
    have h1 : (K : ℝ) ≤ rank K j + (((r - 1) * L : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ rank K j + (r - 1) * L)
    have h2 : (m : ℝ) / (64 * r) + m / (100 * r) ≤ m / (32 * r) := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 < (m : ℝ) * r ^ 2 := by positivity
      nlinarith
    linarith
  have rm : rank K j ≤ m := by
    have : ((rank K j : ℕ) : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have sl := smul_slice hg (start_mem_slice (n := n) (m := m) (d := d) (a := rank K j) hmn rm (by omega) (by omega))
  obtain ⟨q1, q2⟩ := mem_slice.mp sl
  have q3 := card_sdiff_inside sl
  have hN := c.hN; have η1 := c.η1
  refine ⟨q1, by rw [q2]; exact hrk, ⟨by positivity, by positivity, fun I hI => ?_⟩⟩
  rcases hI with rfl | rfl
  · rw [q2, card_inside hmn]
    refine ⟨by linarith, ?_⟩
    calc 1 / (128 * (r : ℝ)) * (m : ℝ) ^ 2 = m / (64 * r) * (m / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr; linarith
  · rw [inter_out, q3, card_outside hmn, c.N_cast]
    refine ⟨by nlinarith, ?_⟩
    have o1 : ((d - rank K j : ℕ) : ℝ) ≤ (n - m) / 2 := by
      have h1 : ((d - rank K j : ℕ) : ℝ) + K ≤ d + (((r - 1) * L : ℕ) : ℝ) := by exact_mod_cast (by omega : (d - rank K j) + K ≤ d + (r - 1) * L)
      nlinarith
    have o2 : ((n : ℝ) - m) / (64 * r) ≤ (d - rank K j : ℕ) := by
      have h1 : (d : ℝ) ≤ (d - rank K j : ℕ) + (K + L) := by exact_mod_cast (by omega : d ≤ (d - rank K j) + (K + L))
      have h2 := c.dKr
      have h3 : (0 : ℝ) ≤ (t + u) / r := by positivity
      have h4 : (m : ℝ) / (100 * r) ≤ (n - m) / (50 * r) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (m : ℝ) ≤ 2 * (n - m) := by nlinarith
        nlinarith
      have h5 : ((n : ℝ) - m) / (64 * r) + (n - m) / (50 * r) ≤ (n - m) / r := by
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 < ((n : ℝ) - m) * r ^ 2 := by positivity
        nlinarith
      linarith
    calc 1 / (128 * (r : ℝ)) * ((n : ℝ) - m) ^ 2 = (n - m) / (64 * r) * ((n - m) / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr; linarith

end Cut
end Last
