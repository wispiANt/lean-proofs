module

public import Joined.Last.Pair
public import Joined.RankArcCertificate
public import Joined.RankTail

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowRanks

private theorem same_rank_slice {a : Parameters} (b : Split a) {j : ℤ} {A : Row a.n}
    (hA : A ∈ b.rank j) : Last.slice a.n b.m a.d (prefixCount b.m A) = b.rank j := by
  have hj := (mem_filter.mp hA).2
  ext X
  rw [Last.mem_slice, Split.rank, mem_filter, Window.mem_slice]
  have h (Z : Row a.n) : (Z ∩ Last.inside a.n b.m).card = prefixCount b.m Z := rfl
  rw [h]
  exact and_congr_right (fun _ => by
    unfold Split.offset at hj ⊢
    omega)

private theorem avg_rank_acceptance {a : Parameters} (b : Split a) (D : Family a.n)
    {j : ℤ} {A : Row a.n} (hA : A ∈ b.rank j) :
    Last.avg a.n b.m (fun σ => familyTest D (σ • A)) = b.p D j := by
  have ha : A ∈ Last.slice a.n b.m a.d (prefixCount b.m A) := by
    rw [same_rank_slice b hA]
    exact hA
  rw [Last.avg_slice ha, same_rank_slice b hA, Split.p, expect_eq_sum_div_card]
  simp only [familyTest]
  rw [sum_boole]
  rw [show (b.rank j).filter (fun X => X ∈ D) = b.rank j ∩ D by ext X; simp]

private theorem avg_rank_rejection {a : Parameters} (b : Split a) (D : Family a.n)
    {l : ℕ} {A : Row a.n} (hA : A ∈ b.rank (-(l : ℤ))) :
    Last.avg a.n b.m (fun σ => familyTest (Window.slice a.n a.d \ D) (σ • A)) =
      b.reject D l := by
  have ha : A ∈ Last.slice a.n b.m a.d (prefixCount b.m A) := by
    rw [same_rank_slice b hA]
    exact hA
  rw [Last.avg_slice ha, same_rank_slice b hA, Split.reject, expect_eq_sum_div_card]
  simp only [familyTest]
  rw [sum_boole]
  rw [show (b.rank (-(l : ℤ))).filter (fun X => X ∈ Window.slice a.n a.d \ D) =
      b.rank (-(l : ℤ)) \ D by
    ext X
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (mem_filter.mp h.1).1, h.2⟩⟩]

/-- One further negative offset reduces the rejection fraction. The
coupling reverses one inside-to-outside shift in every permutation. -/
theorem reject_succ_le_of_nonempty_rank {a : Parameters} (b : Split a) (D : Family a.n)
    (hD : Shifted D) (hm : b.m ≤ a.n) (hK : b.K ≤ b.m)
    (hg : 0 < b.g) (l : ℕ) (B : Row a.n) (hB : B ∈ b.rank (-((l + 1 : ℕ) : ℤ))) :
    b.reject D (l + 1) ≤ b.reject D l := by
  classical
  let I := initialSegment a.n b.m
  have hBI : (B ∩ I).card + (l + 1) = b.K := by
    have h := (mem_filter.mp hB).2
    change ((B ∩ I).card : ℤ) - b.K = -((l + 1 : ℕ) : ℤ) at h
    omega
  have hBcard := mem_slice.mp (mem_filter.mp hB).1
  have hI : I.card = b.m := Window.card_initialSegment hm
  obtain ⟨x, hxI, hxB⟩ : ∃ x, x ∈ I ∧ x ∉ B := by
    by_contra hn
    have hs : I ⊆ B ∩ I := by
      intro x hx
      exact mem_inter.mpr ⟨by by_contra hh; exact hn ⟨x, hx, hh⟩, hx⟩
    have hc := card_le_card hs
    omega
  obtain ⟨y, hyB, hyI⟩ : ∃ y, y ∈ B ∧ y ∉ I := by
    by_contra hn
    have hs : B ⊆ B ∩ I := by
      intro y hy
      exact mem_inter.mpr ⟨hy, by by_contra hh; exact hn ⟨y, hy, hh⟩⟩
    have hc := card_le_card hs
    unfold Split.g at hg
    omega
  have hxy : x ≠ y := fun h => hyI (h ▸ hxI)
  let C := rightShift B y x
  have hCI : C ∩ I = insert x (B ∩ I) := by
    ext z
    simp only [C, rightShift, mem_inter, mem_insert, mem_erase]
    by_cases hz : z = x
    · simp [hz, hxI]
    · simp only [hz, false_or]
      exact ⟨fun h => ⟨h.1.2, h.2⟩,
        fun h => ⟨⟨fun he => hyI (he ▸ h.2), h.1⟩, h.2⟩⟩
  have hCcard : C.card = a.d := (card_rightShift hyB hxB).trans hBcard
  have hC : C ∈ b.rank (-(l : ℤ)) := by
    refine mem_filter.mpr ⟨mem_slice.mpr hCcard, ?_⟩
    change ((C ∩ I).card : ℤ) - b.K = -(l : ℤ)
    rw [hCI, card_insert_of_notMem (fun h => hxB (mem_inter.mp h).1)]
    omega
  have hxC : x ∈ C := mem_insert_self _ _
  have hyC : y ∉ C := by
    simp [C, rightShift, Ne.symm hxy]
  let g := familyTest (Window.slice a.n a.d \ D)
  have hmono : ∀ σ ∈ Last.sides a.n b.m, g (σ • B) ≤ g (σ • C) := by
    intro σ hσ
    have hshift : rightShift (σ • C) (σ x) (σ y) = σ • B := by
      ext z
      obtain ⟨u, rfl⟩ := σ.surjective z
      simp only [rightShift, mem_insert, mem_erase, σ.injective.eq_iff, Last.mem_smul']
      have hne : σ u ≠ σ x ↔ u ≠ x := not_congr σ.injective.eq_iff
      rw [hne]
      change u = y ∨ u ≠ x ∧ u ∈ C ↔ u ∈ B
      simp only [C, rightShift, mem_insert, mem_erase]
      by_cases hu : u = y
      · simpa [hu] using hyB
      · by_cases hu' : u = x
        · simp [hu', hxy, hxB]
        · simp [hu, hu']
    have hlt : σ x < σ y := by
      have hxi := (Last.mem_sides.mp hσ x).mpr (mem_initialSegment.mp hxI)
      have hyi : ¬ (σ y).val < b.m :=
        fun h => hyI (mem_initialSegment.mpr ((Last.mem_sides.mp hσ y).mp h))
      change (σ x).val < (σ y).val
      omega
    have hlink : σ • C ∈ D → σ • B ∈ D := by
      intro h
      have hs := hD (σ • C) (σ x) (σ y) h (Last.mem_smul'.mpr hxC)
        (fun hy => hyC (Last.mem_smul'.mp hy)) hlt
      rwa [hshift] at hs
    have hBs : σ • B ∈ Window.slice a.n a.d :=
      mem_slice.mpr ((Last.card_smul' σ B).trans hBcard)
    have hCs : σ • C ∈ Window.slice a.n a.d :=
      mem_slice.mpr ((Last.card_smul' σ C).trans hCcard)
    by_cases hb : σ • B ∈ D
    · simp [g, familyTest, hb]
      split <;> norm_num
    · have hc : σ • C ∉ D := fun h => hb (hlink h)
      simp [g, familyTest, hb, hc, hBs, hCs]
  have h := Last.avg_mono hmono
  rw [avg_rank_rejection b D hB, avg_rank_rejection b D hC] at h
  exact h

-- Fourth-root conversion adapted from earlier work on this problem.
private theorem exclusive_permutation_bound {n m : ℕ} {A B : Row n}
    (hAB : Disjoint A B) (hm : 18432 ≤ m) (hn : 18432 ≤ n - m)
    (ak : 5 * (A ∩ Last.inside n m).card ≤ m)
    (al : 5 * (A \ Last.inside n m).card ≤ n - m)
    (bk : 5 * (B ∩ Last.inside n m).card ≤ m)
    (bl : 5 * (B \ Last.inside n m).card ≤ n - m)
    (f g : Row n → ℝ) (hf : ∀ X, 0 ≤ f X ∧ f X ≤ 1)
    (hg : ∀ X, 0 ≤ g X ∧ g X ≤ 1) :
    Last.avg n m (fun σ => f (σ • A) * g (σ • B)) ≤
      2 * (Last.avg n m (fun σ => f (σ • A))) ^ (3 / 4 : ℝ) *
        (Last.avg n m (fun σ => g (σ • B))) ^ (1 / 2 : ℝ) := by
  let p := Last.avg n m (fun σ => f (σ • A))
  let q := Last.avg n m (fun σ => g (σ • B))
  have hp : 0 ≤ p := Last.avg_nonneg fun σ _ => (hf (σ • A)).1
  have hq : 0 ≤ q := Last.avg_nonneg fun σ _ => (hg (σ • B)).1
  have h := Last.pair_bound hAB hm hn (by omega) (by omega) (by omega) (by omega) f g hf hg
  change _ ^ 4 ≤ 16 * p ^ 3 * q ^ 2 at h
  have hp4 : (p ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = p ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp]
    norm_num
  have hq4 : (q ^ (1 / 2 : ℝ)) ^ (4 : ℕ) = q ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
    norm_num
  change _ ≤ 2 * p ^ (3 / 4 : ℝ) * q ^ (1 / 2 : ℝ)
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  simpa only [mul_pow, hp4, hq4, show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num] using h

private theorem familyTest_bounds {n : ℕ} (D : Family n) (X : Row n) :
    0 ≤ familyTest D X ∧ familyTest D X ≤ 1 := by
  unfold familyTest
  split <;> norm_num

/-- Finite probability step of §22.3(2), from the verified covering
configuration and the quarter-power pair estimate of §2.8. -/
theorem covering_rank_tail_bound {a : Parameters} (b : Split a) (D : Family a.n)
    (hD : Admissible a D) (j : ℤ) {q : ℕ} (hq : q + 1 = a.r)
    (l : ℕ) (deficit : Fin q → ℕ) (A : Row a.n) (B : Fin q → Row a.n)
    (hA : A ∈ b.rank j)
    (hB : ∀ i, B i ∈ b.rank (-(deficit i : ℤ)) ∧ Disjoint A (B i))
    (hmiss : (univ.filter (fun x => x ∉ A ∧ ∀ i, x ∉ B i)).card < a.t)
    (hm : 18432 ≤ b.m) (hn : 18432 ≤ b.N)
    (hsizeA : 5 * prefixCount b.m A ≤ b.m ∧ 5 * (a.d - prefixCount b.m A) ≤ b.N)
    (hsizeB : ∀ i, 5 * prefixCount b.m (B i) ≤ b.m ∧
      5 * (a.d - prefixCount b.m (B i)) ≤ b.N)
    (hd : ∀ i, b.reject D (deficit i) ≤ b.reject D l) :
    b.p D j ≤ 16 * (a.r : ℝ)^4 * (b.reject D l)^2 := by
  classical
  let f := familyTest D
  let g := familyTest (Window.slice a.n a.d \ D)
  let p := b.p D j
  let d := b.reject D l
  have hp : 0 ≤ p := by unfold p Split.p; positivity
  have hd₀ : 0 ≤ d := by unfold d Split.reject; positivity
  have hcover : ∀ σ ∈ Last.sides a.n b.m, f (σ • A) ≤ ∑ i, f (σ • A) * g (σ • B i) := by
    intro σ _
    by_cases haa : σ • A ∈ D
    · obtain ⟨i, hi⟩ := covering_extra_has_rejected_partner D hD hq A B hmiss σ haa
      have hBi : σ • B i ∈ Window.slice a.n a.d := by
        have hc := mem_slice.mp (mem_filter.mp (hB i).1).1
        exact mem_slice.mpr ((Last.card_smul' σ (B i)).trans hc)
      have hvalue : g (σ • B i) = 1 := by
        have hi' : σ • B i ∉ D := hi
        simp [g, familyTest, hBi, hi']
      calc
        f (σ • A) = f (σ • A) * g (σ • B i) := by rw [hvalue, mul_one]
        _ ≤ _ := single_le_sum (f := fun k : Fin q => f (σ • A) * g (σ • B k))
          (fun k _ => mul_nonneg
          (familyTest_bounds D _).1 (familyTest_bounds (Window.slice a.n a.d \ D) _).1) (mem_univ _)
    · simp [f, familyTest, haa]
  have hprob := Last.avg_mono hcover
  rw [Last.avg_sum, avg_rank_acceptance b D hA] at hprob
  have hrank (X : Row a.n) {k : ℤ} (hX : X ∈ b.rank k) :
      (X \ Last.inside a.n b.m).card = a.d - prefixCount b.m X := by
    have hX' : X ∈ Last.slice a.n b.m a.d (prefixCount b.m X) := by
      rw [same_rank_slice b hX]
      exact hX
    exact Last.card_sdiff_inside hX'
  have hpair (i : Fin q) :
      Last.avg a.n b.m (fun σ => f (σ • A) * g (σ • B i)) ≤
        2 * p ^ (3 / 4 : ℝ) * d ^ (1 / 2 : ℝ) := by
    have hb := exclusive_permutation_bound (hB i).2 hm hn
      hsizeA.1 (by rw [hrank A hA]; exact hsizeA.2)
      (hsizeB i).1 (by rw [hrank (B i) (hB i).1]; exact (hsizeB i).2)
      f g (familyTest_bounds _) (familyTest_bounds _)
    have h1 : Last.avg a.n b.m (fun σ => f (σ • A)) = p := avg_rank_acceptance b D hA
    have h2 : Last.avg a.n b.m (fun σ => g (σ • B i)) = b.reject D (deficit i) :=
      avg_rank_rejection b D (hB i).1
    rw [h1, h2] at hb
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.rpow_le_rpow (by unfold Split.reject; positivity) (hd i) (by norm_num)
  apply arcs_probability_bound a.r hp hd₀
  apply hprob.trans
  calc
    _ ≤ ∑ _ : Fin q, 2 * p ^ (3 / 4 : ℝ) * d ^ (1 / 2 : ℝ) :=
      sum_le_sum fun i _ => hpair i
    _ = (q : ℝ) * (2 * p ^ (3 / 4 : ℝ) * d ^ (1 / 2 : ℝ)) := by simp
    _ ≤ _ := by
      have hqr : (q : ℝ) ≤ a.r := by exact_mod_cast (show q ≤ a.r by omega)
      calc
        _ ≤ (a.r : ℝ) * (2 * p ^ (3 / 4 : ℝ) * d ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hqr (by positivity)
        _ = _ := by ring

end WindowRanks
