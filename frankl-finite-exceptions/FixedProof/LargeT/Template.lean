module

public import FixedProof.LargeT.Loc

@[expose] public section

open Finset
namespace LargeT
variable {r : ℕ} {c : ℝ} {n t d m v j : ℕ} {ρ a b w : ℝ} {A : Finset ℕ}

/-- the `d`-subsets of `[n]` with trace in `S` on `[m]` -/
def lift (n d m : ℕ) (S : Finset (Finset ℕ)) : Finset (Finset ℕ) := (Cn n d).filter fun A => A ∩ range m ∈ S

theorem mem_lift {S : Finset (Finset ℕ)} : A ∈ lift n d m S ↔ A ∈ Cn n d ∧ A ∩ range m ∈ S := mem_filter

/-- closed under passing to a set with smaller prefix counts: this contains deletions and moves to the right -/
def DomC (m : ℕ) (S : Finset (Finset ℕ)) : Prop :=
  ∀ J ∈ S, ∀ J' ⊆ range m, (∀ j ≤ m, sz j J' ≤ sz j J) → J' ∈ S

/-- a feasible template on `[m]` -/
structure Tm (t m : ℕ) (S : Fin r → Finset (Finset ℕ)) : Prop where
  sub : ∀ i, S i ⊆ (range m).powerset
  dom : ∀ i, DomC m (S i)
  wit : Wit t m S

theorem sz_trace (h : j ≤ m) (A : Finset ℕ) : sz j (A ∩ range m) = sz j A := by
  unfold sz; rw [inter_assoc, inter_eq_right.mpr (range_subset_range.mpr h)]

theorem Tm.rows {S : Fin r → Finset (Finset ℕ)} (h : Tm t m S) (hm : m ≤ n) :
    Rows n t d fun i => lift n d m (S i) :=
  ⟨fun _ => filter_subset _ _, fun A hA => by
    obtain ⟨j, h1, h2⟩ := h.wit (fun i => A i ∩ range m) fun i => (mem_lift.mp (hA i)).2
    exact ⟨j, h1.trans hm, by simpa only [sz_trace h1] using h2⟩⟩

/-- the number of differing members -/
noncomputable def dd (X Y : Finset (Finset ℕ)) : ℝ := ((X \ Y).card : ℝ) + (Y \ X).card

theorem dd_comm (X Y : Finset (Finset ℕ)) : dd X Y = dd Y X := add_comm _ _

theorem dd_nonneg (X Y : Finset (Finset ℕ)) : 0 ≤ dd X Y := by unfold dd; positivity

theorem dd_tri (X Y Z : Finset (Finset ℕ)) : dd X Z ≤ dd X Y + dd Y Z := by
  have h : ∀ X Y Z : Finset (Finset ℕ), ((X \ Z).card : ℝ) ≤ (X \ Y).card + (Y \ Z).card := fun X Y Z => by
    have : X \ Z ⊆ (X \ Y) ∪ (Y \ Z) := by
      intro A; simp only [mem_sdiff, mem_union]; tauto
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  have := h X Y Z; have := h Z Y X
  unfold dd; linarith

theorem card_le_dd (X Y : Finset (Finset ℕ)) : (X.card : ℝ) ≤ Y.card + dd X Y := by
  have h1 : X.card = (X \ Y).card + (X ∩ Y).card := (card_sdiff_add_card_inter X Y).symm
  have h2 : (X ∩ Y).card ≤ Y.card := card_le_card inter_subset_right
  have h3 : (X.card : ℝ) ≤ (X \ Y).card + Y.card := by exact_mod_cast h1 ▸ Nat.add_le_add_left h2 _
  have : (0:ℝ) ≤ (Y \ X).card := by positivity
  unfold dd; linarith

/-- if the smaller product is almost optimal then every factor is almost as large -/
theorem squeeze {X Y : Fin r → ℝ} {O δ : ℝ} (hO : 0 < O) (hδ : δ < 1) (hX : ∀ i, 0 ≤ X i) (hXY : ∀ i, X i ≤ Y i)
    (hY : ∏ i, Y i ≤ O) (h : (1 - δ) * O ≤ ∏ i, X i) (i : Fin r) : (1 - δ) * Y i ≤ X i := by
  have h1 : 0 < ∏ i, X i := lt_of_lt_of_le (mul_pos (by linarith) hO) h
  rw [← mul_prod_erase univ _ (mem_univ i)] at h h1 hY
  have e1 : ∏ l ∈ univ.erase i, X l ≤ ∏ l ∈ univ.erase i, Y l := prod_le_prod₀ (fun l _ => hX l) fun l _ => hXY l
  have e0 : 0 ≤ ∏ l ∈ univ.erase i, X l := prod_nonneg fun l _ => hX l
  have e2 : 0 < ∏ l ∈ univ.erase i, Y l := by
    have : 0 < ∏ l ∈ univ.erase i, X l := e0.lt_of_ne fun e => by rw [← e, mul_zero] at h1; exact h1.false
    linarith
  refine le_of_mul_le_mul_right ?_ e2
  calc _ = (1 - δ) * (Y i * ∏ l ∈ univ.erase i, Y l) := by ring
    _ ≤ (1 - δ) * O := mul_le_mul_of_nonneg_left hY (by linarith)
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_left e1 (hX i)

/-- Bernoulli for a product of factors `1 - x` -/
theorem prod_scale {X Y : Fin r → ℝ} {x : ℝ} (hx1 : x ≤ 1) (hX : ∀ i, 0 ≤ X i)
    (h : ∀ i, (1 - x) * X i ≤ Y i) : (1 - r * x) * ∏ i, X i ≤ ∏ i, Y i := by
  have h1 : ∏ i, ((1 - x) * X i) ≤ ∏ i, Y i :=
    prod_le_prod₀ (fun i _ => mul_nonneg (by linarith) (hX i)) fun i _ => h i
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at h1
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => hX i)) h1
  have := one_add_mul_le_pow (show (-2:ℝ) ≤ -x by linarith) r
  rw [← sub_eq_add_neg] at this; linarith

/-- **Lemma 8** (cut) -/
theorem cut (r : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ c / 4) (hε2 : ε * (r + 1) ≤ 1 / 4) : ∃ T : ℕ,
    ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → T ≤ t → ∀ D : Fin r → Finset (Finset ℕ), Rows n t d D →
    (1 - ε) * (Om r n t d : ℝ) ≤ ∏ i, ((D i).card : ℝ) →
    ∃ M ≤ n, w + ε * t ≤ M ∧ (M:ℝ) ≤ w + 2 * ε * t ∧ ∃ S : Fin r → Finset (Finset ℕ), Tm t M S ∧
      (1 - (r + 1) * ε) * (Om r n t d : ℝ) ≤ ∏ i, ((lift n d M (S i)).card : ℝ) ∧
      ∀ i, dd (D i) (lift n d M (S i)) ≤ (2 * r + 3) * ε * (D i).card := by
  by_cases hc1 : c < 1
  swap
  · exact ⟨0, fun n t d ρ a b w P => absurd P.c1 hc1⟩
  obtain ⟨T₁, h1⟩ := loc r hc hε (by linarith)
  obtain ⟨T₂, h2⟩ := Om_pos r hc
  refine ⟨T₁ + T₂ + ⌈1 / ε⌉₊, fun n t d ρ a b w P ht D hD hO => ?_⟩
  have O0 := h2 n t d ρ a b w P (by omega)
  obtain ⟨-, -, hC⟩ := h1 n t d ρ a b w P (by omega) D hD (by nlinarith)
  have ht1 := P.t1'
  have ht0 : (0:ℝ) < t := by linarith
  have hεt : 1 ≤ ε * t := by
    have e1 := Nat.le_ceil (1 / ε)
    have e2 : ((⌈1 / ε⌉₊ : ℕ) : ℝ) ≤ t := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ t)
    have : 1 / ε ≤ t := e1.trans e2
    rwa [div_le_iff₀ hε, mul_comm] at this
  set M := ⌈w + ε * t⌉₊ with hM
  have w0 := P.w0
  have m1 : w + ε * t ≤ M := Nat.le_ceil _
  have m2 : (M:ℝ) < w + ε * t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hMn : M ≤ n := by
    have h3 := P.nw
    have h4 := P.tn
    have h5 : c / 4 * t ≤ c / 4 * n := by gcongr
    have h6 : ε * t ≤ c / 4 * t := by gcongr
    have : (M:ℝ) < n := by linarith
    exact_mod_cast this.le
  classical
  let D' : Fin r → Finset (Finset ℕ) := fun i => (D i).filter fun A => ¬ ∃ j ≤ n, w + ε * t ≤ (j:ℝ) ∧ r * sz j A + t ≤ j
  let S : Fin r → Finset (Finset ℕ) := fun i =>
    (range M).powerset.filter fun J => ∃ A ∈ D' i, ∀ j ≤ M, sz j J ≤ sz j A
  have hS : Tm t M S := by
    refine ⟨fun i => filter_subset _ _, fun i J hJ J' hJ' h => ?_, fun J hJ => ?_⟩
    · obtain ⟨-, A, hA, h3⟩ := mem_filter.mp hJ
      exact mem_filter.mpr ⟨mem_powerset.mpr hJ', A, hA, fun j hj => (h j hj).trans (h3 j hj)⟩
    · choose A hA h3 using fun i => (mem_filter.mp (hJ i)).2
      obtain ⟨j, h4, h5⟩ := hD.2 A fun i => (mem_filter.mp (hA i)).1
      have hj : (j:ℝ) < w + ε * t := by
        by_contra hcon; push Not at hcon
        have h6 : ∀ i, j < r * sz j (A i) + t := fun i => by
          by_contra h; push Not at h
          exact (mem_filter.mp (hA i)).2 ⟨j, h4, hcon, h⟩
        have h7 : ∑ _i : Fin r, j < ∑ i, (r * sz j (A i) + t) := by
          have := P.r3
          exact sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, mem_univ _⟩ fun i _ => h6 i
        rw [sum_add_distrib, ← mul_sum] at h7
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h7
        rw [← mul_add] at h7
        exact absurd (Nat.lt_of_mul_lt_mul_left h7) (by omega)
      have hjM : j ≤ M := by exact_mod_cast (by linarith : (j:ℝ) ≤ M)
      exact ⟨j, hjM, le_trans (by gcongr with i; exact h3 i j hjM) h5⟩
  have hsub : ∀ i, D' i ⊆ lift n d M (S i) := fun i A hA => by
    refine mem_lift.mpr ⟨hD.1 i (mem_filter.mp hA).1, mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, A, hA,
      fun j hj => (sz_trace hj A).le⟩⟩
  have cardD : ∀ i, ((D i).card : ℝ) = (D' i).card + (D i \ D' i).card := fun i => by
    have := card_sdiff_add_card_eq_card (filter_subset _ _ : D' i ⊆ D i)
    rw [add_comm]; exact_mod_cast this.symm
  have lossD : ∀ i, ((D i \ D' i).card : ℝ) ≤ ε / t * (D i).card := fun i => by
    refine le_trans (Nat.cast_le.mpr (card_le_card fun A hA => ?_)) (hC i)
    obtain ⟨h3, h4⟩ := mem_sdiff.mp hA
    refine mem_filter.mpr ⟨h3, ?_⟩
    by_contra h; exact h4 (mem_filter.mpr ⟨h3, h⟩)
  have hεt' : ε / t ≤ ε := div_le_self hε.le ht1
  have rε : r * (ε / t) ≤ r * ε := by gcongr
  have hr0 := P.r3'
  have p1 : (1 - (r + 1) * ε) * (Om r n t d : ℝ) ≤ ∏ i, ((D' i).card : ℝ) := by
    have h3 := prod_scale (X := fun i => ((D i).card : ℝ)) (Y := fun i => ((D' i).card : ℝ)) (x := ε / t)
      (by linarith) (fun i => by positivity) fun i => by
        have := cardD i; have := lossD i; linarith
    refine le_trans ?_ h3
    calc _ ≤ (1 - r * ε) * ((1 - ε) * (Om r n t d : ℝ)) := by
          have : 0 ≤ r * ε * ε := by positivity
          have := mul_nonneg this O0.le
          nlinarith
      _ ≤ (1 - r * (ε / t)) * ∏ i, ((D i).card : ℝ) := by
          refine mul_le_mul (by linarith) hO (mul_nonneg (by linarith) O0.le) (by nlinarith)
  have p2 : ∏ i, ((D' i).card : ℝ) ≤ ∏ i, ((lift n d M (S i)).card : ℝ) :=
    prod_le_prod₀ (fun i _ => by positivity) fun i _ => Nat.cast_le.mpr (card_le_card (hsub i))
  have hεr : 0 < ε * (r + 1) := by positivity
  refine ⟨M, hMn, m1, by linarith, S, hS, p1.trans p2, fun i => ?_⟩
  have h3 := squeeze O0 (by linarith : (r + 1) * ε < 1) (fun i => by positivity : ∀ i, (0:ℝ) ≤ (D' i).card)
    (fun i => Nat.cast_le.mpr (card_le_card (hsub i))) ((hS.rows hMn).le') p1 i
  have h4 : ((lift n d M (S i)).card : ℝ) ≤ (1 + 2 * ((r + 1) * ε)) * (D' i).card := by
    have : (1:ℝ) ≤ (1 + 2 * ((r + 1) * ε)) * (1 - (r + 1) * ε) := by nlinarith
    calc _ ≤ ((1 + 2 * ((r + 1) * ε)) * (1 - (r + 1) * ε)) * ((lift n d M (S i)).card : ℝ) :=
          le_mul_of_one_le_left (by positivity) this
      _ = (1 + 2 * ((r + 1) * ε)) * ((1 - (r + 1) * ε) * ((lift n d M (S i)).card : ℝ)) := by ring
      _ ≤ _ := by gcongr
  have h5 : ((lift n d M (S i)).card : ℝ) = (D' i).card + (lift n d M (S i) \ D' i).card := by
    rw [add_comm]; exact_mod_cast (card_sdiff_add_card_eq_card (hsub i)).symm
  have h6 : ((D i \ lift n d M (S i)).card : ℝ) ≤ (D i \ D' i).card :=
    Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff Subset.rfl (hsub i)))
  have h7 : ((lift n d M (S i) \ D i).card : ℝ) ≤ (lift n d M (S i) \ D' i).card :=
    Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff Subset.rfl (filter_subset _ _)))
  have h8 : ((D' i).card : ℝ) ≤ (D i).card := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have h9 := lossD i
  have h10 : ε / t * ((D i).card : ℝ) ≤ ε * (D i).card := by gcongr
  have h11 : 2 * ((r + 1) * ε) * ((D' i).card : ℝ) ≤ 2 * ((r + 1) * ε) * (D i).card := by gcongr
  unfold dd
  linarith

end LargeT
