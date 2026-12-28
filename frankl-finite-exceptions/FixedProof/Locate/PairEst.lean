module

public import FixedProof.Locate.Partner
public import FixedProof.Locate.PairAll

@[expose] public section

/-!
# Members with negative score

`Pr(F = 1, c(X) ≤ -κ) ≤ C Pr(F = 0, c(X) ≥ κ / (2 b))²`, `b = r - 1`.
-/

open Finset
open scoped BigOperators

namespace Locate

lemma famA_mem {n : ℕ} (F : Finset (Finset (Fin n))) (c : Fin n → ℝ) (κ : ℝ) (X : Finset (Fin n)) : 0 ≤ famA F c κ X ∧ famA F c κ X ≤ 1 := evA_mem _ _ _
lemma famB_mem {n : ℕ} (F : Finset (Finset (Fin n))) (c : Fin n → ℝ) (κ : ℝ) (X : Finset (Fin n)) : 0 ≤ famB F c κ X ∧ famB F c κ X ≤ 1 := evB_mem _ _ _

theorem pair_est {b : ℕ} (hb : 2 ≤ b) {κ : ℝ} (hκ : 0 < κ) : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ {n d h g s : ℕ} {p₀ q θ : ℝ} (_ : Num (b + 1) n d h g p₀ q θ) (F : Finset (Finset (Fin n))) (c : Fin n → ℝ) (γ : ℝ),
      Last.Feasible (b + 1) s F → h < s → Dir c γ → γ ≤ ε → q ≤ ε → E d (famA F c κ) ≤ C * E d (famB F c (κ / (2 * b))) ^ 2 := by
  haveI : NeZero b := ⟨by omega⟩
  have b2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨c₁, ε, c10, ε0, H⟩ := partner b hb hκ
  refine ⟨16 * (b / c₁) ^ 4, min (ε / 2) (1 / 200), by positivity, by positivity, fun {n d h g s p₀ q θ} N F c γ hf hhs hc hγ hq => ?_⟩
  have g1 := hγ.trans (min_le_left _ _)
  have g2 := hγ.trans (min_le_right _ _)
  have q1 := hq.trans (min_le_left _ _)
  have q2 := hq.trans (min_le_right _ _)
  have n0 := N.n0
  have γ0 : 0 ≤ γ := by
    have : (0 : ℕ) < n := by exact_mod_cast n0
    exact (abs_nonneg _).trans (hc.le ⟨0, this⟩)
  -- sizes
  have big : 18432 ≤ n := by
    have := (hc.entries (by linarith)).2.2.2
    have : (18432 : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have sh := N.share
  have hn := N.hn
  have nR : ((h + g + (b + 1) : ℕ) : ℝ) ≤ n / 200 := sh.trans (by nlinarith)
  have nN : 200 * (h + g + (b + 1)) ≤ n := by
    have : ((200 * (h + g + (b + 1)) : ℕ) : ℝ) ≤ n := by push_cast at nR ⊢; linarith
    exact_mod_cast this
  have bd : 2 * d ≤ b * d := Nat.mul_le_mul_right d hb
  rw [Nat.add_mul, one_mul] at hn
  have dn : d ≤ n := by omega
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le dn
  obtain ⟨L⟩ := exists_layout (R := b) (n := M) (d := d) (h := h) (g := g) hb (by omega) (by omega)
  have npL : ((np L).card : ℝ) ≤ ε * M := by
    have h1 : ((np L).card : ℝ) ≤ ((h + g + (b + 1) : ℕ) : ℝ) := by exact_mod_cast (by have := (card_np L).2; omega)
    have h2 : (((d + M : ℕ)) : ℝ) ≤ 2 * M := by exact_mod_cast (by omega)
    have : q * ((d + M : ℕ) : ℝ) ≤ ε / 2 * (2 * M) := mul_le_mul q1 h2 (Nat.cast_nonneg _) (by positivity)
    linarith
  let e : Fin M ↪ Fin (d + M) := ⟨Fin.natAdd d, Fin.natAdd_injective M d⟩
  let X₀ : Finset (Fin (d + M)) := univ.filter fun x => x.val < d
  have X0c : X₀.card = d := by simp only [X₀]; rw [Fin.card_filter_val_lt]; omega
  have X0e : ∀ x, e x ∉ X₀ := fun x hx => by
    have := (mem_filter.1 hx).2; change (Fin.natAdd d x).val < d at this; simp only [Fin.val_natAdd] at this; omega
  have cov : ∀ y, y ∉ X₀ → ∃ x, e x = y := fun y hy => by
    have : ¬ y.val < d := fun h => hy (by simp [X₀, h])
    exact ⟨⟨y.val - d, by omega⟩, Fin.ext (by change (Fin.natAdd d _).val = _; simp only [Fin.val_natAdd]; omega)⟩
  -- the rows
  let Y : (Fin L.k → Equiv.Perm (Fin b)) → Equiv.Perm (Fin M) → Fin b → Finset (Fin (d + M)) := fun π τ i => (lab L i τ fun p => π p i).map e
  have Yc : ∀ π τ i, (Y π τ i).card = d := fun π τ i => by simp only [Y]; rw [card_map, card_lab]
  have Yd : ∀ π τ i, Disjoint X₀ (Y π τ i) := fun π τ i => by
    rw [disjoint_right]; intro y hy
    obtain ⟨x, -, rfl⟩ := mem_map.1 hy; exact X0e x
  set PA := E d (famA F c κ) with hPA
  set PB := E d (famB F c (κ / (2 * b))) with hPB
  have PA0 : 0 ≤ PA := E_nonneg fun X _ => (famA_mem _ _ _ _).1
  have PB0 : 0 ≤ PB := E_nonneg fun X _ => (famB_mem _ _ _ _).1
  -- one design
  have pt : ∀ (σ : Equiv.Perm (Fin (d + M))), c₁ * famA F c κ (X₀.image σ) ≤
      𝔼 τ, 𝔼 π, ∑ i, famA F c κ (X₀.image σ) * famB F c (κ / (2 * b)) ((Y π τ i).image σ) := fun σ => by
    by_cases hA : Last.ind F (X₀.image σ) = 1 ∧ Last.lin c (X₀.image σ) ≤ -κ
    swap
    · have : famA F c κ (X₀.image σ) = 0 := if_neg hA
      simp [this]
    have a1 : famA F c κ (X₀.image σ) = 1 := if_pos hA
    simp only [a1, mul_one, one_mul]
    let c' : Fin M → ℝ := fun x => c (σ (e x))
    have spl : ∀ f : Fin (d + M) → ℝ, ∑ x, f (e x) + ∑ x ∈ X₀, f x = ∑ x, f x := fun f => by
      rw [← sum_map univ e f, add_comm, ← sum_union]
      · refine sum_congr ?_ fun _ _ => rfl
        ext y; simp only [mem_union, mem_map, mem_univ, true_and, iff_true]
        by_cases hy : y ∈ X₀
        · exact Or.inl hy
        · exact Or.inr (cov y hy)
      · rw [disjoint_right]; intro y hy; obtain ⟨x, -, rfl⟩ := mem_map.1 hy; exact X0e x
    have s1 : κ ≤ ∑ x, c' x := by
      have := spl fun x => c (σ x)
      rw [Equiv.sum_comp σ c, hc.sum] at this
      have h2 : Last.lin c (X₀.image σ) = ∑ x ∈ X₀, c (σ x) := by unfold Last.lin; exact sum_image σ.injective.injOn
      have := hA.2; simp only [c']; linarith
    have s2 : ∑ x, c' x ^ 2 ≤ 1 := by
      have := spl fun x => c (σ x) ^ 2
      rw [Equiv.sum_comp σ fun x => c x ^ 2, hc.norm] at this
      have h0 : 0 ≤ ∑ x ∈ X₀, c (σ x) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      simp only [c']; linarith
    have := H L c' γ s1 s2 (fun x => hc.le _) (by linarith) (by omega) npL
    refine this.trans (ex_mono fun τ => ex_mono fun π => ?_)
    have nn : ∀ i, 0 ≤ famB F c (κ / (2 * b)) ((Y π τ i).image σ) := fun i => (famB_mem _ _ _ _).1
    split
    swap
    · exact sum_nonneg fun i _ => nn i
    rename_i hall
    -- one of the partners is not a member
    have ex : ∃ i, (Y π τ i).image σ ∉ F := by
      by_contra hc'; push Not at hc'
      have hF : X₀.image σ ∈ F := by by_contra h; have := hA.1; unfold Last.ind at this; rw [if_neg h] at this; norm_num at this
      have h1 := hf (Fin.cons (X₀.image σ) fun i => (Y π τ i).image σ) (fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · exact hF
        · exact hc' i)
      set Z := univ.biUnion (Fin.cons (X₀.image σ) fun i => (Y π τ i).image σ : Fin (b + 1) → Finset (Fin (d + M))) with hZ
      have h2 : Zᶜ ⊆ (L.hol.image fun x => σ (e (τ x))) := fun y hy => by
        rw [mem_compl, hZ, mem_biUnion] at hy
        push Not at hy
        obtain ⟨x, rfl⟩ := σ.surjective y
        have hx : x ∉ X₀ := fun h => hy 0 (mem_univ _) (mem_image_of_mem _ h)
        obtain ⟨x1, rfl⟩ := cov x hx
        obtain ⟨x2, rfl⟩ := τ.surjective x1
        have no : ∀ i, x2 ∉ row (L.S i) L.pk fun p => π p i := fun i hi =>
          hy i.succ (mem_univ _) (mem_image_of_mem _ (mem_map_of_mem _ (mem_image_of_mem _ hi)))
        by_contra hh
        have hh' : x2 ∉ L.hol := fun h => hh (mem_image_of_mem _ h)
        by_cases hz : ∃ z, L.pk z = x2
        · obtain ⟨⟨p, j⟩, rfl⟩ := hz
          refine no ((π p).symm j) (mem_union_right _ (mem_image.2 ⟨p, mem_univ _, ?_⟩))
          simp
        · push Not at hz
          obtain ⟨i, hi⟩ := L.cover x2 hh' hz
          exact no i (mem_union_left _ hi)
      have h3 := (card_le_card h2).trans card_image_le
      rw [card_compl, Fintype.card_fin, L.hol_card] at h3
      omega
    obtain ⟨i, hi⟩ := ex
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun i => famB F c (κ / (2 * b)) ((Y π τ i).image σ)) (fun i _ => nn i) (mem_univ i))
    symm
    refine if_pos ⟨if_neg hi, ?_⟩
    have h1 : Last.lin c ((Y π τ i).image σ) = Last.lin c' (lab L i τ fun p => π p i) := by
      unfold Last.lin; rw [sum_image σ.injective.injOn]; simp only [Y]; rw [sum_map]
    rw [h1]; exact hall i
  -- the average
  obtain ⟨R, R0, R4⟩ : ∃ R : ℝ, 0 ≤ R ∧ R ^ 4 = 16 * PA ^ 3 * PB ^ 2 :=
    ⟨√√(16 * PA ^ 3 * PB ^ 2), Real.sqrt_nonneg _, by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]⟩
  have av : ∀ τ π i, 𝔼 σ : Equiv.Perm (Fin (d + M)), famA F c κ (X₀.image σ) * famB F c (κ / (2 * b)) ((Y π τ i).image σ) ≤ R := fun τ π i => by
    have h4 := pair_all (Yd π τ i) X0c (Yc π τ i) big (by omega) (famA F c κ) (famB F c (κ / (2 * b))) (famA_mem F c κ) (famB_mem F c _)
    rw [← hPA, ← hPB, ← R4] at h4
    exact le_of_pow_le_pow_left₀ (by norm_num) R0 h4
  have tot : c₁ * PA ≤ b * R := by
    calc c₁ * PA = 𝔼 σ : Equiv.Perm (Fin (d + M)), c₁ * famA F c κ (X₀.image σ) := by rw [ex_mul, ex_image X0c]
      _ ≤ _ := ex_mono pt
      _ = 𝔼 τ, 𝔼 π, ∑ i, 𝔼 σ : Equiv.Perm (Fin (d + M)), famA F c κ (X₀.image σ) * famB F c (κ / (2 * b)) ((Y π τ i).image σ) := by
          rw [expect_comm]; refine expect_congr rfl fun τ _ => ?_
          rw [expect_comm]; refine expect_congr rfl fun π _ => ?_
          rw [expect_sum_comm]
      _ ≤ b * R := ex_le fun τ => ex_le fun π => (sum_le_sum fun i _ => av τ π i).trans_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
  rcases PA0.eq_or_lt with h0 | hp
  · rw [← h0]; positivity
  · have h1 : (c₁ * PA) ^ 4 ≤ (b * R) ^ 4 := pow_le_pow_left₀ (by positivity) tot 4
    rw [mul_pow, mul_pow, R4] at h1
    have h2 : c₁ ^ 4 * PA * PA ^ 3 ≤ b ^ 4 * 16 * PB ^ 2 * PA ^ 3 := by linarith
    have h3 := le_of_mul_le_mul_right h2 (by positivity)
    rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith

end Locate
