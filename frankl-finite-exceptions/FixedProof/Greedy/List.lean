module

public import Joined.Last.Avg
public import Joined.Last.Levels
public import Joined.Last.LevelsB
public import Joined.Last.LevelsD
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Joined.Last.LevelsE

@[expose] public section

/-! Lemma 31, *Start*: moving the start of the next row by one position. The two lists are disjoint from the prefix and meet it in
one label, so Lemma 24 (c) applies on the inside. On the outside both lists are disjoint from the prefix. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Greedy
variable {M M' : ℕ}

theorem all_mem (σ : Equiv.Perm (Fin M)) : σ ∈ sides M 0 := fun _ => by simp

theorem avg_comm' (f : Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → ℝ) :
    avg M 0 (fun π => avg M' 0 fun π' => f π π') = avg M' 0 fun π' => avg M 0 fun π => f π π' := by
  simp only [avg_eq]; exact expect_comm _ _ _

theorem abs_avg_le {n m : ℕ} (f : Equiv.Perm (Fin n) → ℝ) : |avg n m f| ≤ avg n m fun σ => |f σ| := by
  rw [abs_le]; constructor
  · have := avg_mono (n := n) (m := m) (f := fun σ => -1 * |f σ|) (g := f) fun σ _ => by linarith [neg_abs_le (f σ)]
    rw [avg_mul] at this; linarith
  · exact avg_mono fun σ _ => le_abs_self _

theorem avg_mul_le_sqrt {n m : ℕ} (f g : Equiv.Perm (Fin n) → ℝ) :
    avg n m (fun σ => f σ * g σ) ≤ √(avg n m fun σ => f σ ^ 2) * √(avg n m fun σ => g σ ^ 2) := by
  rw [← Real.sqrt_mul (avg_nonneg fun _ _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (avg_mul_sq_le f g)

/-- a uniform set -/
theorem avg_card (P : Finset (Fin M)) (φ : Finset (Fin M) → ℝ) :
    avg M 0 (fun π => φ (π • P)) = 𝔼 X ∈ powersetCard P.card univ, φ X := by
  refine avg_orbit (fun σ _ b hb => ?_) (by simp) (fun b hb => ?_) φ
  · rw [mem_powersetCard] at hb ⊢; exact ⟨subset_univ _, by rw [card_smul']; exact hb.2⟩
  · have h : P ∈ slice M 0 P.card 0 := mem_slice.mpr ⟨rfl, by simp [inside]⟩
    have h' : b ∈ slice M 0 P.card 0 := mem_slice.mpr ⟨(mem_powersetCard.mp hb).2, by simp [inside]⟩
    exact slice_trans h h'

/-- two sets in a given position: given the first, the second is uniform among the sets that meet it in the right number of labels -/
theorem avg_two_sets (P Q : Finset (Fin M)) (φ : Finset (Fin M) → Finset (Fin M) → ℝ) :
    avg M 0 (fun π => φ (π • P) (π • Q)) =
      avg M 0 fun π => 𝔼 Z ∈ (powersetCard Q.card univ).filter (fun Z => (π • P ∩ Z).card = (P ∩ Q).card), φ (π • P) Z := by
  classical
  set S := (powersetCard Q.card (univ : Finset (Fin M))).filter fun Z => (P ∩ Z).card = (P ∩ Q).card with hS
  have e1 : ∀ π ∈ sides M 0, (𝔼 Z ∈ (powersetCard Q.card univ).filter (fun Z => (π • P ∩ Z).card = (P ∩ Q).card), φ (π • P) Z) =
      𝔼 Z ∈ S, φ (π • P) (π • Z) := fun π _ => by
    symm
    refine expect_nbij' (fun Z => π • Z) (fun Z => π⁻¹ • Z) ?_ ?_ (fun Z _ => inv_smul_smul _ _) (fun Z _ => smul_inv_smul _ _) fun _ _ => rfl
    · intro Z hZ
      rw [hS, mem_filter, mem_powersetCard] at hZ
      rw [mem_filter, mem_powersetCard, card_smul', ← smul_inter', card_smul']
      exact ⟨⟨subset_univ _, hZ.1.2⟩, hZ.2⟩
    · intro Z hZ
      rw [mem_filter, mem_powersetCard] at hZ
      rw [hS, mem_filter, mem_powersetCard, card_smul']
      refine ⟨⟨subset_univ _, hZ.1.2⟩, ?_⟩
      rw [← hZ.2, ← card_smul' π, smul_inter', smul_inv_smul]
  rw [avg_congr e1, avg_comm]
  have hQ : Q ∈ S := by rw [hS, mem_filter, mem_powersetCard]; exact ⟨⟨subset_univ _, rfl⟩, rfl⟩
  rw [← expect_const ⟨Q, hQ⟩ (avg M 0 fun π => φ (π • P) (π • Q))]
  refine expect_congr rfl fun Z hZ => ?_
  rw [hS, mem_filter, mem_powersetCard] at hZ
  obtain ⟨g, hg⟩ := exists_perm (κ := Prop × Prop) (fun x => (x ∈ P, x ∈ Q)) (fun x => (x ∈ P, x ∈ Z)) (by
    have key : ∀ Y : Finset (Fin M), Y.card = Q.card → (P ∩ Y).card = (P ∩ Q).card → ∀ i : Prop × Prop,
        (univ.filter fun x : Fin M => ((x ∈ P, x ∈ Y) : Prop × Prop) = i).card =
          if i.1 then (if i.2 then (P ∩ Q).card else P.card - (P ∩ Q).card) else
            (if i.2 then Q.card - (P ∩ Q).card else (univ : Finset (Fin M)).card - (P ∪ Q).card) := by
      intro Y h1 h2 ⟨p, q⟩
      have h3 := card_sdiff_add_card_inter P Y
      have h4 := card_sdiff_add_card_inter Y P
      have h5 := card_union_add_card_inter P Y
      have h6 := card_union_add_card_inter P Q
      have h7 := card_compl (P ∪ Y)
      rw [inter_comm Y P] at h4
      by_cases hp : p <;> by_cases hq : q <;> simp only [Prod.mk.injEq, eq_iff_iff, hp, hq, iff_true, iff_false, ite_true, ite_false]
      · rw [← h2]; congr 1; ext x; simp
      · rw [show (univ.filter fun x => x ∈ P ∧ x ∉ Y) = P \ Y by ext x; simp]; omega
      · rw [show (univ.filter fun x => x ∉ P ∧ x ∈ Y) = Y \ P by ext x; simp [and_comm]]; omega
      · rw [show (univ.filter fun x => x ∉ P ∧ x ∉ Y) = (P ∪ Y)ᶜ by ext x; simp, h7, ← card_univ]; omega
    intro i; rw [key Q rfl rfl i, key Z hZ.1.2 hZ.2 i])
  have g1 : g • P = P := by
    ext x; obtain ⟨y, rfl⟩ := g.surjective x
    have := congrArg Prod.fst (hg y); rw [mem_smul']; simpa using this.symm
  have g2 : g • Q = Z := by
    ext x; obtain ⟨y, rfl⟩ := g.surjective x
    have := congrArg Prod.snd (hg y); rw [mem_smul']; simpa using this.symm
  rw [← avg_mul_right (all_mem g) fun π => φ (π • P) (π • Q)]
  exact avg_congr fun π _ => by rw [mul_smul, mul_smul, g1, g2]

/-- one side: disjoint lists against lists with one common label -/
theorem list_side {p₁ : ℝ} (hp : 0 < p₁) (hM : 0 < M) {P Q Q₁ : Finset (Fin M)} (hd : Disjoint P Q) (h1 : (P ∩ Q₁).card = 1)
    (hc : Q₁.card = Q.card) (hP : p₁ * M ≤ P.card) (hQ : p₁ * M ≤ Q.card) (hs : (P.card : ℝ) + Q.card + p₁ * M ≤ M)
    (u v : Finset (Fin M) → ℝ) :
    |avg M 0 (fun π => u (π • P) * (v (π • Q) - v (π • Q₁)))| ≤
      1 / (p₁ ^ 4 * M) * (√(avg M 0 fun π => u (π • P) ^ 2) * √(avg M 0 fun π => v (π • Q) ^ 2)) := by
  classical
  have e1 : avg M 0 (fun π => u (π • P) * v (π • Q)) = avg M 0 fun π => u (π • P) * Lev.dis univ Q.card v (π • P) := by
    rw [avg_two_sets P Q fun X Z => u X * v Z]
    refine avg_congr fun π _ => ?_
    rw [← mul_expect, Lev.dis_apply]
    congr 2
    ext Z
    rw [disjoint_iff_inter_eq_empty.mp hd, card_empty, mem_filter, card_eq_zero, mem_powersetCard, mem_powersetCard,
      ← disjoint_iff_inter_eq_empty, subset_sdiff, disjoint_comm]
    tauto
  have e2 : avg M 0 (fun π => u (π • P) * v (π • Q₁)) = avg M 0 fun π => u (π • P) * Lev.one univ Q.card v (π • P) := by
    rw [avg_two_sets P Q₁ fun X Z => u X * v Z]
    refine avg_congr fun π _ => ?_
    rw [← mul_expect, Lev.one_apply, h1, hc]
  have e3 : avg M 0 (fun π => u (π • P) * (v (π • Q) - v (π • Q₁))) =
      avg M 0 fun π => u (π • P) * (-(Lev.one univ Q.card v (π • P) - Lev.dis univ Q.card v (π • P))) := by
    simp only [mul_sub, neg_sub, avg_sub, e1, e2]
  have cu : (univ : Finset (Fin M)).card = M := by simp
  have key := Lev.one_sub_dis (I := (univ : Finset (Fin M))) (A := P.card) (B := Q.card) hp (by rw [cu]; exact hP) (by rw [cu]; exact hQ)
    (by rw [cu]; exact hM) (by rw [cu]; exact hs) v
  simp only [Lev.ms_apply] at key
  rw [cu, ← avg_card P (fun X => (Lev.one univ Q.card v X - Lev.dis univ Q.card v X) ^ 2), ← avg_card Q (fun X => v X ^ 2)] at key
  have k0 : 0 ≤ 1 / (p₁ ^ 4 * (M : ℝ)) := by positivity
  have key' := Real.sqrt_le_sqrt key
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k0] at key'
  rw [e3, abs_le']
  have s0 := Real.sqrt_nonneg (avg M 0 fun π => u (π • P) ^ 2)
  constructor
  · refine (avg_mul_le_sqrt _ _).trans ?_
    simp only [neg_sq]
    calc _ ≤ √(avg M 0 fun π => u (π • P) ^ 2) * (1 / (p₁ ^ 4 * (M : ℝ)) * √(avg M 0 fun π => v (π • Q) ^ 2)) := by gcongr
      _ = _ := by ring
  · rw [show -avg M 0 (fun π => u (π • P) * (-(Lev.one univ Q.card v (π • P) - Lev.dis univ Q.card v (π • P)))) =
      avg M 0 fun π => u (π • P) * (Lev.one univ Q.card v (π • P) - Lev.dis univ Q.card v (π • P)) by
        rw [← neg_one_mul, ← avg_mul]; congr 1; funext π; ring]
    refine (avg_mul_le_sqrt _ _).trans ?_
    calc _ ≤ √(avg M 0 fun π => u (π • P) ^ 2) * (1 / (p₁ ^ 4 * (M : ℝ)) * √(avg M 0 fun π => v (π • Q) ^ 2)) := by gcongr
      _ = _ := by ring

/-! ## Weighted designations -/

/-- the mean with weights `ω` on the designations and independent uniform orders of the free labels of the two sides -/
noncomputable def Ew (M M' : ℕ) {Δ : Type*} [Fintype Δ] (ω : Δ → ℝ) (Φ : Δ → Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → ℝ) : ℝ :=
  ∑ δ, ω δ * avg M 0 fun π => avg M' 0 fun π' => Φ δ π π'

section Ew
variable {Δ : Type*} [Fintype Δ] {ω : Δ → ℝ} {Φ Ψ : Δ → Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → ℝ}

theorem Ew_mono (h0 : ∀ δ, 0 ≤ ω δ) (h : ∀ δ, ω δ ≠ 0 → ∀ π π', Φ δ π π' ≤ Ψ δ π π') : Ew M M' ω Φ ≤ Ew M M' ω Ψ := by
  refine sum_le_sum fun δ _ => ?_
  by_cases hδ : ω δ = 0
  · simp [hδ]
  · exact mul_le_mul_of_nonneg_left (avg_mono fun π _ => avg_mono fun π' _ => h δ hδ π π') (h0 δ)

theorem Ew_congr (h : ∀ δ π π', Φ δ π π' = Ψ δ π π') : Ew M M' ω Φ = Ew M M' ω Ψ := by
  unfold Ew; simp only [h]

theorem Ew_add : Ew M M' ω (fun δ π π' => Φ δ π π' + Ψ δ π π') = Ew M M' ω Φ + Ew M M' ω Ψ := by
  unfold Ew; simp only [avg_add, mul_add, sum_add_distrib]

theorem Ew_sub : Ew M M' ω (fun δ π π' => Φ δ π π' - Ψ δ π π') = Ew M M' ω Φ - Ew M M' ω Ψ := by
  unfold Ew; simp only [avg_sub, mul_sub, sum_sub_distrib]

theorem Ew_mul (c : ℝ) : Ew M M' ω (fun δ π π' => c * Φ δ π π') = c * Ew M M' ω Φ := by
  unfold Ew; simp only [avg_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem Ew_sum {ι : Type*} (s : Finset ι) (Φ : ι → Δ → Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → ℝ) :
    Ew M M' ω (fun δ π π' => ∑ i ∈ s, Φ i δ π π') = ∑ i ∈ s, Ew M M' ω (Φ i) := by
  unfold Ew; simp only [avg_sum, mul_sum]; exact sum_comm

theorem Ew_nonneg (h0 : ∀ δ, 0 ≤ ω δ) (h : ∀ δ π π', 0 ≤ Φ δ π π') : 0 ≤ Ew M M' ω Φ :=
  sum_nonneg fun δ _ => mul_nonneg (h0 δ) (avg_nonneg fun π _ => avg_nonneg fun π' _ => h δ π π')

/-- the law is invariant under fixed permutations of the positions -/
theorem Ew_move (g : Equiv.Perm (Fin M)) (g' : Equiv.Perm (Fin M')) :
    Ew M M' ω (fun δ π π' => Φ δ (π * g) (π' * g')) = Ew M M' ω Φ := by
  unfold Ew
  refine sum_congr rfl fun δ _ => ?_
  congr 1
  rw [avg_mul_right (all_mem g) fun π => avg M' 0 fun π' => Φ δ π (π' * g')]
  exact avg_congr fun π _ => avg_mul_right (all_mem g') fun π' => Φ δ π π'

/-- moving the next list by one position -/
theorem list_le (h0 : ∀ δ, 0 ≤ ω δ) {p₁ : ℝ} (hp : 0 < p₁) (hM : 0 < M) {P Q Q₁ : Finset (Fin M)} (hd : Disjoint P Q)
    (h1 : (P ∩ Q₁).card = 1) (hc : Q₁.card = Q.card) (hP : p₁ * M ≤ P.card) (hQ : p₁ * M ≤ Q.card)
    (hs : (P.card : ℝ) + Q.card + p₁ * M ≤ M) {P' Q' Q₁' : Finset (Fin M')} (hd' : Disjoint P' Q') (hd₁ : Disjoint P' Q₁')
    (hc' : Q₁'.card = Q'.card) (U V : Δ → Finset (Fin M) → Finset (Fin M') → ℝ) :
    |Ew M M' ω (fun δ π π' => U δ (π • P) (π' • P') * (V δ (π • Q) (π' • Q') - V δ (π • Q₁) (π' • Q₁')))| ≤
      1 / (p₁ ^ 4 * M) * (√(Ew M M' ω fun δ π π' => U δ (π • P) (π' • P') ^ 2) * √(Ew M M' ω fun δ π π' => V δ (π • Q) (π' • Q') ^ 2)) := by
  classical
  set κ := 1 / (p₁ ^ 4 * (M : ℝ)) with hκ
  have k0 : 0 ≤ κ := by positivity
  obtain ⟨g, hg⟩ := exists_perm (κ := Prop × Prop) (fun x => (x ∈ P', x ∈ Q')) (fun x => (x ∈ P', x ∈ Q₁')) (by
    have key : ∀ Y : Finset (Fin M'), Disjoint P' Y → Y.card = Q'.card → ∀ i : Prop × Prop,
        (univ.filter fun x : Fin M' => ((x ∈ P', x ∈ Y) : Prop × Prop) = i).card =
          if i.1 then (if i.2 then 0 else P'.card) else (if i.2 then Q'.card else (univ : Finset (Fin M')).card - (P'.card + Q'.card)) := by
      intro Y h1 h2 ⟨p, q⟩
      have h5 := card_union_of_disjoint h1
      have h7 := card_compl (P' ∪ Y)
      by_cases hp : p <;> by_cases hq : q <;> simp only [Prod.mk.injEq, eq_iff_iff, hp, hq, iff_true, iff_false, ite_true, ite_false]
      · rw [card_eq_zero, filter_eq_empty_iff]; exact fun x _ h => disjoint_left.mp h1 h.1 h.2
      · congr 1; ext x; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => h.1, fun h => ⟨h, disjoint_left.mp h1 h⟩⟩
      · rw [← h2]; congr 1; ext x; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨disjoint_right.mp h1 h, h⟩⟩
      · rw [show (univ.filter fun x => x ∉ P' ∧ x ∉ Y) = (P' ∪ Y)ᶜ by ext x; simp, h7, ← card_univ]; omega
    intro i; rw [key Q' hd' rfl i, key Q₁' hd₁ hc' i])
  have g1 : g • P' = P' := by
    ext x; obtain ⟨y, rfl⟩ := g.surjective x
    have := congrArg Prod.fst (hg y); rw [mem_smul']; simpa using this.symm
  have g2 : g • Q' = Q₁' := by
    ext x; obtain ⟨y, rfl⟩ := g.surjective x
    have := congrArg Prod.snd (hg y); rw [mem_smul']; simpa using this.symm
  -- on the outside the two lists have the same law
  have step : Ew M M' ω (fun δ π π' => U δ (π • P) (π' • P') * (V δ (π • Q) (π' • Q') - V δ (π • Q₁) (π' • Q₁'))) =
      ∑ δ, ω δ * avg M' 0 fun π' => avg M 0 fun π => U δ (π • P) (π' • P') * (V δ (π • Q) (π' • Q') - V δ (π • Q₁) (π' • Q')) := by
    have e : Ew M M' ω (fun δ π π' => U δ (π • P) (π' • P') * V δ (π • Q₁) (π' • Q₁')) =
        Ew M M' ω fun δ π π' => U δ (π • P) (π' • P') * V δ (π • Q₁) (π' • Q') := by
      rw [← Ew_move (Φ := fun δ π π' => U δ (π • P) (π' • P') * V δ (π • Q₁) (π' • Q')) (1 : Equiv.Perm (Fin M)) g]
      exact Ew_congr fun δ π π' => by rw [mul_one, mul_smul, mul_smul, g1, g2]
    simp only [mul_sub]
    rw [Ew_sub, e, ← Ew_sub]
    unfold Ew
    exact sum_congr rfl fun δ _ => by rw [avg_comm']
  rw [step]
  have b1 : ∀ δ, |avg M' 0 fun π' => avg M 0 fun π => U δ (π • P) (π' • P') * (V δ (π • Q) (π' • Q') - V δ (π • Q₁) (π' • Q'))| ≤
      κ * (√(avg M 0 fun π => avg M' 0 fun π' => U δ (π • P) (π' • P') ^ 2) *
        √(avg M 0 fun π => avg M' 0 fun π' => V δ (π • Q) (π' • Q') ^ 2)) := fun δ => by
    refine (abs_avg_le _).trans ?_
    refine (avg_mono fun π' _ => list_side hp hM hd h1 hc hP hQ hs (fun X => U δ X (π' • P')) fun X => V δ X (π' • Q')).trans ?_
    rw [avg_mul]
    refine mul_le_mul_of_nonneg_left ((avg_mul_le_sqrt _ _).trans_eq ?_) k0
    have sw : ∀ Φ : Equiv.Perm (Fin M) → Equiv.Perm (Fin M') → ℝ,
        √(avg M' 0 fun π' => √(avg M 0 fun π => Φ π π' ^ 2) ^ 2) = √(avg M 0 fun π => avg M' 0 fun π' => Φ π π' ^ 2) := fun Φ =>
      congrArg Real.sqrt ((avg_congr fun π' _ => Real.sq_sqrt (avg_nonneg fun _ _ => sq_nonneg _)).trans (avg_comm' _).symm)
    rw [sw fun π π' => U δ (π • P) (π' • P'), sw fun π π' => V δ (π • Q) (π' • Q')]
  calc _ ≤ ∑ δ, |ω δ * avg M' 0 fun π' => avg M 0 fun π => U δ (π • P) (π' • P') * (V δ (π • Q) (π' • Q') - V δ (π • Q₁) (π' • Q'))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ δ, κ * (√(ω δ * avg M 0 fun π => avg M' 0 fun π' => U δ (π • P) (π' • P') ^ 2) *
        √(ω δ * avg M 0 fun π => avg M' 0 fun π' => V δ (π • Q) (π' • Q') ^ 2)) := by
        refine sum_le_sum fun δ _ => ?_
        rw [abs_mul, abs_of_nonneg (h0 δ), Real.sqrt_mul (h0 δ), Real.sqrt_mul (h0 δ)]
        refine (mul_le_mul_of_nonneg_left (b1 δ) (h0 δ)).trans_eq ?_
        have := Real.mul_self_sqrt (h0 δ)
        generalize √(avg M 0 fun π => avg M' 0 fun π' => U δ (π • P) (π' • P') ^ 2) = x
        generalize √(avg M 0 fun π => avg M' 0 fun π' => V δ (π • Q) (π' • Q') ^ 2) = y
        calc _ = κ * ((√(ω δ) * √(ω δ)) * (x * y)) := by rw [this]; ring
          _ = _ := by ring
    _ ≤ _ := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ k0
        exact Real.sum_sqrt_mul_sqrt_le _ (fun δ => mul_nonneg (h0 δ) (avg_nonneg fun _ _ => avg_nonneg fun _ _ => sq_nonneg _))
          fun δ => mul_nonneg (h0 δ) (avg_nonneg fun _ _ => avg_nonneg fun _ _ => sq_nonneg _)

end Ew
end Last.Greedy
