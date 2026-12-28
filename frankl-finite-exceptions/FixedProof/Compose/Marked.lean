module

public import FixedProof.Greedy.List
public import FixedProof.Scores.Orders
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! Two sets of positions with one common position `u`: the mean of `φ(first) ψ(second) c(label at u)`. The label at `u` is nearly
uniform in the first set, up to the influence of one label (Lemma 24 (d)). -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Comp
open Greedy Lev
variable {N : ℕ}

/-- the mean of `ψ` over the `(B+1)`-sets that meet `A` exactly in `u` -/
noncomputable def pin (B : ℕ) (ψ : Finset (Fin N) → ℝ) (A : Finset (Fin N)) (u : Fin N) : ℝ :=
  𝔼 W ∈ powersetCard B (univ \ A), ψ (insert u W)

/-- the sets that meet `A` in one label -/
theorem expect_meet_one {A : Finset (Fin N)} {B : ℕ} (F : Fin N → Finset (Fin N) → ℝ) (G : Finset (Fin N) → ℝ)
    (h : ∀ u ∈ A, ∀ W ∈ powersetCard B (univ \ A), G (insert u W) = F u W) :
    𝔼 Z ∈ (powersetCard (B + 1) (univ : Finset (Fin N))).filter (fun Z => (A ∩ Z).card = 1), G Z =
      𝔼 u ∈ A, 𝔼 W ∈ powersetCard B (univ \ A), F u W := by
  classical
  rw [expect_sigma_const (μ := fun _ => Finset (Fin N)) A (fun _ => powersetCard B (univ \ A)) (fun _ _ => rfl) fun p => F p.1 p.2]
  symm
  have key : ∀ u ∈ A, ∀ W ∈ powersetCard B (univ \ A), A ∩ insert u W = {u} := fun u hu W hW => by
    have h1 := (mem_powersetCard.mp hW).1
    ext x; simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h2, h3 | h3⟩
      · exact h3
      · exact absurd h2 (mem_sdiff.mp (h1 h3)).2
    · rintro rfl; exact ⟨hu, .inl rfl⟩
  refine expect_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_ ?_
  · rintro ⟨u, W⟩ hp
    rw [mem_sigma] at hp
    have h1 := mem_powersetCard.mp hp.2
    rw [mem_filter, mem_powersetCard, key u hp.1 W hp.2, card_singleton]
    refine ⟨⟨subset_univ _, ?_⟩, rfl⟩
    rw [card_insert_of_notMem fun h => (mem_sdiff.mp (h1.1 h)).2 hp.1, h1.2]
  · rintro ⟨u, W⟩ hp
    rw [mem_sigma] at hp
    exact (h u hp.1 W hp.2).symm
  · rintro ⟨u, W⟩ hp ⟨u', W'⟩ hp' he
    rw [mem_sigma] at hp hp'
    dsimp only at he
    have e1 : u = u' := by
      have := key u hp.1 W hp.2
      rw [he, key u' hp'.1 W' hp'.2] at this
      exact (singleton_injective this).symm
    subst e1
    have n1 : u ∉ W := fun h => (mem_sdiff.mp ((mem_powersetCard.mp hp.2).1 h)).2 hp.1
    have n2 : u ∉ W' := fun h => (mem_sdiff.mp ((mem_powersetCard.mp hp'.2).1 h)).2 hp.1
    have : W = W' := by rw [← erase_insert n1, he, erase_insert n2]
    rw [this]
  · intro Z hZ
    rw [mem_filter, mem_powersetCard, card_eq_one] at hZ
    obtain ⟨⟨_, h2⟩, u, h3⟩ := hZ
    have hu : u ∈ A ∩ Z := by rw [h3]; exact mem_singleton_self u
    rw [mem_inter] at hu
    refine ⟨⟨u, Z.erase u⟩, ?_, insert_erase hu.2⟩
    rw [mem_sigma, mem_powersetCard]
    refine ⟨hu.1, fun x hx => ?_, by rw [card_erase_of_mem hu.2, h2]; rfl⟩
    rw [mem_sdiff]
    refine ⟨mem_univ _, fun h => ?_⟩
    have : x ∈ A ∩ Z := mem_inter.mpr ⟨h, mem_of_mem_erase hx⟩
    rw [h3, mem_singleton] at this
    exact (mem_erase.mp hx).1 this

/-- the disjoint mean at `A` without `u` is a mixture -/
theorem dis_erase {A : Finset (Fin N)} {B : ℕ} (hB : B + 1 ≤ (univ \ A).card) {u : Fin N} (hu : u ∈ A) (ψ : Finset (Fin N) → ℝ) :
    ((univ \ A).card + 1 : ℝ) * (Lev.dis univ (B + 1) ψ (A.erase u) - Lev.dis univ (B + 1) ψ A) =
      (B + 1 : ℝ) * (pin B ψ A u - Lev.dis univ (B + 1) ψ A) := by
  classical
  have hn : u ∉ univ \ A := fun h => (mem_sdiff.mp h).2 hu
  have e1 : univ \ A.erase u = insert u (univ \ A) := by
    ext x; simp only [mem_sdiff, mem_univ, true_and, mem_erase, mem_insert, not_and]; tauto
  simp only [Lev.dis_apply, pin]
  set R := univ \ A with hR
  rw [e1, expect_eq_sum_div_card, expect_eq_sum_div_card (powersetCard (B + 1) R), expect_eq_sum_div_card (powersetCard B R),
    powersetCard_succ_insert hn, sum_union, sum_image, card_union_of_disjoint, card_image_of_injOn]
  · have c1 := card_powersetCard (B + 1) R
    have c2 := card_powersetCard B R
    have c3 := Nat.add_one_mul_choose_eq R.card B
    have c4 : (R.card + 1).choose (B + 1) = R.card.choose B + R.card.choose (B + 1) := Nat.choose_succ_succ _ _
    have p1 : (0 : ℝ) < R.card.choose (B + 1) := by exact_mod_cast Nat.choose_pos hB
    have p2 : (0 : ℝ) < R.card.choose B := by exact_mod_cast Nat.choose_pos (by omega)
    rw [c1, c2]
    rw [c4] at c3
    have c5 : ((R.card : ℝ) + 1) * R.card.choose B = (R.card.choose B + R.card.choose (B + 1)) * (B + 1) := by exact_mod_cast c3
    push_cast
    set s := ∑ x ∈ powersetCard (B + 1) R, ψ x
    set s' := ∑ x ∈ powersetCard B R, ψ (insert u x)
    set x := (R.card.choose (B + 1) : ℝ)
    set y := (R.card.choose B : ℝ)
    have p3 : 0 < x + y := by positivity
    have c6 : ((R.card : ℝ) + 1) = (y + x) * (B + 1) / y := by rw [eq_div_iff p2.ne']; exact c5
    rw [c6]; field_simp; ring
  · intro W hW W' hW' h
    have n1 : u ∉ W := fun h => hn ((mem_powersetCard.mp hW).1 h)
    have n2 : u ∉ W' := fun h => hn ((mem_powersetCard.mp hW').1 h)
    rw [← erase_insert n1, show insert u W = insert u W' from h, erase_insert n2]
  · rw [disjoint_left]; intro W hW hW'
    obtain ⟨W', _, rfl⟩ := mem_image.mp hW'
    exact hn ((mem_powersetCard.mp hW).1 (mem_insert_self _ _))
  · intro W hW W' hW' h
    have n1 : u ∉ W := fun h => hn ((mem_powersetCard.mp hW).1 h)
    have n2 : u ∉ W' := fun h => hn ((mem_powersetCard.mp hW').1 h)
    rw [← erase_insert n1, show insert u W = insert u W' from h, erase_insert n2]
  · rw [disjoint_left]; intro W hW hW'
    obtain ⟨W', _, rfl⟩ := mem_image.mp hW'
    exact hn ((mem_powersetCard.mp hW).1 (mem_insert_self _ _))

/-- a uniform set and a uniform label of it -/
theorem expect_erase {A : ℕ} (F : Finset (Fin N) → Fin N → ℝ) :
    𝔼 X ∈ powersetCard (A + 1) (univ : Finset (Fin N)), 𝔼 u ∈ X, F X u =
      𝔼 X ∈ powersetCard A (univ : Finset (Fin N)), 𝔼 u ∈ univ \ X, F (insert u X) u := by
  classical
  rw [expect_sigma_const (μ := fun _ => Fin N) (powersetCard (A + 1) (univ : Finset (Fin N))) (fun X => X)
      (fun X hX => (mem_powersetCard.mp hX).2) fun p => F p.1 p.2,
    expect_sigma_const (μ := fun _ => Fin N) (powersetCard A (univ : Finset (Fin N))) (fun X => univ \ X)
      (fun X hX => Lev.card_out hX) fun p => F (insert p.2 p.1) p.2]
  refine expect_nbij' (fun p => ⟨p.1.erase p.2, p.2⟩) (fun p => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨X, u⟩ h
    rw [mem_sigma, mem_powersetCard] at h
    rw [mem_sigma, mem_powersetCard]
    refine ⟨⟨subset_univ _, by rw [card_erase_of_mem h.2, h.1.2]; rfl⟩, ?_⟩
    simp
  · rintro ⟨X, u⟩ h
    rw [mem_sigma, mem_powersetCard, mem_sdiff] at h
    rw [mem_sigma, mem_powersetCard]
    exact ⟨⟨subset_univ _, by rw [card_insert_of_notMem h.2.2, h.1.2]⟩, mem_insert_self _ _⟩
  · rintro ⟨X, u⟩ h
    rw [mem_sigma] at h
    simp [insert_erase h.2]
  · rintro ⟨X, u⟩ h
    rw [mem_sigma, mem_sdiff] at h
    simp [erase_insert h.2.2]
  · rintro ⟨X, u⟩ h
    rw [mem_sigma] at h
    simp [insert_erase h.2]

theorem expect_abs_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) : |𝔼 i ∈ s, f i| ≤ 𝔼 i ∈ s, |f i| := by
  rw [abs_le]
  constructor
  · rw [neg_le, ← expect_neg_distrib]; exact expect_le_expect fun i _ => neg_le_abs _
  · exact expect_le_expect fun i _ => le_abs_self _

theorem expect_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) : (𝔼 i ∈ s, f i) ^ 2 ≤ 𝔼 i ∈ s, f i ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp
  have h1 : (0 : ℝ) < s.card := by exact_mod_cast h.card_pos
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, div_pow, div_le_div_iff₀ (by positivity) h1]
  have := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
  nlinarith

/-- **The marked label.** -/
theorem marked {p₁ : ℝ} (hp : 0 < p₁) {X Y Y' : Finset (Fin N)} {u : Fin N} (hN : 0 < N) (hu : X ∩ Y' = {u}) (hd : Disjoint X Y)
    (hc : Y'.card = Y.card) (hX : p₁ * N ≤ X.card) (hY : p₁ * N ≤ Y.card) (hs : (X.card : ℝ) + Y.card + p₁ * N ≤ N) {a : ℝ}
    {c : Fin N → ℝ} (ha : ∀ x, |c x| ≤ a) (φ ψ : Finset (Fin N) → ℝ) :
    |avg N 0 fun π => φ (π • X) * ψ (π • Y') * c (π u)| ≤
      √(avg N 0 fun π => φ (π • X) ^ 2) * (2 * a / (p₁ ^ 2 * √N) * √(avg N 0 fun π => ψ (π • Y) ^ 2) +
        1 / (p₁ * N) * √(avg N 0 fun π => ψ (π • Y) ^ 2 * (∑ x ∈ π • X, c x) ^ 2)) := by
  classical
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have pN : 0 < p₁ * N := by positivity
  have a0 : 0 ≤ a := (abs_nonneg _).trans (ha u)
  have x0 : (0 : ℝ) < X.card := by linarith
  have y0 : (0 : ℝ) < Y.card := by linarith
  obtain ⟨k, hk⟩ : ∃ k, X.card = k + 1 := ⟨X.card - 1, by
    have : 0 < X.card := by exact_mod_cast x0
    omega⟩
  obtain ⟨B, hB⟩ : ∃ B, Y.card = B + 1 := ⟨Y.card - 1, by
    have : 0 < Y.card := by exact_mod_cast y0
    omega⟩
  have cN : X.card + Y.card < N := by
    have : ((X.card + Y.card : ℕ) : ℝ) < N := by push_cast; linarith
    exact_mod_cast this
  have cu : (univ : Finset (Fin N)).card = N := by simp
  have cR : ∀ A ∈ powersetCard X.card (univ : Finset (Fin N)), (univ \ A).card = N - X.card := fun A hA => by rw [Lev.card_out hA, cu]
  set q : ℝ := ((N - X.card : ℕ) + 1 : ℝ) / (B + 1) with hq
  have B1 : ((B : ℝ) + 1) = Y.card := by rw [hB]; push_cast; ring
  have q0 : 0 ≤ q := by positivity
  have q1 : q ≤ 1 / p₁ := by
    rw [hq, B1, div_le_div_iff₀ y0 hp, one_mul]
    have : ((N - X.card : ℕ) + 1 : ℝ) ≤ N := by exact_mod_cast (by omega : N - X.card + 1 ≤ N)
    nlinarith
  let θ : Finset (Fin N) → ℝ := Lev.dis univ (B + 1) ψ
  -- the law of the pair
  have s1 : (avg N 0 fun π => φ (π • X) * ψ (π • Y') * c (π u)) =
      𝔼 A ∈ powersetCard X.card (univ : Finset (Fin N)), φ A * 𝔼 v ∈ A, c v * pin B ψ A v := by
    have e1 : (avg N 0 fun π => φ (π • X) * ψ (π • Y') * c (π u)) =
        avg N 0 fun π => (fun A Z => φ A * ψ Z * ∑ x ∈ A ∩ Z, c x) (π • X) (π • Y') := avg_congr fun π _ => by
      dsimp only
      rw [← smul_inter', hu, show π • ({u} : Finset (Fin N)) = {π u} by rw [smul_eq, image_singleton], sum_singleton]
    rw [e1, avg_two_sets X Y' fun A Z => φ A * ψ Z * ∑ x ∈ A ∩ Z, c x, hu, card_singleton, hc, hB,
      ← avg_card X fun A => φ A * 𝔼 v ∈ A, c v * pin B ψ A v]
    refine avg_congr fun π _ => ?_
    have cA : (univ \ π • X).card = N - X.card := by rw [card_sdiff_of_subset (subset_univ _), card_smul', cu]
    rw [expect_meet_one (fun v W => φ (π • X) * (c v * ψ (insert v W))) _ fun v hv W hW => ?_]
    · simp only [pin, ← mul_expect]
    · have : π • X ∩ insert v W = {v} := by
        ext x; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h2, h3 | h3⟩
          · exact h3
          · exact absurd h2 (mem_sdiff.mp ((mem_powersetCard.mp hW).1 h3)).2
        · rintro rfl; exact ⟨hv, .inl rfl⟩
      rw [this, sum_singleton]; ring
  have s2 : ∀ A ∈ powersetCard X.card (univ : Finset (Fin N)), ∀ v ∈ A, pin B ψ A v = θ A + q * (θ (A.erase v) - θ A) := fun A hA v hv => by
    have := dis_erase (A := A) (B := B) (by rw [cR A hA]; omega) hv ψ
    rw [cR A hA] at this
    have hb : (0 : ℝ) < B + 1 := by positivity
    simp only [θ, hq]
    field_simp
    linarith
  -- pointwise
  have s3 : ∀ A ∈ powersetCard X.card (univ : Finset (Fin N)), |𝔼 v ∈ A, c v * pin B ψ A v| ≤
      a / p₁ * √(𝔼 v ∈ A, (θ (A.erase v) - θ A) ^ 2) + 1 / (p₁ * N) * |θ A * ∑ x ∈ A, c x| := fun A hA => by
    have cA := (mem_powersetCard.mp hA).2
    have nA : A.Nonempty := card_pos.mp (by omega)
    have e : 𝔼 v ∈ A, c v * pin B ψ A v = q * 𝔼 v ∈ A, c v * (θ (A.erase v) - θ A) + (θ A * ∑ x ∈ A, c x) / X.card := by
      rw [← cA, mul_div_assoc, ← expect_eq_sum_div_card, mul_expect, mul_expect, ← expect_add_distrib]
      exact expect_congr rfl fun v hv => by rw [s2 A hA v hv]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg q0]
      have h1 : |𝔼 v ∈ A, c v * (θ (A.erase v) - θ A)| ≤ a * √(𝔼 v ∈ A, (θ (A.erase v) - θ A) ^ 2) := by
        refine (expect_abs_le _ _).trans ?_
        calc _ ≤ 𝔼 v ∈ A, a * |θ (A.erase v) - θ A| := expect_le_expect fun v _ => by rw [abs_mul]; gcongr; exact ha v
          _ = a * 𝔼 v ∈ A, |θ (A.erase v) - θ A| := (mul_expect _ _ _).symm
          _ ≤ _ := by
            gcongr
            apply Real.le_sqrt_of_sq_le
            refine (expect_sq_le _ _).trans_eq ?_
            simp only [sq_abs]
      calc _ ≤ 1 / p₁ * (a * √(𝔼 v ∈ A, (θ (A.erase v) - θ A) ^ 2)) := by gcongr
        _ = _ := by ring
    · rw [abs_div, Nat.abs_cast, div_eq_mul_one_div, mul_comm]; gcongr
  -- the mean squares
  have s4 : 𝔼 A ∈ powersetCard X.card (univ : Finset (Fin N)), 𝔼 v ∈ A, (θ (A.erase v) - θ A) ^ 2 ≤
      2 / (p₁ ^ 2 * N) * avg N 0 fun π => ψ (π • Y) ^ 2 := by
    have h1 := Lev.prefix_incr (I := (univ : Finset (Fin N))) (A := k) (B := B + 1) hp (by rw [cu]; rw [hk] at hX; exact_mod_cast hX)
      (by rw [cu]; exact hN) (by rw [cu]; rw [hk, hB] at hs; push_cast at hs ⊢; linarith) ψ 0
    rw [avg_card Y fun Z => ψ Z ^ 2, hB]
    simp only [sub_zero, cu] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [hk, expect_erase]
    refine expect_congr rfl fun A _ => expect_congr rfl fun v hv => ?_
    rw [erase_insert (mem_sdiff.mp hv).2]; simp only [θ]; ring
  have s5 : 𝔼 A ∈ powersetCard X.card (univ : Finset (Fin N)), (θ A * ∑ x ∈ A, c x) ^ 2 ≤
      avg N 0 fun π => ψ (π • Y) ^ 2 * (∑ x ∈ π • X, c x) ^ 2 := by
    rw [avg_two_sets X Y fun A Z => ψ Z ^ 2 * (∑ x ∈ A, c x) ^ 2, ← avg_card X]
    refine avg_mono fun π _ => ?_
    rw [mul_pow, ← expect_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine (expect_sq_le _ _).trans_eq ?_
    congr 1
    ext Z
    rw [disjoint_iff_inter_eq_empty.mp hd, card_empty, mem_filter, card_eq_zero, mem_powersetCard, mem_powersetCard,
      ← disjoint_iff_inter_eq_empty, subset_sdiff, disjoint_comm, hB]
    tauto
  rw [s1, avg_card X fun A => φ A ^ 2]
  set Φ := 𝔼 A ∈ powersetCard X.card (univ : Finset (Fin N)), φ A ^ 2
  have cs : ∀ F : Finset (Fin N) → ℝ, (𝔼 A ∈ powersetCard X.card (univ : Finset (Fin N)), |φ A| * F A) ≤
      √Φ * √(𝔼 A ∈ powersetCard X.card (univ : Finset (Fin N)), F A ^ 2) := fun F => by
    rw [← Real.sqrt_mul (expect_nonneg fun _ _ => sq_nonneg _)]
    apply Real.le_sqrt_of_sq_le
    have := expect_mul_sq_le (powersetCard X.card (univ : Finset (Fin N))) (fun A => |φ A|) F
    simpa only [sq_abs] using this
  calc _ ≤ 𝔼 A ∈ powersetCard X.card (univ : Finset (Fin N)), |φ A| *
        (a / p₁ * √(𝔼 v ∈ A, (θ (A.erase v) - θ A) ^ 2) + 1 / (p₁ * N) * |θ A * ∑ x ∈ A, c x|) := by
        refine (expect_abs_le _ _).trans (expect_le_expect fun A hA => ?_)
        rw [abs_mul]; gcongr; exact s3 A hA
    _ = a / p₁ * 𝔼 A ∈ powersetCard X.card (univ : Finset (Fin N)), |φ A| * √(𝔼 v ∈ A, (θ (A.erase v) - θ A) ^ 2) +
        1 / (p₁ * N) * 𝔼 A ∈ powersetCard X.card (univ : Finset (Fin N)), |φ A| * |θ A * ∑ x ∈ A, c x| := by
        rw [mul_expect, mul_expect, ← expect_add_distrib]; exact expect_congr rfl fun _ _ => by ring
    _ ≤ a / p₁ * (√Φ * √(2 / (p₁ ^ 2 * N) * avg N 0 fun π => ψ (π • Y) ^ 2)) +
        1 / (p₁ * N) * (√Φ * √(avg N 0 fun π => ψ (π • Y) ^ 2 * (∑ x ∈ π • X, c x) ^ 2)) := by
        gcongr
        · refine (cs _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
          refine le_trans (le_of_eq (expect_congr rfl fun A _ => ?_)) s4
          rw [Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
        · refine (cs _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
          simp only [sq_abs]; exact s5
    _ ≤ _ := by
        have h2 : √(2 / (p₁ ^ 2 * N)) ≤ 2 / (p₁ * √N) := by
          rw [Real.sqrt_le_left (by positivity), div_pow, mul_pow, Real.sq_sqrt N0.le]
          gcongr; norm_num
        rw [Real.sqrt_mul (by positivity)]
        have h3 := Real.sqrt_nonneg (avg N 0 fun π => ψ (π • Y) ^ 2)
        have h4 := Real.sqrt_nonneg Φ
        have h5 : a / p₁ * (√Φ * (√(2 / (p₁ ^ 2 * N)) * √(avg N 0 fun π => ψ (π • Y) ^ 2))) ≤
            a / p₁ * (√Φ * (2 / (p₁ * √N) * √(avg N 0 fun π => ψ (π • Y) ^ 2))) := by gcongr
        refine (add_le_add_left h5 _).trans_eq ?_
        have : √(N : ℝ) ≠ 0 := by positivity
        field_simp

end Last.Comp
