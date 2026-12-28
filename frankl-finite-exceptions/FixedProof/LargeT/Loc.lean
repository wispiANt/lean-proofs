module

public import FixedProof.LargeT.Tails

@[expose] public section

open Finset
namespace LargeT
variable {r : ℕ} {c : ℝ} {n t d v j : ℕ} {ρ a b w : ℝ}

/-- an exponentially small multiple of `unit ^ r` is a small part of the optimum -/
theorem small_part (r : ℕ) {c κ ε : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hε : 0 < ε) (C : ℝ) :
    ∃ T : ℕ, ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → T ≤ t →
      unit n t d ρ b ^ r * (C * Real.exp (-(κ * t))) ≤ ε / t * Om r n t d := by
  obtain ⟨κ₁, h1, T₁, hL⟩ := lower_bound r hc
  obtain ⟨T₂, h2, hA⟩ := absorb hκ (|C| / κ₁ ^ r) r hε
  refine ⟨max T₁ T₂, fun n t d ρ a b w P ht => ?_⟩
  have h3 := hL n t d ρ a b w P (le_trans (le_max_left _ _) ht)
  have h4 := hA t (le_trans (le_max_right _ _) ht)
  have hu := P.unit_pos
  have ht0 : (0:ℝ) < t := by have := P.t1'; linarith
  have s1 : √((t:ℝ) + 1) ^ r ≤ (t + 1) ^ r := by
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ _
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have s0 : 0 < √((t:ℝ) + 1) ^ r := by positivity
  have hE := Real.exp_pos (-(κ * t))
  calc unit n t d ρ b ^ r * (C * Real.exp (-(κ * t)))
      ≤ unit n t d ρ b ^ r * (|C| * Real.exp (-(κ * t))) := by gcongr; exact le_abs_self C
    _ = (κ₁ * unit n t d ρ b / √((t:ℝ) + 1)) ^ r * (|C| / κ₁ ^ r * √((t:ℝ) + 1) ^ r * Real.exp (-(κ * t))) := by
        rw [div_pow, mul_pow]; field_simp
    _ ≤ (κ₁ * unit n t d ρ b / √((t:ℝ) + 1)) ^ r * (|C| / κ₁ ^ r * (t + 1) ^ r * Real.exp (-(κ * t))) := by gcongr
    _ ≤ (κ₁ * unit n t d ρ b / √((t:ℝ) + 1)) ^ r * (ε / t) := by gcongr
    _ ≤ Om r n t d * (ε / t) := by gcongr
    _ = _ := mul_comm _ _

/-- the transversals with witness `v` -/
def Fw (t v : ℕ) (D : Fin r → Finset (Finset ℕ)) : Finset (Fin r → Finset ℕ) :=
  (Fintype.piFinset D).filter fun A => ∑ i, sz v (A i) + t ≤ v

theorem mem_Fw {D : Fin r → Finset (Finset ℕ)} {A : Fin r → Finset ℕ} :
    A ∈ Fw t v D ↔ (∀ i, A i ∈ D i) ∧ ∑ i, sz v (A i) + t ≤ v := by
  simp [Fw, Fintype.mem_piFinset]

/-- few transversals have a witness far from `w` -/
theorem far_total (r : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ C κ : ℝ, 0 < κ ∧
    ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → ∀ D : Fin r → Finset (Finset ℕ), (∀ i, D i ⊆ Cn n d) →
    ∀ Q : Finset (Fin r → Finset ℕ), (∀ A ∈ Q, (∀ i, A i ∈ D i) ∧ ∃ v ≤ n, ∑ i, sz v (A i) + t ≤ v ∧ ε * t < |(v:ℝ) - w|) →
    (Q.card : ℝ) ≤ unit n t d ρ b ^ r * (C * Real.exp (-(κ * t))) := by
  obtain ⟨C, κ, hC, hκ, h⟩ := tail_far r hc hε hε1
  obtain ⟨S, hS, hS2⟩ := sum_exp_le hκ
  refine ⟨C * S, κ, hκ, fun n t d ρ a b w P D hD Q hQ => ?_⟩
  classical
  have hsub : Q ⊆ ((range (n+1)).filter fun v : ℕ => ε * t < |(v:ℝ) - w|).biUnion fun v => Fw t v D := by
    intro A hA
    obtain ⟨h1, v, h2, h3, h4⟩ := hQ A hA
    exact mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_range.mpr (by omega), h4⟩, mem_Fw.mpr ⟨h1, h3⟩⟩
  have hu := P.unit_pos
  calc (Q.card : ℝ) ≤ ((((range (n+1)).filter fun v : ℕ => ε * t < |(v:ℝ) - w|).biUnion fun v => Fw t v D).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ ∑ v ∈ (range (n+1)).filter fun v : ℕ => ε * t < |(v:ℝ) - w|, ((Fw t v D).card : ℝ) := by
        rw [← Nat.cast_sum]; exact Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ v ∈ (range (n+1)).filter fun v : ℕ => ε * t < |(v:ℝ) - w|,
          unit n t d ρ b ^ r * (C * Real.exp (-(κ * t))) * Real.exp (-(κ * v)) := by
        refine sum_le_sum fun v hv => ?_
        obtain ⟨h1, h2⟩ := mem_filter.mp hv
        refine (h n t d ρ a b w P v (by have := mem_range.mp h1; omega) ?_ (Fw t v D)
          (fun A hA i => hD i ((mem_Fw.mp hA).1 i)) (fun A hA => (mem_Fw.mp hA).2)).trans (le_of_eq ?_)
        · rcases lt_abs.mp h2 with h | h
          · right; linarith
          · left; linarith
        · rw [show -(κ * ((v:ℝ) + t)) = -(κ * t) + -(κ * v) by ring, Real.exp_add]; ring
    _ ≤ unit n t d ρ b ^ r * (C * Real.exp (-(κ * t))) * S := by
        rw [← mul_sum]; gcongr; exact hS2 _
    _ = _ := by ring

theorem near_dev (r : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ C κ : ℝ, 0 < κ ∧
    ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → ∀ D : Fin r → Finset (Finset ℕ), (∀ i, D i ⊆ Cn n d) → ∀ i₀ : Fin r,
    ∀ Q : Finset (Fin r → Finset ℕ), (∀ A ∈ Q, (∀ i, A i ∈ D i) ∧ ∃ v ≤ n, ∑ i, sz v (A i) + t ≤ v ∧
      (v:ℝ) ≤ w + ε * t ∧ ε * t ≤ |(sz v (A i₀) : ℝ) - a * v|) →
    (Q.card : ℝ) ≤ unit n t d ρ b ^ r * (C * Real.exp (-(κ * t))) := by
  obtain ⟨C, κ, hC, hκ, h⟩ := tail_dev r hc hε hε1
  obtain ⟨S, hS, hS2⟩ := sum_exp_le hκ
  refine ⟨C * S * 2, κ, hκ, fun n t d ρ a b w P D hD i₀ Q hQ => ?_⟩
  classical
  let G : ℝ → ℕ → Finset (Fin r → Finset ℕ) := fun σ v =>
    (Fw t v D).filter fun A => ε * t ≤ σ * ((sz v (A i₀) : ℝ) - a * v)
  let I := (range (n+1)).filter fun v : ℕ => (v:ℝ) ≤ w + ε * t
  have hsub : Q ⊆ I.biUnion fun v => G 1 v ∪ G (-1) v := by
    intro A hA
    obtain ⟨h1, v, h2, h3, h4, h5⟩ := hQ A hA
    refine mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_range.mpr (by omega), h4⟩, ?_⟩
    rcases le_abs.mp h5 with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Fw.mpr ⟨h1, h3⟩, by rwa [one_mul]⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Fw.mpr ⟨h1, h3⟩, by rwa [neg_one_mul]⟩)
  have hu := P.unit_pos
  have hG : ∀ v ∈ I, ∀ σ : ℝ, |σ| = 1 → ((G σ v).card : ℝ) ≤
      unit n t d ρ b ^ r * (C * Real.exp (-(κ * t))) * Real.exp (-(κ * v)) := fun v hv σ hσ => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hv
    refine (h n t d ρ a b w P v (by have := mem_range.mp h1; omega) h2 i₀ σ hσ (G σ v)
      (fun A hA i => hD i ((mem_Fw.mp (mem_filter.mp hA).1).1 i)) (fun A hA => (mem_Fw.mp (mem_filter.mp hA).1).2)
      fun A hA => (mem_filter.mp hA).2).trans (le_of_eq ?_)
    rw [show -(κ * ((v:ℝ) + t)) = -(κ * t) + -(κ * v) by ring, Real.exp_add]; ring
  calc (Q.card : ℝ) ≤ ((I.biUnion fun v => G 1 v ∪ G (-1) v).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ ∑ v ∈ I, (((G 1 v ∪ G (-1) v).card : ℕ) : ℝ) := by
        rw [← Nat.cast_sum]; exact Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ v ∈ I, unit n t d ρ b ^ r * (C * Real.exp (-(κ * t))) * 2 * Real.exp (-(κ * v)) := by
        refine sum_le_sum fun v hv => ?_
        have h1 : (((G 1 v ∪ G (-1) v).card : ℕ) : ℝ) ≤ (G 1 v).card + (G (-1) v).card := by
          exact_mod_cast card_union_le _ _
        have := hG v hv 1 abs_one
        have := hG v hv (-1) (by simp)
        linarith
    _ ≤ unit n t d ρ b ^ r * (C * Real.exp (-(κ * t))) * 2 * S := by
        rw [← mul_sum]; gcongr; exact hS2 _
    _ = _ := by ring

theorem near_high (r : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ C κ : ℝ, 0 < κ ∧
    ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → ∀ D : Fin r → Finset (Finset ℕ), (∀ i, D i ⊆ Cn n d) → ∀ i₀ : Fin r,
    ∀ Q : Finset (Fin r → Finset ℕ), (∀ A ∈ Q, (∀ i, A i ∈ D i) ∧ ∃ v ≤ n, ∑ i, sz v (A i) + t ≤ v ∧
      (v:ℝ) ≤ w + c * ε / 4 * t ∧ ∃ j ≤ n, w + ε * t ≤ (j:ℝ) ∧ r * sz j (A i₀) + t ≤ j) →
    (Q.card : ℝ) ≤ unit n t d ρ b ^ r * (C * Real.exp (-(κ * t))) := by
  obtain ⟨C, κ, hC, hκ, h⟩ := tail_high r hc hε hε1
  obtain ⟨S, hS, hS2⟩ := sum_exp_le hκ
  refine ⟨C * S * S, κ, hκ, fun n t d ρ a b w P D hD i₀ Q hQ => ?_⟩
  classical
  let G : ℕ × ℕ → Finset (Fin r → Finset ℕ) := fun q => (Fw t q.1 D).filter fun A => r * sz q.2 (A i₀) + t ≤ q.2
  let I := (range (n+1)).filter fun v : ℕ => (v:ℝ) ≤ w + c * ε / 4 * t
  let J := (range (n+1)).filter fun j : ℕ => w + ε * t ≤ (j:ℝ)
  have hsub : Q ⊆ (I ×ˢ J).biUnion G := by
    intro A hA
    obtain ⟨h1, v, h2, h3, h4, j, h5, h6, h7⟩ := hQ A hA
    exact mem_biUnion.mpr ⟨(v, j), mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), h4⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega), h6⟩⟩, mem_filter.mpr ⟨mem_Fw.mpr ⟨h1, h3⟩, h7⟩⟩
  have hu := P.unit_pos
  have hE := Real.exp_pos (-(κ * t))
  calc (Q.card : ℝ) ≤ (((I ×ˢ J).biUnion G).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ ∑ q ∈ I ×ˢ J, ((G q).card : ℝ) := by
        rw [← Nat.cast_sum]; exact Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ q ∈ I ×ˢ J, unit n t d ρ b ^ r * (C * Real.exp (-(κ * t))) * (Real.exp (-(κ * q.1)) * Real.exp (-(κ * q.2))) := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hv, hj⟩ := mem_product.mp hq
        obtain ⟨h1, h2⟩ := mem_filter.mp hv
        obtain ⟨h3, h4⟩ := mem_filter.mp hj
        refine (h n t d ρ a b w P q.1 (by have := mem_range.mp h1; omega) h2 q.2 (by have := mem_range.mp h3; omega) h4 i₀
          (G q) (fun A hA i => hD i ((mem_Fw.mp (mem_filter.mp hA).1).1 i))
          (fun A hA => (mem_Fw.mp (mem_filter.mp hA).1).2) fun A hA => (mem_filter.mp hA).2).trans (le_of_eq ?_)
        rw [show -(κ * ((q.1:ℝ) + t)) = -(κ * t) + -(κ * q.1) by ring, Real.exp_add]; ring
    _ = unit n t d ρ b ^ r * (C * Real.exp (-(κ * t))) *
        ((∑ v ∈ I, Real.exp (-(κ * v))) * ∑ j ∈ J, Real.exp (-(κ * j))) := by
        rw [← mul_sum, sum_mul_sum, sum_product]
    _ ≤ unit n t d ρ b ^ r * (C * Real.exp (-(κ * t))) * (S * S) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hS2 I) (hS2 J) ?_ hS.le) (by positivity)
        exact sum_nonneg fun _ _ => (Real.exp_pos _).le
    _ = _ := by ring

/-- an event of one row, seen in the transversals -/
theorem row_event {D : Fin r → Finset (Finset ℕ)} (i₀ : Fin r) {B : Finset (Finset ℕ)} {δ X : ℝ}
    (hX : 0 < X) (hD : X ≤ 2 * ∏ i, ((D i).card : ℝ))
    (h : ((Fintype.piFinset (Function.update D i₀ B)).card : ℝ) ≤ δ / 2 * X) (hδ : 0 ≤ δ) :
    (B.card : ℝ) ≤ δ * (D i₀).card := by
  rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ i₀), Function.update_self,
    prod_congr (s₁ := univ.erase i₀) rfl
      (fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)])] at h
  rw [← mul_prod_erase univ _ (mem_univ i₀)] at hD
  push_cast at h
  have h0 : 0 ≤ ∏ i ∈ univ.erase i₀, ((D i).card : ℝ) := prod_nonneg fun _ _ => by positivity
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1] at hD; linarith
  refine le_of_mul_le_mul_right ?_ h1
  calc _ ≤ δ / 2 * X := h
    _ ≤ δ / 2 * (2 * ((D i₀).card * ∏ i ∈ univ.erase i₀, ((D i).card : ℝ))) := by gcongr
    _ = _ := by ring

theorem mem_update {D : Fin r → Finset (Finset ℕ)} {i₀ : Fin r} {B : Finset (Finset ℕ)} (hB : B ⊆ D i₀)
    {A : Fin r → Finset ℕ} (hA : A ∈ Fintype.piFinset (Function.update D i₀ B)) : (∀ i, A i ∈ D i) ∧ A i₀ ∈ B := by
  have h := Fintype.mem_piFinset.mp hA
  have h0 : A i₀ ∈ B := by have := h i₀; rwa [Function.update_self] at this
  refine ⟨fun i => ?_, h0⟩
  by_cases hi : i = i₀
  · subst hi; exact hB h0
  · have := h i; rwa [Function.update_of_ne hi] at this

theorem sz_lip (i j : ℕ) (A : Finset ℕ) : |(sz i A : ℝ) - sz j A| ≤ |(i:ℝ) - j| := by
  wlog h : i ≤ j generalizing i j
  · rw [abs_sub_comm, abs_sub_comm (i:ℝ)]; exact this j i (by omega)
  have h1 := sz_mono h A
  have h2 := sz_le_add h A
  have h3 : (sz j A : ℝ) ≤ sz i A + (j - i) := by
    have : sz j A + i ≤ sz i A + j := by omega
    have : ((sz j A + i : ℕ) : ℝ) ≤ ((sz i A + j : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have h1 : (sz i A : ℝ) ≤ sz j A := by exact_mod_cast h1
  have h : (i:ℝ) ≤ j := by exact_mod_cast h
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

/-- **Proposition 7** -/
theorem loc (r : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ T : ℕ,
    ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w → T ≤ t → ∀ D : Fin r → Finset (Finset ℕ), Rows n t d D →
    (Om r n t d : ℝ) ≤ 2 * ∏ i, ((D i).card : ℝ) →
    (∃ A : Fin r → Finset ℕ, (∀ i, A i ∈ D i) ∧ ∀ v ≤ n, ∑ i, sz v (A i) + t ≤ v → |(v:ℝ) - w| ≤ ε * t) ∧
    (∀ i, ∀ j : ℕ, |(j:ℝ) - w| ≤ 2 * ε * t →
      (((D i).filter fun A => 5 * ε * t < |(sz j A : ℝ) - a * w|).card : ℝ) ≤ ε / t * (D i).card) ∧
    (∀ i, (((D i).filter fun A => ∃ j ≤ n, w + ε * t ≤ (j:ℝ) ∧ r * sz j A + t ≤ j).card : ℝ) ≤ ε / t * (D i).card) := by
  obtain ⟨T₀, h0⟩ := Om_pos r hc
  by_cases hc1 : c < 1
  swap
  · exact ⟨0, fun n t d ρ a b w P => absurd P.c1 hc1⟩
  have e0 : 0 < c * ε / 4 := by positivity
  have e1 : c * ε / 4 ≤ ε / 4 := by nlinarith
  obtain ⟨C₁, κ₁, k1, h1⟩ := far_total r hc e0 (by linarith)
  obtain ⟨C₂, κ₂, k2, h2⟩ := near_dev r hc e0 (by linarith)
  obtain ⟨C₃, κ₃, k3, h3⟩ := near_high r hc hε hε1
  obtain ⟨T₁, s1⟩ := small_part r hc k1 (show 0 < ε / 4 by positivity) C₁
  obtain ⟨T₂, s2⟩ := small_part r hc k2 (show 0 < ε / 4 by positivity) C₂
  obtain ⟨T₃, s3⟩ := small_part r hc k3 (show 0 < ε / 4 by positivity) C₃
  refine ⟨T₀ + T₁ + T₂ + T₃, fun n t d ρ a b w P ht D hD hO => ?_⟩
  have O0 := h0 n t d ρ a b w P (by omega)
  have s1 := s1 n t d ρ a b w P (by omega)
  have s2 := s2 n t d ρ a b w P (by omega)
  have s3 := s3 n t d ρ a b w P (by omega)
  have ht1 := P.t1'
  have ht0 : (0:ℝ) < t := by linarith
  have a0 := P.a0; have a13 := P.a13
  classical
  set far : (Fin r → Finset ℕ) → Prop := fun A => ∃ v ≤ n, ∑ i, sz v (A i) + t ≤ v ∧ c * ε / 4 * t < |(v:ℝ) - w| with hfar
  -- split a set of transversals into those with a far witness and the others
  have split : ∀ Q : Finset (Fin r → Finset ℕ), (∀ A ∈ Q, ∀ i, A i ∈ D i) → ∀ Y : ℝ,
      ((Q.filter fun A => ¬ far A).card : ℝ) ≤ Y → Y ≤ ε / 4 / t * Om r n t d →
      (Q.card : ℝ) ≤ ε / t / 2 * Om r n t d := by
    intro Q hQ Y hY hY2
    have e : (Q.card : ℝ) = (Q.filter far).card + (Q.filter fun A => ¬ far A).card := by
      exact_mod_cast (card_filter_add_card_filter_not far).symm
    have h4 := h1 n t d ρ a b w P D hD.1 (Q.filter far) fun A hA => ⟨hQ A (mem_filter.mp hA).1, (mem_filter.mp hA).2⟩
    rw [e]
    have : ε / t / 2 * (Om r n t d : ℝ) = ε / 4 / t * Om r n t d + ε / 4 / t * Om r n t d := by ring
    linarith
  have near : ∀ A : Fin r → Finset ℕ, (∀ i, A i ∈ D i) → ¬ far A →
      ∃ v ≤ n, ∑ i, sz v (A i) + t ≤ v ∧ |(v:ℝ) - w| ≤ c * ε / 4 * t := by
    intro A hA hf
    obtain ⟨v, h4, h5⟩ := hD.2 A hA
    refine ⟨v, h4, h5, ?_⟩
    by_contra h; push Not at h; exact hf ⟨v, h4, h5, h⟩
  have hδ : 0 ≤ ε / t := by positivity
  refine ⟨?_, fun i₀ j hj => ?_, fun i₀ => ?_⟩
  · by_contra hcon
    push Not at hcon
    have := h1 n t d ρ a b w P D hD.1 (Fintype.piFinset D) fun A hA => by
      have hA := Fintype.mem_piFinset.mp hA
      obtain ⟨v, h4, h5, h6⟩ := hcon A hA
      refine ⟨hA, v, h4, h5, lt_of_le_of_lt ?_ h6⟩
      gcongr; linarith
    rw [Fintype.card_piFinset] at this
    push_cast at this
    have h7 : ε / 4 / t * (Om r n t d : ℝ) ≤ 1 / 4 * Om r n t d := by
      have : ε / 4 / t ≤ 1 / 4 := by rw [div_le_iff₀ ht0]; linarith
      exact mul_le_mul_of_nonneg_right this O0.le
    linarith
  · refine row_event i₀ O0 hO ?_ hδ
    refine split _ (fun A hA => (mem_update (filter_subset _ _) hA).1) _ (h2 n t d ρ a b w P D hD.1 i₀ _ ?_) s2
    intro A hA
    obtain ⟨hA, hf⟩ := mem_filter.mp hA
    obtain ⟨g1, g2⟩ := mem_update (filter_subset _ _) hA
    obtain ⟨v, h4, h5, h6⟩ := near A g1 hf
    refine ⟨g1, v, h4, h5, by linarith [(abs_le.mp h6).2], ?_⟩
    have g3 := (mem_filter.mp g2).2
    have g4 := sz_lip j v (A i₀)
    have g5 : |(j:ℝ) - v| ≤ 2 * ε * t + c * ε / 4 * t := by
      have := abs_sub_le (j:ℝ) w v
      rw [abs_sub_comm w] at this; linarith
    have g6 : |a * (v - w)| ≤ c * ε / 4 * t := by
      rw [abs_mul, abs_of_pos a0]
      have := abs_nonneg ((v:ℝ) - w)
      nlinarith
    have g7 : (sz j (A i₀) : ℝ) - a * w = (sz j (A i₀) - sz v (A i₀)) + ((sz v (A i₀) - a * v) + a * (v - w)) := by ring
    rw [g7] at g3
    have g8 := abs_add_le ((sz j (A i₀) : ℝ) - sz v (A i₀)) ((sz v (A i₀) - a * v) + a * (v - w))
    have g9 := abs_add_le ((sz v (A i₀) : ℝ) - a * v) (a * (v - w))
    have : c * ε / 4 * t ≤ ε / 4 * t := by gcongr
    have : 0 < ε * t := by positivity
    linarith
  · refine row_event i₀ O0 hO ?_ hδ
    refine split _ (fun A hA => (mem_update (filter_subset _ _) hA).1) _ (h3 n t d ρ a b w P D hD.1 i₀ _ ?_) s3
    intro A hA
    obtain ⟨hA, hf⟩ := mem_filter.mp hA
    obtain ⟨g1, g2⟩ := mem_update (filter_subset _ _) hA
    obtain ⟨v, h4, h5, h6⟩ := near A g1 hf
    exact ⟨g1, v, h4, h5, by linarith [(abs_le.mp h6).2], (mem_filter.mp g2).2⟩

end LargeT
