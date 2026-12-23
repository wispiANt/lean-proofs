module

public import AbelianSquares.KatzTao
public import AbelianSquares.Nesting
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-! Any finite example for sums and differences gives gadgets. Coordinates are hashed by two random
linear maps modulo one prime. -/

namespace AbelianSquares

/-- A gadget from four functions with values below `p`: points `2 X₁`, `X₁ + X₂ + 2p`, `2 X₂ + 4p`
with heights `2 Y₁`, `Y₁ + Y₂`, `2 Y₂`. -/
lemma gadget_of_points {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : 1 ≤ p) (J : Finset ι)
    (X₁ X₂ Y₁ Y₂ : ι → ℕ)
    (hb : ∀ e ∈ J, X₁ e < p ∧ X₂ e < p ∧ Y₁ e < p ∧ Y₂ e < p)
    (h1 : ∀ e ∈ J, ∀ e' ∈ J, X₁ e = X₁ e' → Y₁ e = Y₁ e')
    (h2 : ∀ e ∈ J, ∀ e' ∈ J, X₂ e = X₂ e' → Y₂ e = Y₂ e')
    (h3 : ∀ e ∈ J, ∀ e' ∈ J, X₁ e + X₂ e = X₁ e' + X₂ e' → Y₁ e + Y₂ e = Y₁ e' + Y₂ e')
    (h4 : ∀ e ∈ J, ∀ e' ∈ J, (X₁ e : ℤ) - X₂ e = X₁ e' - X₂ e' →
      (Y₁ e : ℤ) - Y₂ e = Y₁ e' - Y₂ e' → e = e') :
    ∃ f S, Gadget f (6 * p) (2 * p) (2 * p) S ∧ S.card = J.card := by
  classical
  let W : ℕ → ℕ → Prop := fun t z => ∃ e ∈ J, (t = 2 * X₁ e ∧ z = 2 * Y₁ e) ∨
    (t = X₁ e + X₂ e + 2 * p ∧ z = Y₁ e + Y₂ e) ∨ (t = 2 * X₂ e + 4 * p ∧ z = 2 * Y₂ e)
  have hW : ∀ t z z', W t z → W t z' → z = z' := by
    rintro t z z' ⟨e, he, h⟩ ⟨e', he', h'⟩
    have b := hb e he
    have b' := hb e' he'
    have k1 := h1 e he e' he'
    have k2 := h2 e he e' he'
    have k3 := h3 e he e' he'
    omega
  let F : ℕ → ℕ := fun t => if h : ∃ z, W t z then h.choose else 0
  have hF : ∀ t z, W t z → F t = z := by
    intro t z h
    have hex : ∃ z, W t z := ⟨z, h⟩
    simp only [F, dite_eq_left hex]
    exact hW t _ _ hex.choose_spec h
  have hF2 : ∀ t, F t ≤ 2 * p := by
    intro t
    by_cases h : ∃ z, W t z
    · obtain ⟨z, hz⟩ := h
      rw [hF t z hz]
      obtain ⟨e, he, h⟩ := hz
      have b := hb e he
      omega
    · simp only [F, dite_eq_right h]; omega
  let s : ι → ℕ × ℤ := fun e => (X₂ e + 2 * p - X₁ e, (Y₂ e : ℤ) - Y₁ e)
  refine ⟨fun t => F t, J.image s, ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    have a1 := hF2 i
    have a2 := hF2 (i + 1)
    rw [abs_le]; push_cast; constructor <;> omega
  · intro y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
    have b := hb e he
    have f1 := hF _ _ ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
    have f2 := hF _ _ ⟨e, he, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    have f3 := hF _ _ ⟨e, he, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    simp only [s]
    refine ⟨by omega, 2 * X₁ e, by omega, ?_, ?_⟩
    · rw [show 2 * X₁ e + (X₂ e + 2 * p - X₁ e) = X₁ e + X₂ e + 2 * p by omega, f1, f2]
      push_cast; ring
    · rw [show 2 * X₁ e + 2 * (X₂ e + 2 * p - X₁ e) = 2 * X₂ e + 4 * p by omega, f1, f3]
      push_cast; ring
  · intro y hy y' hy' _
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hy'
    have b := hb e he
    have b' := hb e' he'
    simp only [s]; push_cast; omega
  · refine Finset.card_image_of_injOn fun e he e' he' h => ?_
    have b := hb e he
    have b' := hb e' he'
    simp only [s, Prod.mk.injEq] at h
    exact h4 e he e' he' (by omega) (by omega)

section hash
variable {m p : ℕ} [Fact p.Prime]

/-- The linear map with coefficients `c`. -/
def hs (c : Fin m → ZMod p) (u : Fin m → ℤ) : ZMod p := ∑ i, c i * (u i : ZMod p)

lemma hs_add (c : Fin m → ZMod p) (u v : Fin m → ℤ) : hs c (u + v) = hs c u + hs c v := by
  simp [hs, mul_add, Finset.sum_add_distrib]

lemma hs_sub (c : Fin m → ZMod p) (u v : Fin m → ℤ) : hs c (u - v) = hs c u - hs c v := by
  simp [hs, mul_sub, Finset.sum_sub_distrib]

/-- At most one coefficient vector in `p` sends two given vectors to the same value. -/
lemma card_collision {u v : Fin m → ℤ} (huv : u ≠ v) (hb : ∀ i, |u i - v i| < p) :
    (Finset.univ.filter fun c : Fin m → ZMod p => hs c u = hs c v).card * p ≤ p ^ m := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 huv
  have hne : ((u i - v i : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hd
    exact hi (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hd (hb i)))
  have hcard : (Finset.univ : Finset (Fin m → ZMod p)).card = p ^ m := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hp : (Finset.univ : Finset (ZMod p)).card = p := by rw [Finset.card_univ, ZMod.card]
  suffices key : ((Finset.univ.filter fun c : Fin m → ZMod p => hs c u = hs c v) ×ˢ
      (Finset.univ : Finset (ZMod p))).card ≤ (Finset.univ : Finset (Fin m → ZMod p)).card by
    rwa [Finset.card_product, hp, hcard] at key
  have hval : ∀ (c : Fin m → ZMod p) (t : ZMod p),
      hs (c + Pi.single i t) (u - v) = hs c (u - v) + t * ((u i - v i : ℤ) : ZMod p) := by
    intro c t
    simp [hs, add_mul, Finset.sum_add_distrib, Pi.single_apply]
  refine Finset.card_le_card_of_injOn (fun x => x.1 + Pi.single i x.2) (by simp) ?_
  rintro ⟨c, t⟩ hx ⟨c', t'⟩ hx' h
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hx hx'
  have hc : hs c (u - v) = 0 := by rw [hs_sub]; exact sub_eq_zero.2 hx.1.2
  have hc' : hs c' (u - v) = 0 := by rw [hs_sub]; exact sub_eq_zero.2 hx'.1.2
  simp only at h
  have h1 := congrArg (fun d => hs d (u - v)) h
  simp only [hval, hc, hc', zero_add] at h1
  have h2 : t = t' := mul_right_cancel₀ hne h1
  subst h2
  rw [add_right_cancel h]

/-- Pairs of coefficient vectors. -/
abbrev Om (m p : ℕ) := (Fin m → ZMod p) × (Fin m → ZMod p)

lemma card_Om : Fintype.card (Om m p) = p ^ m * p ^ m := by
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]

lemma card_bad_one (U : Finset (Fin m → ℤ)) (u : Fin m → ℤ) (hb : ∀ v ∈ U, ∀ i, |v i - u i| < p) :
    (Finset.univ.filter fun ω : Om m p => ∃ v ∈ U, v ≠ u ∧ hs ω.1 v = hs ω.1 u).card * p ≤
      U.card * Fintype.card (Om m p) := by
  classical
  have hsub : (Finset.univ.filter fun ω : Om m p => ∃ v ∈ U, v ≠ u ∧ hs ω.1 v = hs ω.1 u) ⊆
      (U.filter (· ≠ u)).biUnion fun v =>
        (Finset.univ.filter fun c : Fin m → ZMod p => hs c v = hs c u) ×ˢ Finset.univ := by
    intro ω hω
    obtain ⟨v, hv, h1, h2⟩ := (Finset.mem_filter.1 hω).2
    exact Finset.mem_biUnion.2 ⟨v, Finset.mem_filter.2 ⟨hv, h1⟩, by simp [h2]⟩
  calc _ ≤ (∑ v ∈ U.filter (· ≠ u), ((Finset.univ.filter fun c : Fin m → ZMod p =>
          hs c v = hs c u) ×ˢ (Finset.univ : Finset (Fin m → ZMod p))).card) * p :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = ∑ v ∈ U.filter (· ≠ u), ((Finset.univ.filter fun c : Fin m → ZMod p =>
          hs c v = hs c u) ×ˢ (Finset.univ : Finset (Fin m → ZMod p))).card * p := Finset.sum_mul ..
    _ ≤ ∑ v ∈ U.filter (· ≠ u), Fintype.card (Om m p) := by
        refine Finset.sum_le_sum fun v hv => ?_
        obtain ⟨hv, hne⟩ := Finset.mem_filter.1 hv
        have := card_collision hne (hb v hv)
        rw [Finset.card_product, card_Om, Finset.card_univ, Fintype.card_fun, ZMod.card,
          Fintype.card_fin, mul_right_comm]
        exact Nat.mul_le_mul_right _ this
    _ ≤ _ := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)

lemma card_bad_two (U : Finset (Fin m → ℤ)) (u : Fin m → ℤ) (hb : ∀ v ∈ U, ∀ i, |v i - u i| < p) :
    (Finset.univ.filter fun ω : Om m p => ∃ v ∈ U, v ≠ u ∧ hs ω.1 v = hs ω.1 u ∧
      hs ω.2 v = hs ω.2 u).card * (p * p) ≤ U.card * Fintype.card (Om m p) := by
  classical
  let K : (Fin m → ℤ) → Finset (Fin m → ZMod p) := fun v =>
    Finset.univ.filter fun c : Fin m → ZMod p => hs c v = hs c u
  have hsub : (Finset.univ.filter fun ω : Om m p => ∃ v ∈ U, v ≠ u ∧ hs ω.1 v = hs ω.1 u ∧
      hs ω.2 v = hs ω.2 u) ⊆ (U.filter (· ≠ u)).biUnion fun v => K v ×ˢ K v := by
    intro ω hω
    obtain ⟨v, hv, h1, h2, h3⟩ := (Finset.mem_filter.1 hω).2
    exact Finset.mem_biUnion.2 ⟨v, Finset.mem_filter.2 ⟨hv, h1⟩, by simp [K, h2, h3]⟩
  calc _ ≤ (∑ v ∈ U.filter (· ≠ u), (K v ×ˢ K v).card) * (p * p) :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = ∑ v ∈ U.filter (· ≠ u), (K v ×ˢ K v).card * (p * p) := Finset.sum_mul ..
    _ ≤ ∑ v ∈ U.filter (· ≠ u), Fintype.card (Om m p) := by
        refine Finset.sum_le_sum fun v hv => ?_
        obtain ⟨hv, hne⟩ := Finset.mem_filter.1 hv
        have := card_collision hne (hb v hv)
        rw [Finset.card_product, card_Om, mul_mul_mul_comm]
        exact Nat.mul_le_mul this this
    _ ≤ _ := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)

end hash

/-- **Hashing lemma.** From an example `E` in the integers with `N` values and an exponent `m`, for
a prime `p` between `16 N ^ m` and `32 N ^ m` above all coordinate differences, a gadget of length
`6 p` with at least `|E| ^ m / 4` pairs. -/
theorem exists_gadget (E : Finset (ℤ × ℤ)) (hE : Set.InjOn (fun g : ℤ × ℤ => g.1 - g.2) E)
    {B m p : ℕ} (hp : p.Prime) (hN : 16 * sumsBound E ^ m ≤ p) (hBp : 4 * B < p)
    (hB : ∀ g ∈ E, |g.1| ≤ B ∧ |g.2| ≤ B) :
    ∃ f S, Gadget f (6 * p) (2 * p) (2 * p) S ∧ E.card ^ m ≤ 4 * S.card := by
  classical
  have := Fact.mk hp
  set N := sumsBound E with hNdef
  let Em : Finset (Fin m → ℤ × ℤ) := Fintype.piFinset fun _ => E
  have hEm : ∀ e ∈ Em, ∀ i, e i ∈ E := fun e he i => Fintype.mem_piFinset.1 he i
  have hEmc : Em.card = E.card ^ m := by simp [Em]
  -- the four families of values
  let a : (Fin m → ℤ × ℤ) → Fin m → ℤ := fun e i => (e i).1
  let b : (Fin m → ℤ × ℤ) → Fin m → ℤ := fun e i => (e i).2
  let U : (ℤ × ℤ → ℤ) → Finset (Fin m → ℤ) := fun r => Fintype.piFinset fun _ => E.image r
  have hU : ∀ (r : ℤ × ℤ → ℤ), ∀ e ∈ Em, (fun i => r (e i)) ∈ U r := fun r e he =>
    Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ (hEm e he i)
  have hUc : ∀ r, (U r).card = (E.image r).card ^ m := fun r => by simp [U]
  have hUb : ∀ r : ℤ × ℤ → ℤ, (∀ g ∈ E, |r g| ≤ 2 * B) → ∀ e ∈ Em, ∀ v ∈ U r, ∀ i,
      |v i - (fun i => r (e i)) i| < p := by
    intro r hr e he v hv i
    obtain ⟨g, hg, h⟩ := Finset.mem_image.1 (Fintype.mem_piFinset.1 hv i)
    have h1 := abs_le.1 (hr g hg)
    have h2 := abs_le.1 (hr _ (hEm e he i))
    rw [← h, abs_lt]; constructor <;> simp only <;> omega
  have r1 : ∀ g ∈ E, |g.1| ≤ 2 * (B : ℤ) := fun g hg => by have := (hB g hg).1; omega
  have r2 : ∀ g ∈ E, |g.2| ≤ 2 * (B : ℤ) := fun g hg => by have := (hB g hg).2; omega
  have r3 : ∀ g ∈ E, |g.1 + g.2| ≤ 2 * (B : ℤ) := fun g hg => by
    have h1 := abs_le.1 (hB g hg).1
    have h2 := abs_le.1 (hB g hg).2
    rw [abs_le]; constructor <;> omega
  have r4 : ∀ g ∈ E, |g.1 - g.2| ≤ 2 * (B : ℤ) := fun g hg => by
    have h1 := abs_le.1 (hB g hg).1
    have h2 := abs_le.1 (hB g hg).2
    rw [abs_le]; constructor <;> omega
  -- bad events
  let B1 : (ℤ × ℤ → ℤ) → (Fin m → ℤ × ℤ) → Om m p → Prop := fun r e ω =>
    ∃ v ∈ U r, v ≠ (fun i => r (e i)) ∧ hs ω.1 v = hs ω.1 fun i => r (e i)
  let B2 : (ℤ × ℤ → ℤ) → (Fin m → ℤ × ℤ) → Om m p → Prop := fun r e ω =>
    ∃ v ∈ U r, v ≠ (fun i => r (e i)) ∧ (hs ω.1 v = hs ω.1 fun i => r (e i)) ∧
      hs ω.2 v = hs ω.2 fun i => r (e i)
  let Bad : (Fin m → ℤ × ℤ) → Om m p → Prop := fun e ω =>
    ((B1 Prod.fst e ω ∨ B1 Prod.snd e ω) ∨ B1 (fun g => g.1 + g.2) e ω) ∨
      B2 (fun g => g.1 - g.2) e ω
  have hp0 : 0 < p := hp.pos
  have bd1 : ∀ r : ℤ × ℤ → ℤ, (∀ g ∈ E, |r g| ≤ 2 * B) → (E.image r).card ≤ N → ∀ e ∈ Em,
      (Finset.univ.filter (B1 r e)).card * 16 ≤ Fintype.card (Om m p) := by
    intro r hr hrN e he
    have h := card_bad_one (p := p) (U r) _ (hUb r hr e he)
    rw [hUc] at h
    have h2 : (E.image r).card ^ m ≤ N ^ m := Nat.pow_le_pow_left hrN m
    have h3 : 16 * (E.image r).card ^ m ≤ p := by omega
    refine Nat.le_of_mul_le_mul_right ?_ hp0
    calc (Finset.univ.filter (B1 r e)).card * 16 * p
        = (Finset.univ.filter (B1 r e)).card * p * 16 := by ring
      _ ≤ (E.image r).card ^ m * Fintype.card (Om m p) * 16 := Nat.mul_le_mul_right _ h
      _ = 16 * (E.image r).card ^ m * Fintype.card (Om m p) := by ring
      _ ≤ p * Fintype.card (Om m p) := Nat.mul_le_mul_right _ h3
      _ = _ := mul_comm _ _
  have bd2 : ∀ e ∈ Em, (Finset.univ.filter (B2 (fun g => g.1 - g.2) e)).card * 16 ≤
      Fintype.card (Om m p) := by
    intro e he
    have h := card_bad_two (p := p) (U fun g => g.1 - g.2) _ (hUb _ r4 e he)
    rw [hUc, Finset.card_image_of_injOn hE] at h
    have h2 : E.card ^ m ≤ N ^ m * N ^ m := by
      rw [← mul_pow, ← sq]; exact Nat.pow_le_pow_left (card_le_sq E) m
    have h3 : 16 * E.card ^ m ≤ p * p := by
      have k1 := Nat.mul_le_mul hN hN
      rw [show 16 * N ^ m * (16 * N ^ m) = 256 * (N ^ m * N ^ m) by ring] at k1
      omega
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos hp0 hp0)
    calc (Finset.univ.filter (B2 (fun g => g.1 - g.2) e)).card * 16 * (p * p)
        = (Finset.univ.filter (B2 (fun g => g.1 - g.2) e)).card * (p * p) * 16 := by ring
      _ ≤ E.card ^ m * Fintype.card (Om m p) * 16 := Nat.mul_le_mul_right _ h
      _ = 16 * E.card ^ m * Fintype.card (Om m p) := by ring
      _ ≤ p * p * Fintype.card (Om m p) := Nat.mul_le_mul_right _ h3
      _ = _ := mul_comm _ _
  have bd : ∀ e ∈ Em, (Finset.univ.filter (Bad e)).card * 2 ≤ Fintype.card (Om m p) := by
    intro e he
    have k1 := bd1 _ r1 ((le_max_left _ _).trans (le_max_left _ _)) e he
    have k2 := bd1 _ r2 ((le_max_right _ _).trans (le_max_left _ _)) e he
    have k3 := bd1 _ r3 (le_max_right _ _) e he
    have k4 := bd2 e he
    have : (Finset.univ.filter (Bad e)).card ≤ (Finset.univ.filter (B1 Prod.fst e)).card +
        (Finset.univ.filter (B1 Prod.snd e)).card +
        (Finset.univ.filter (B1 (fun g => g.1 + g.2) e)).card +
        (Finset.univ.filter (B2 (fun g => g.1 - g.2) e)).card := by
      simp only [Bad, Finset.filter_or]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact Finset.card_union_le _ _
    omega
  -- averaging
  obtain ⟨ω, hω⟩ : ∃ ω : Om m p, (Em.filter fun e => Bad e ω).card * 2 ≤ Em.card := by
    by_contra hcon
    push Not at hcon
    have s1 : ∑ ω : Om m p, (Em.filter fun e => Bad e ω).card =
        ∑ e ∈ Em, (Finset.univ.filter (Bad e)).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    have s2 : ∑ _ω : Om m p, Em.card < ∑ ω : Om m p, (Em.filter fun e => Bad e ω).card * 2 :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ _⟩ fun ω _ => hcon ω
    rw [← Finset.sum_mul, s1, Finset.sum_mul, Finset.sum_const, smul_eq_mul, Finset.card_univ] at s2
    have s3 := Finset.sum_le_sum bd
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at s3
    omega
  -- good pairs, split by the carry of the heights
  let X₁ : (Fin m → ℤ × ℤ) → ℕ := fun e => (hs ω.1 (a e)).val
  let X₂ : (Fin m → ℤ × ℤ) → ℕ := fun e => (hs ω.1 (b e)).val
  let Y₁ : (Fin m → ℤ × ℤ) → ℕ := fun e => (hs ω.2 (a e)).val
  let Y₂ : (Fin m → ℤ × ℤ) → ℕ := fun e => (hs ω.2 (b e)).val
  let Go := Em.filter fun e => ¬ Bad e ω
  have hGo : Em.card ≤ 2 * Go.card := by
    have := Finset.card_filter_add_card_filter_not (s := Em) (fun e => Bad e ω)
    simp only [Go]; omega
  have main : ∀ J ⊆ Go, (∀ e ∈ J, ∀ e' ∈ J, (Y₁ e + Y₂ e < p ↔ Y₁ e' + Y₂ e' < p)) →
      ∃ f S, Gadget f (6 * p) (2 * p) (2 * p) S ∧ S.card = J.card := by
    intro J hJ hcar
    have hmem : ∀ e ∈ J, e ∈ Em := fun e he => (Finset.mem_filter.1 (hJ he)).1
    have hgood : ∀ e ∈ J, ¬ Bad e ω := fun e he => (Finset.mem_filter.1 (hJ he)).2
    refine gadget_of_points hp0 J X₁ X₂ Y₁ Y₂ (fun e _ => ⟨ZMod.val_lt _, ZMod.val_lt _,
      ZMod.val_lt _, ZMod.val_lt _⟩) ?_ ?_ ?_ ?_
    · intro e he e' he' h
      have h1 : hs ω.1 (a e') = hs ω.1 (a e) := (ZMod.val_injective p h).symm
      have h2 : a e' = a e := by
        by_contra hne
        exact hgood e he (Or.inl (Or.inl (Or.inl ⟨a e', hU Prod.fst e' (hmem e' he'), hne, h1⟩)))
      simp only [Y₁, h2]
    · intro e he e' he' h
      have h1 : hs ω.1 (b e') = hs ω.1 (b e) := (ZMod.val_injective p h).symm
      have h2 : b e' = b e := by
        by_contra hne
        exact hgood e he (Or.inl (Or.inl (Or.inr ⟨b e', hU Prod.snd e' (hmem e' he'), hne, h1⟩)))
      simp only [Y₂, h2]
    · intro e he e' he' h
      have h1 : hs ω.1 (a e' + b e') = hs ω.1 (a e + b e) := by
        have := congrArg (Nat.cast (R := ZMod p)) h
        simp only [X₁, X₂, Nat.cast_add, ZMod.natCast_zmod_val] at this
        rw [hs_add, hs_add]; exact this.symm
      have h2 : a e' + b e' = a e + b e := by
        by_contra hne
        exact hgood e he (Or.inl (Or.inr ⟨a e' + b e', hU (fun g => g.1 + g.2) e' (hmem e' he'),
          hne, h1⟩))
      have h3 : (Y₁ e + Y₂ e) % p = (Y₁ e' + Y₂ e') % p := by
        simp only [Y₁, Y₂, ← ZMod.val_add, ← hs_add, h2]
      have c := hcar e he e' he'
      have l1 : Y₁ e < p := ZMod.val_lt _
      have l2 : Y₂ e < p := ZMod.val_lt _
      have l3 : Y₁ e' < p := ZMod.val_lt _
      have l4 : Y₂ e' < p := ZMod.val_lt _
      by_cases hc : Y₁ e + Y₂ e < p
      · rwa [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (c.1 hc)] at h3
      · have hc' := mt c.2 hc
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (a := Y₁ e' + Y₂ e') (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
        omega
    · intro e he e' he' hx hy
      have q : ∀ c : Fin m → ZMod p, ((hs c (a e)).val : ℤ) - (hs c (b e)).val =
          (hs c (a e')).val - (hs c (b e')).val → hs c (a e' - b e') = hs c (a e - b e) := by
        intro c hc
        have := congrArg (Int.cast (R := ZMod p)) hc
        simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] at this
        rw [hs_sub, hs_sub]; exact this.symm
      have h2 : a e' - b e' = a e - b e := by
        by_contra hne
        exact hgood e he (Or.inr ⟨a e' - b e', hU (fun g => g.1 - g.2) e' (hmem e' he'),
          hne, q _ hx, q _ hy⟩)
      funext i
      exact hE (hEm e (hmem e he) i) (hEm e' (hmem e' he') i) (congrFun h2 i).symm
  have hsplit := Finset.card_filter_add_card_filter_not (s := Go) (fun e => Y₁ e + Y₂ e < p)
  rcases le_total (Go.filter fun e => Y₁ e + Y₂ e < p).card
      (Go.filter fun e => ¬ Y₁ e + Y₂ e < p).card with h | h
  · obtain ⟨f, S, h1, h2⟩ := main _ (Finset.filter_subset (fun e => ¬ Y₁ e + Y₂ e < p) _)
      fun e he e' he' => iff_of_false (Finset.mem_filter.1 he).2 (Finset.mem_filter.1 he').2
    exact ⟨f, S, h1, by omega⟩
  · obtain ⟨f, S, h1, h2⟩ := main _ (Finset.filter_subset (fun e => Y₁ e + Y₂ e < p) _)
      fun e he e' he' => iff_of_true (Finset.mem_filter.1 he).2 (Finset.mem_filter.1 he').2
    exact ⟨f, S, h1, by omega⟩

end AbelianSquares
