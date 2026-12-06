module

public import Tuza32.FiniteMixed

@[expose] public section

open Finset

namespace Tuza32.Finite

/-- Integer checks for the cap on the avoiding cycles plus 7/40 of the anchored cycles. -/
def OddCap (n q cut base C v : ℕ) : Prop :=
  ∀ r : Fin (n+1), cut ≤ r.val →
    v * ((40*r.val - 99) * (2 * base) + 66 * (n-r.val) * q^2) ≤
      80 * r.val * C + v * (40*r.val - 99) * (n-r.val)

instance (n q cut base C v) : Decidable (OddCap n q cut base C v) :=
  inferInstanceAs (Decidable (∀ r : Fin (n+1), _))

/-- Scaled upper bounds on the cycle costs for the two mirrored colorings. -/
def OddMargin (N : Fin 4 → ℕ) (w : Fin 6 → ℕ) (q C v target s lam : ℕ) : Prop :=
  0 < s ∧ 0 < v ∧
  (∀ j : Fin 4, s * w (j.castLE (by decide)) ≤ lam * N j) ∧
  80 * s ≤ 7 * lam * q^2 ∧
  v * s * (2 * target) + lam * C < v * s * (2 + ∑ j, w j)

instance (N w q C v target s lam) : Decidable (OddMargin N w q C v target s lam) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

open scoped Classical
noncomputable section
variable {n : ℕ} {adj : Fin n → Fin n → Prop}

lemma odd_cycle_cap (hT : IsTournament adj) {q cut base C v : ℕ} (hn : n = 2*q+1)
    (hb : (n.choose 3 : ℚ) - tMin n = (base : ℚ)) (hcut : 6 ≤ cut) (hv : 0 < v)
    (hc : OddCap n q cut base C v) (hr : cut ≤ (regular adj q).card) :
    ∃ x, outdeg adj x = q ∧ (v : ℚ) *
      ((∑ j : Fin 4, (yA adj x j : ℚ)) + 7 * ((cycAt adj x).card : ℚ) / 40) ≤ C := by
  let R := regular adj q
  let r := R.card
  have hrn : r ≤ n := by simpa [r] using card_le_card (subset_univ R)
  have hr' : cut ≤ r := hr
  have h6 : 6 ≤ r := hcut.trans hr'
  obtain ⟨x, hx, hxmax⟩ := exists_max_image R (fun z => (cycAt adj z).card) (card_pos.1 (by omega : 0 < r))
  have hdeg : outdeg adj x = q := (mem_filter.1 hx).2
  refine ⟨x, hdeg, ?_⟩
  have ht (z : Fin n) : ((cycAt adj z).card : ℚ) ≤ (q : ℚ)^2 := by
    have h := cycAt_le_cross hT (x := z) rfl
    have e : outdeg adj z + (n - 1 - outdeg adj z) = 2*q := by
      have := outdeg_rev hT z
      omega
    have e' : (outdeg adj z : ℚ) + (↑(n - 1 - outdeg adj z) : ℚ) = 2 * (q : ℚ) := by exact_mod_cast e
    have h' : ((cycAt adj z).card : ℚ) ≤ (outdeg adj z : ℚ) * (↑(n - 1 - outdeg adj z) : ℚ) := by exact_mod_cast h
    have em := congrArg (fun t : ℚ => (outdeg adj z : ℚ) * t) e'
    nlinarith only [em, h', sq_nonneg ((outdeg adj z : ℚ) - q)]
  have hsplit := sum_add_sum_compl R (fun z => ((cycAt adj z).card : ℚ))
  have hsum : ∑ z, ((cycAt adj z).card : ℚ) = 3 * ((cycSets adj).card : ℚ) := by exact_mod_cast sum_cycAt (adj := adj)
  rw [hsum] at hsplit
  have hR := sum_le_sum (s := R) fun z hz => (by exact_mod_cast hxmax z hz : ((cycAt adj z).card : ℚ) ≤ (cycAt adj x).card)
  have hN := sum_le_sum (s := Rᶜ) fun z _ => ht z
  rw [sum_const, nsmul_eq_mul] at hR hN
  have hRc : (Rᶜ.card : ℚ) = (n : ℚ) - r := by
    apply eq_sub_of_add_eq
    have e : Rᶜ.card + R.card = n := by simp
    exact_mod_cast e
  rw [hRc] at hN
  have hcyc : ((cycSets adj).card : ℚ) + ttCount adj = n.choose 3 := by exact_mod_cast card_cycSets hT
  have hscore := odd_score hT hn
  have hu : ((cycSets adj).card : ℚ) ≤ base - ((n : ℚ) - r) / 2 := by
    change _ + ((n : ℚ) - r) / 2 ≤ _ at hscore
    linarith
  have hrq : (6 : ℚ) ≤ r := by exact_mod_cast h6
  have hmul := mul_le_mul_of_nonneg_left hu (show (0 : ℚ) ≤ (r : ℚ) - 99/40 by linarith)
  have hy : (∑ j : Fin 4, (yA adj x j : ℚ)) + (cycAt adj x).card = (cycSets adj).card := by
    have hq : ((yA adj x 0 : ℚ) + yA adj x 1 + yA adj x 2 + yA adj x 3) + (cycAt adj x).card =
        (cycSets adj).card := by exact_mod_cast sum_yA (adj := adj) x
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change ((yA adj x 0 : ℚ) + (yA adj x 1 + (yA adj x 2 + yA adj x 3))) +
      (cycAt adj x).card = (cycSets adj).card
    simpa only [add_assoc] using hq
  have hkey : (r : ℚ) * ((∑ j : Fin 4, (yA adj x j : ℚ)) + 7 * ((cycAt adj x).card : ℚ)/40) ≤
      ((r : ℚ) - 99/40) * (base - ((n : ℚ) - r)/2) + (33/40) * ((n : ℚ) - r) * (q : ℚ)^2 := by
    have hrc : (R.card : ℚ) = r := rfl
    rw [hrc] at hR
    have hm := congrArg (fun t : ℚ => (r : ℚ) * t) hy
    linear_combination hm + (33/40 : ℚ) * hR + (33/40 : ℚ) * hN - (33/40 : ℚ) * hsplit + hmul
  have hnat := hc ⟨r, by omega⟩ hr'
  change v * ((40*r - 99) * (2 * base) + 66 * (n-r) * q^2) ≤
    80 * r * C + v * (40*r - 99) * (n-r) at hnat
  have hcast : (v : ℚ) * ((40*(r : ℚ)-99) * (2 * base) + 66 * ((n : ℚ)-r) * (q : ℚ)^2) ≤
      80 * (r : ℚ) * C + v * (40*(r : ℚ)-99) * ((n : ℚ)-r) := by
    have e : ((v * ((40*r - 99) * (2 * base) + 66 * (n-r) * q^2) : ℕ) : ℚ) ≤
        ((80 * r * C + v * (40*r - 99) * (n-r) : ℕ) : ℚ) := by exact_mod_cast hnat
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 99 ≤ 40*r by omega),
      Nat.cast_sub hrn, Nat.cast_ofNat] using e
  have hk := mul_le_mul_of_nonneg_left hkey (Nat.cast_nonneg v : (0 : ℚ) ≤ v)
  have hrpos : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
  apply le_of_mul_le_mul_left _ hrpos
  linarith only [hk, hcast]

lemma mixed_margin_sound {q C v target s lam : ℕ} {N : Fin 4 → ℕ} {w : Fin 6 → ℕ}
    {y : Fin 4 → ℕ} {cx : ℕ} (h : OddMargin N w q C v target s lam)
    (hy : (v : ℚ) * ((∑ j, (y j : ℚ)) + 7 * (cx : ℚ)/40) ≤ C) :
    (2 * target : ℚ) < (2 + ∑ j, (w j : ℚ)) -
      (∑ j : Fin 4, (w (j.castLE (by decide)) : ℚ) * (y j / (N j : ℚ))) -
      2 * ((cx : ℚ) / (q : ℚ)^2) := by
  obtain ⟨hs, hv, he, hx, hm⟩ := h
  have hsum := loss_upper (y := y) he
  have e' : (s : ℚ) * (2 * ((cx : ℚ) / (q : ℚ)^2)) ≤ lam * (7 * (cx : ℚ) / 40) := by
    by_cases hz : q = 0
    · simp [hz]; positivity
    have hq : (0 : ℚ) < (q : ℚ)^2 := by positivity
    have hx' : (80 : ℚ) * s ≤ 7 * lam * (q : ℚ)^2 := by exact_mod_cast hx
    rw [show (s : ℚ) * (2 * ((cx : ℚ) / (q : ℚ)^2)) = (80*s*((cx : ℚ)/40)) / (q : ℚ)^2 by ring,
      div_le_iff₀ hq]
    convert mul_le_mul_of_nonneg_right hx' (show (0 : ℚ) ≤ (cx : ℚ)/40 by positivity) using 1 <;> ring
  have hsum' := mul_le_mul_of_nonneg_left (add_le_add hsum e') (Nat.cast_nonneg v : (0 : ℚ) ≤ v)
  have hy' := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg lam : (0 : ℚ) ≤ lam)
  have hm' : (v : ℚ) * s * (2 * target) + lam * C < v * s * (2 + ∑ j, (w j : ℚ)) := by exact_mod_cast hm
  apply lt_of_mul_lt_mul_left _ (show (0 : ℚ) ≤ (v : ℚ)*s by positivity)
  linear_combination hsum' + hy' + hm'

/-- In the balanced odd branch, keep the matching on the leave and the split
triangle through the anchor, the unused label and the added vertex. -/
theorem odd_mixed_case (hT : IsTournament adj) {q : ℕ} (hn : n = 2*q+1) {x : Fin n}
    (hx : outdeg adj x = q) (bs : List (Block n)) (hbs : edgeCheck bs = true)
    (lab₀ lab₁ : Fin n → Fin 3)
    (hlab₀ : ∀ c, (univ.filter fun v => lab₀ v = c).card = ![1, q, n - 1 - q] c)
    (hlab₁ : ∀ c, (univ.filter fun v => lab₁ v = c).card = ![1, q, n - 1 - q] c)
    (hcanon : ∀ c, (univ.filter fun v => labels n q v = c).card = ![1, q, n - 1 - q] c)
    (hp₀ : mixedOK lab₀ (bs.map verts) = true) (hp₁ : mixedOK lab₁ (bs.map verts) = true)
    {C v target s lam : ℕ} {w : Fin 6 → ℕ}
    (hw : ∀ j, mixedWeight lab₀ (bs.map verts) (some j) + mixedWeight lab₁ (bs.map verts) (some j) = w j)
    (h₀ : mixedWeight lab₀ (bs.map verts) none = 1) (h₁ : mixedWeight lab₁ (bs.map verts) none = 1)
    (hy : (v : ℚ) * ((∑ j : Fin 4, (yA adj x j : ℚ)) + 7 * ((cycAt adj x).card : ℚ)/40) ≤ C)
    (hmargin : OddMargin (fun j : Fin 4 => NA n q j) w q C v target s lam) :
    ∃ P, IsPacking adj P ∧ target + 1 ≤ P.card := by
  obtain ⟨P₀, hP₀, hW₀⟩ := weighted_mixed hT hx lab₀ hlab₀ hcanon (bs.map verts) (edgeCheck_sound hbs) hp₀
  obtain ⟨P₁, hP₁, hW₁⟩ := weighted_mixed hT hx lab₁ hlab₁ hcanon (bs.map verts) (edgeCheck_sound hbs) hp₁
  have hside : n-1-q = q := by omega
  simp only [Fintype.sum_option, h₀, h₁, Nat.cast_one, one_mul, mixedLB, hside, ← pow_two, Nat.cast_pow] at hW₀ hW₁
  have hW := add_le_add hW₀ hW₁
  have hw' (j : Fin 6) : (mixedWeight lab₀ (bs.map verts) (some j) : ℚ) +
      mixedWeight lab₁ (bs.map verts) (some j) = w j := by exact_mod_cast hw j
  have he : (∑ j, (mixedWeight lab₀ (bs.map verts) (some j) : ℚ) * lbc adj x n q j) +
      (∑ j, (mixedWeight lab₁ (bs.map verts) (some j) : ℚ) * lbc adj x n q j) =
      ∑ j, (w j : ℚ) * lbc adj x n q j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [← add_mul, hw']
  rw [weighted_sub_loss x q w] at he
  have hm := mixed_margin_sound hmargin hy
  have hsum : (2 * target : ℚ) < (P₀.card : ℚ) + P₁.card := by linarith only [hW, he, hm]
  have hsum' : 2 * target < P₀.card + P₁.card := by exact_mod_cast hsum
  by_cases h : target + 1 ≤ P₀.card
  · exact ⟨P₀, hP₀, h⟩
  · exact ⟨P₁, hP₁, by omega⟩

end
end Tuza32.Finite
