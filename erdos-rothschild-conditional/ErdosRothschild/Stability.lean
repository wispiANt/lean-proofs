module

public import Mathlib
public import ErdosRothschild.Statement
public import ErdosRothschild.Normalisation

@[expose] public section

/-!
# Theorem 2.12 applied to extremal canonical hosts

For fixed `r ≥ 2`, from `Hyp52 r` and `Hyp212 r` (unchanged), every extremal canonical host
`host L m` on `n ≥ N` vertices has a `(1 - 2^(-εn))` fraction of its valid colourings `PerfectRed`.
The premises (2.1) of Theorem 2.12 are derived here:

* `pow_turan_le_Fmax`: `2^{t_r(n)} ≤ Fmax`, from Mathlib's Turán graph (every labelling is valid).
* `turan_real`: `(r-1) n²/2 - r²/2 ≤ r · t_r(n) ≤ (r-1) n²/2`, from `Normalisation.turan_rd`.
* `premises`: for ANY extremal `G` on ANY finite type of size `n ≥ N`, the three inequalities of
  `Hyp212` (density, one deletion, two deletions), from the upper bound of `Hyp52`.
* `host_eq_comap`: the canonical host is `⊤.comap rep` (a representative of each part).
-/

namespace ErdosRothschild.Stability

open SimpleGraph ErdosRothschild

/-! ## Step 1: the Turán lower bound -/

/-- Every labelling of the Turán graph is valid, so it has `2 ^ t_r(n)` valid colourings. -/
theorem F_turanGraph (n r : ℕ) (hr : 0 < r) :
    F (r + 1) (turanGraph n r) = 2 ^ turanNumber n r := by
  have hall : ∀ χ : (turanGraph n r).EdgeLabeling (Fin 2), Valid (r + 1) χ := fun χ =>
    ⟨((turanGraph_cliqueFree hr).mono (by omega)).anti (EdgeLabeling.labelGraph_le χ),
     (turanGraph_cliqueFree hr).anti (EdgeLabeling.labelGraph_le χ)⟩
  unfold F
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card]
  change Fintype.card ((turanGraph n r).edgeSet → Fin 2) = _
  rw [Fintype.card_fun, Fintype.card_fin, turanNumber, edgeFinset_card]

theorem pow_turan_le_Fmax (n r : ℕ) (hr : 0 < r) : 2 ^ turanNumber n r ≤ Fmax (r + 1) n := by
  rw [← F_turanGraph n r hr]; exact F_le_Fmax_fin _ _

/-! ## Step 2: Turán numbers in real form, and the deletion inequalities -/

/-- `2 r t_r(n) = (r-1) n² - j (r-j)` with `j = n % r`, hence the two-sided bound. -/
theorem turan_real {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ((r : ℝ) - 1) * (n : ℝ) ^ 2 / 2 - (r : ℝ) ^ 2 / 2 ≤ (r : ℝ) * (turanNumber n r : ℝ) ∧
      (r : ℝ) * (turanNumber n r : ℝ) ≤ ((r : ℝ) - 1) * (n : ℝ) ^ 2 / 2 := by
  have hj : n % r < r := Nat.mod_lt _ (by omega)
  have h := Normalisation.turan_rd hj (n / r)
  rw [Nat.div_add_mod] at h
  have h2r := Optimisation.two_mul_C (r : ℤ)
  have h2j := Optimisation.two_mul_C ((n % r : ℕ) : ℤ)
  have hn : (n : ℤ) = r * ((n / r : ℕ) : ℤ) + ((n % r : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod n r).symm
  generalize n % r = j at h h2j hn hj
  generalize n / r = d at h hn
  have key : 2 * (r : ℤ) * (turanNumber n r : ℤ)
      = ((r : ℤ) - 1) * (n : ℤ) ^ 2 - (j : ℤ) * ((r : ℤ) - (j : ℤ)) := by
    rw [hn]
    linear_combination 2 * (r : ℤ) * h + (r : ℤ) * (d : ℤ) ^ 2 * h2r + (r : ℤ) * h2j
  have keyR : 2 * (r : ℝ) * (turanNumber n r : ℝ)
      = ((r : ℝ) - 1) * (n : ℝ) ^ 2 - (j : ℝ) * ((r : ℝ) - (j : ℝ)) := by
    have h' := congrArg (fun z : ℤ => (z : ℝ)) key
    push_cast at h'
    linarith
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hjr : (j : ℝ) ≤ r := by exact_mod_cast hj.le
  have hp0 : 0 ≤ (j : ℝ) * ((r : ℝ) - (j : ℝ)) := mul_nonneg hj0 (by linarith)
  have hp1 : (j : ℝ) * ((r : ℝ) - (j : ℝ)) ≤ (r : ℝ) ^ 2 := by nlinarith
  constructor <;> linarith

/-- `Q = (r-1)/r` form: `Q n²/2 - r/2 ≤ t_r(n) ≤ Q n²/2`. -/
theorem turan_Q {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ((r : ℝ) - 1) / r * (n : ℝ) ^ 2 / 2 - (r : ℝ) / 2 ≤ (turanNumber n r : ℝ) ∧
      (turanNumber n r : ℝ) ≤ ((r : ℝ) - 1) / r * (n : ℝ) ^ 2 / 2 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨h1, h2⟩ := turan_real hr n
  have e1 : (r : ℝ) * (((r : ℝ) - 1) / r * (n : ℝ) ^ 2 / 2 - (r : ℝ) / 2)
      = ((r : ℝ) - 1) * (n : ℝ) ^ 2 / 2 - (r : ℝ) ^ 2 / 2 := by field_simp
  have e2 : (r : ℝ) * (((r : ℝ) - 1) / r * (n : ℝ) ^ 2 / 2)
      = ((r : ℝ) - 1) * (n : ℝ) ^ 2 / 2 := by field_simp
  exact ⟨le_of_mul_le_mul_left (by rw [e1]; exact h1) hr0,
    le_of_mul_le_mul_left (by rw [e2]; exact h2) hr0⟩

/-- `logb` of a count bounded by `C' · 2^T`, `C' ≥ 1`; zero counts by a case split. -/
theorem logb_le_of_le {k T : ℕ} {C' : ℝ} (hC : 1 ≤ C') (h : (k : ℝ) ≤ C' * 2 ^ T) :
    Real.logb 2 k ≤ Real.logb 2 C' + T := by
  have hB : 0 ≤ Real.logb 2 C' := Real.logb_nonneg one_lt_two hC
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, Real.logb_zero]; positivity
  · calc Real.logb 2 k ≤ Real.logb 2 (C' * 2 ^ T) :=
          Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hk) h
      _ = Real.logb 2 C' + T := by
          rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
            Real.logb_self_eq_one one_lt_two, mul_one]

theorem le_logb_Fmax {r n : ℕ} (hr : 0 < r) :
    (turanNumber n r : ℝ) ≤ Real.logb 2 (Fmax (r + 1) n) := by
  have h : ((2 : ℝ) ^ turanNumber n r) ≤ (Fmax (r + 1) n : ℝ) := by
    exact_mod_cast pow_turan_le_Fmax n r hr
  calc (turanNumber n r : ℝ) = Real.logb 2 ((2 : ℝ) ^ turanNumber n r) := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    _ ≤ Real.logb 2 (Fmax (r + 1) n) := Real.logb_le_logb_of_le one_lt_two (by positivity) h

/-- Cardinality of the complement of a set of known `ncard`, as a `Fintype` subtype. -/
theorem card_compl_eq {V : Type*} [Fintype V] (s : Set V) [Fintype ↥(sᶜ)] {k : ℕ}
    (hs : s.ncard = k) : Fintype.card ↥(sᶜ) = Fintype.card V - k := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← hs]
  have := Set.ncard_add_ncard_compl s
  omega

/-- From the upper bound of `Hyp52`, the count after deleting a set of size `k` (`n - k > n0`). -/
theorem logb_delete {r n0 : ℕ} {C : ℝ}
    (hup : ∀ n : ℕ, n0 < n → (Fmax (r + 1) n : ℝ) ≤ C * 2 ^ turanNumber n r)
    {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Set V) [Fintype ↥(sᶜ)] {k : ℕ}
    (hs : s.ncard = k) (hn : n0 < Fintype.card V - k) :
    Real.logb 2 (F (r + 1) (G.induce sᶜ)) ≤
      Real.logb 2 (max C 1) + (turanNumber (Fintype.card V - k) r : ℝ) := by
  apply logb_le_of_le (le_max_right _ _)
  have h1 : F (r + 1) (G.induce sᶜ) ≤ Fmax (r + 1) (Fintype.card V - k) :=
    F_le_Fmax (r + 1) (card_compl_eq s hs) _
  calc (F (r + 1) (G.induce sᶜ) : ℝ) ≤ Fmax (r + 1) (Fintype.card V - k) := by exact_mod_cast h1
    _ ≤ C * 2 ^ turanNumber (Fintype.card V - k) r := hup _ hn
    _ ≤ max C 1 * 2 ^ turanNumber (Fintype.card V - k) r :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- **The three premises of `Hyp212`** for any extremal `G` on any finite type of size `n ≥ N`,
with `N` depending only on `r`, `ε` and the `Hyp52` data `n0, C`. -/
theorem premises {r n0 : ℕ} (hr : 2 ≤ r) {C ε : ℝ} (hε : 0 < ε)
    (hup : ∀ n : ℕ, n0 < n → (Fmax (r + 1) n : ℝ) ≤ C * 2 ^ turanNumber n r)
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hN : n0 + 2 * r + 3 + ⌈((r : ℝ) + Real.logb 2 (max C 1)) / (2 * ε)⌉₊ ≤ Fintype.card V)
    (hext : F (r + 1) G = Fmax (r + 1) (Fintype.card V)) :
    (((r : ℝ) - 1) / r - ε) * ((Fintype.card V).choose 2 : ℝ) ≤ Real.logb 2 (F (r + 1) G) ∧
    (∀ x : V, (((r : ℝ) - 1) / r - 2 * ε) * Fintype.card V ≤
        Real.logb 2 (F (r + 1) G) - Real.logb 2 (F (r + 1) (G.induce ({x}ᶜ : Set V)))) ∧
    (∀ y z : V, y ≠ z → (((r : ℝ) - 1) / r - 2 * ε) * (2 * Fintype.card V - 1) ≤
        Real.logb 2 (F (r + 1) G) - Real.logb 2 (F (r + 1) (G.induce ({y, z}ᶜ : Set V)))) := by
  classical
  set n := Fintype.card V with hnV
  set Q : ℝ := ((r : ℝ) - 1) / r with hQdef
  set B : ℝ := Real.logb 2 (max C 1) with hBdef
  have hr1 : 1 ≤ r := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hB : 0 ≤ B := Real.logb_nonneg one_lt_two (le_max_right _ _)
  have hQr : (r : ℝ) * Q = r - 1 := by rw [hQdef]; field_simp
  have hQ0 : 0 ≤ Q := by rw [hQdef]; exact div_nonneg (by linarith) hr0.le
  have hQ1 : Q ≤ 1 := by rw [hQdef, div_le_one hr0]; linarith
  have hnR : ((n0 + 2 * r + 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast (le_trans (by omega) hN)
  have hn2r : 2 * (r : ℝ) ≤ n := by push_cast at hnR; linarith [(Nat.cast_nonneg n0 : (0 : ℝ) ≤ n0)]
  have hεn : (r : ℝ) + B ≤ 2 * ε * n := by
    have h1 : ((r : ℝ) + B) / (2 * ε) ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (by omega) hN))
    rwa [div_le_iff₀ (by positivity), mul_comm] at h1
  -- the extremal count is at least `2 ^ t_r(n)`
  have hlow : (turanNumber n r : ℝ) ≤ Real.logb 2 (F (r + 1) G) := by
    rw [hext]; exact le_logb_Fmax (by omega)
  obtain ⟨hTn, -⟩ := turan_Q hr1 n
  rw [← hQdef] at hTn
  have hQn : (r : ℝ) ≤ Q * n := by
    have : (r : ℝ) * r ≤ r * (Q * n) := by
      rw [← mul_assoc, hQr]; nlinarith
    exact le_of_mul_le_mul_left this hr0
  refine ⟨?_, ?_, ?_⟩
  · -- density: `(Q - ε) C(n,2) ≤ Q C(n,2) = Q n²/2 - Q n/2 ≤ Q n²/2 - r/2 ≤ t_r(n)`
    rw [Nat.cast_choose_two]
    have hc : (0 : ℝ) ≤ (n : ℝ) * (n - 1) / 2 := by
      have : (1 : ℝ) ≤ n := by linarith
      positivity
    have e : Q * ((n : ℝ) * (n - 1) / 2) = Q * (n : ℝ) ^ 2 / 2 - Q * n / 2 := by ring
    have : (Q - ε) * ((n : ℝ) * (n - 1) / 2) ≤ Q * ((n : ℝ) * (n - 1) / 2) := by nlinarith
    linarith
  · -- one deletion: `t_r(n) - t_r(n-1) ≥ Q n - r`
    intro x
    have hd := logb_delete hup G ({x} : Set V) (Set.ncard_singleton x) (by omega)
    obtain ⟨-, hT1⟩ := turan_Q hr1 (n - 1)
    have hc : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hc, ← hQdef] at hT1
    have e : Q * ((n : ℝ) - 1) ^ 2 / 2 = Q * (n : ℝ) ^ 2 / 2 - Q * n + Q / 2 := by ring
    have e2 : (Q - 2 * ε) * (n : ℝ) = Q * n - 2 * ε * n := by ring
    rw [← hnV] at hd
    rw [← hBdef] at hd
    linarith
  · -- two deletions: `t_r(n) - t_r(n-2) ≥ Q (2n-1) - r`
    intro y z hyz
    have hd := logb_delete hup G ({y, z} : Set V) (Set.ncard_pair hyz) (by omega)
    obtain ⟨-, hT2⟩ := turan_Q hr1 (n - 2)
    have hc : ((n - 2 : ℕ) : ℝ) = n - 2 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hc, ← hQdef] at hT2
    have e : Q * ((n : ℝ) - 2) ^ 2 / 2 = Q * (n : ℝ) ^ 2 / 2 - Q * (2 * n - 1) + Q := by ring
    have e2 : (Q - 2 * ε) * (2 * (n : ℝ) - 1) = Q * (2 * n - 1) - 2 * ε * (2 * n - 1) := by ring
    have h3 : 2 * ε * n ≤ 2 * ε * (2 * (n : ℝ) - 1) := by
      have : (1 : ℝ) ≤ n := by linarith
      nlinarith
    rw [← hnV] at hd
    rw [← hBdef] at hd
    linarith

/-! ## Step 3: the canonical host as `⊤.comap` and the composed export -/

/-- Each vertex goes to the first vertex of its part (parts with a vertex are nonempty). -/
def rep {r : ℕ} (L : ℕ) (m : Fin r → ℕ) :
    (Σ o : Option (Fin r), Fin (sz L m o)) → (Σ o : Option (Fin r), Fin (sz L m o)) :=
  fun x => ⟨x.1, ⟨0, Nat.zero_lt_of_lt x.2.isLt⟩⟩

theorem host_eq_comap {r : ℕ} (L : ℕ) (m : Fin r → ℕ) :
    host L m = (⊤ : SimpleGraph _).comap (rep L m) := by
  ext x y
  change x.1 ≠ y.1 ↔ rep L m x ≠ rep L m y
  constructor
  · intro h e; have e1 := congrArg Sigma.fst e; exact h e1
  · intro h e; apply h
    obtain ⟨o, i⟩ := x; obtain ⟨o', i'⟩ := y
    simp only at e; subst e; rfl

/-- **Stability on extremal hosts.** For `r ≥ 2`, `Hyp52 r`, `Hyp212 r` and `δ > 0` there are `N` and `0 < ε < δ`
such that every extremal canonical host on `n ≥ N` vertices with `2 ≤ L ≤ m i` has at least a
`1 - 2^(-εn)` fraction of `Fmax` valid colourings that are `PerfectRed r δ`. -/
theorem stability {r : ℕ} (hr : 2 ≤ r) (h52 : Hyp52 r) (h212 : Hyp212 r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
      ∀ n : ℕ, N ≤ n → ∀ (L : ℕ) (m : Fin r → ℕ), L + ∑ i, m i = n → 2 ≤ L → (∀ i, L ≤ m i) →
        F (r + 1) (host L m) = Fmax (r + 1) n →
        (1 - (2 : ℝ) ^ (-(ε * n))) * (Fmax (r + 1) n : ℝ) ≤
          (Nat.card {χ : (host L m).EdgeLabeling (Fin 2) //
            Valid (r + 1) χ ∧ PerfectRed r δ (host L m) χ} : ℝ) := by
  obtain ⟨n0, C, h52'⟩ := h52
  obtain ⟨n1, ε, hε, hεδ, H⟩ := h212 δ hδ
  refine ⟨n1 + (n0 + 2 * r + 3 + ⌈((r : ℝ) + Real.logb 2 (max C 1)) / (2 * ε)⌉₊), ε, hε, hεδ, ?_⟩
  intro n hn L m hsum _ _ hext
  have hcard : Fintype.card (Σ o : Option (Fin r), Fin (sz L m o)) = n :=
    (card_host L m).trans hsum
  have hext' : F (r + 1) (host L m) =
      Fmax (r + 1) (Fintype.card (Σ o : Option (Fin r), Fin (sz L m o))) := by rw [hcard]; exact hext
  obtain ⟨P1, P2, P3⟩ := premises hr hε (fun k hk => (h52' k hk).2) (host L m) (by omega) hext'
  have key := H (Σ o : Option (Fin r), Fin (sz L m o)) (host L m) ⟨rep L m, host_eq_comap L m⟩
    (by omega) P1 P2 P3
  rw [hcard, hext] at key
  exact key

end ErdosRothschild.Stability
