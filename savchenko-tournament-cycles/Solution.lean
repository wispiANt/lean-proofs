module

public import SavEight.Paley
public import SavEight.DoublyRegular
public import SavEight.Bound7

@[expose] public section

/-!
# Savchenko's conjecture on 8-cycles is false: the final theorems

The last section bounds the number of 7-cycles.

The definitions are in `SavEight/Defs.lean`. `Challenge.lean` repeats them with the statements.
-/

namespace SavchenkoEight
open Finset Matrix Tournament

/-- Counting cycles by closed injective sequences lists every cycle of length `m = k + 1` exactly
`m` times. (Indices are taken modulo `m`.) -/
theorem cycleCount_sequences {V : Type*} [Finite V] (T : Tournament V) (k : ℕ) (hk : 1 ≤ k) :
    (k + 1) * T.cycleCount (k + 1) =
      Nat.card {x : Fin (k + 1) → V // Function.Injective x ∧ ∀ i, T.arc (x i) (x (i + 1))} :=
  cycleCount_mul T k hk

/-- Corollary 1 (p. 10 of the paper): the number of 8-cycles of a doubly regular tournament. -/
theorem doublyRegular_eight_cycles {V : Type*} [Fintype V] (D : Tournament V)
    (hD : D.DoublyRegular) (n : ℤ) (hn : n = Fintype.card V) :
    256 * 8 * (D.cycleCount 8 : ℤ) =
      (n + 1) * n * (n - 1) * (n - 3) ^ 2 * (n - 7) * (n ^ 2 - 7 * n + 1) := by
  classical
  obtain ⟨h, dr⟩ := (doublyRegular_iff D).mp hD
  have k3 : K3 (sgn D) = _ := dr_pow h dr 3
  have k4 : K4 (sgn D) = _ := dr_pow h dr 4
  have e := eight_cycles D hD.1
  rw [dr_Th h dr, dr_X h dr, k3, k4, dr_S4 h dr, dr_S6 h dr, dr_S8 h dr, dr_Y h dr] at e
  have q : 256 * 8 * (D.cycleCount 8 : ℚ) = (ord V + 1) * ord V * (ord V - 1) * (ord V - 3) ^ 2 *
      (ord V - 7) * (ord V ^ 2 - 7 * ord V + 1) := by linear_combination e
  subst hn
  simp only [ord] at q
  exact_mod_cast q

/-- **Main theorem.** Reverse the arcs of a cyclic triangle in a doubly regular tournament of
order `n`. The result is regular, and `c₈` changes by `-3 (n - 3) (n - 7) (4 n² - 37 n + 29) / 64`. -/
theorem triangle_reversal {V : Type*} [Fintype V] (D : Tournament V) (hD : D.DoublyRegular)
    {a b c : V} (hab : D.arc a b) (hbc : D.arc b c) (hca : D.arc c a)
    (n : ℤ) (hn : n = Fintype.card V) :
    (D.reverseOn {a, b, c}).Regular ∧
    64 * (((D.reverseOn {a, b, c}).cycleCount 8 : ℤ) - (D.cycleCount 8 : ℤ)) =
      -(3 * (n - 3) * (n - 7) * (4 * n ^ 2 - 37 * n + 29)) := by
  classical
  subst hn
  have t := tri_of D hD hab hbc hca
  have e := sgn_reverse D a b c
  have reg : (D.reverseOn {a, b, c}).Regular := by rw [isSign_iff, e]; exact t.isSign
  refine ⟨reg, ?_⟩
  have h1 := eight_cycles _ reg
  have h0 := eight_cycles D hD.1
  have k3 : K3 (sgn D) = _ := dr_pow t.sign t.dr 3
  have k4 : K4 (sgn D) = _ := dr_pow t.sign t.dr 4
  rw [dr_Th t.sign t.dr, dr_X t.sign t.dr, k3, k4, dr_S4 t.sign t.dr, dr_S6 t.sign t.dr,
    dr_S8 t.sign t.dr, dr_Y t.sign t.dr] at h0
  rw [e, t.Th_rev, t.X_rev, t.K3_rev, t.K4_rev, t.S4_rev, t.S6_rev, t.S8_rev, t.Y_rev] at h1
  have q : 64 * (((D.reverseOn {a, b, c}).cycleCount 8 : ℚ) - (D.cycleCount 8 : ℚ)) =
      -(3 * (ord V - 3) * (ord V - 7) * (4 * ord V ^ 2 - 37 * ord V + 29)) := by
    linear_combination (h1 - h0) / 32
  simp only [ord] at q
  exact_mod_cast q

/-- Doubly regular tournaments exist at every prime order `p ≡ 3 mod 4`. -/
theorem exists_doublyRegular_of_prime {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) :
    ∃ D : Tournament (Fin p), D.DoublyRegular :=
  paley_order hp h3

/-- Doubly regular tournaments exist at arbitrarily large orders. -/
theorem doublyRegular_orders_unbounded (N : ℕ) :
    ∃ n, N ≤ n ∧ ∃ D : Tournament (Fin n), D.DoublyRegular := by
  obtain ⟨p, h1, h2, h3⟩ := prime_order N
  exact ⟨p, le_of_lt h1, exists_doublyRegular_of_prime h2 h3⟩

/-- The lower bound fails at every order `n ≥ 11` at which a doubly regular tournament exists, for
every choice of `DRₙ`. -/
theorem lower_bound_fails {n : ℕ} (hn : 11 ≤ n) (D : Tournament (Fin n)) (hD : D.DoublyRegular) :
    ∃ T : Tournament (Fin n), T.Regular ∧ T.cycleCount 8 < D.cycleCount 8 := by
  obtain ⟨a, b, c, h1, h2, h3⟩ := exists_triangle D hD.1 (by rw [Fintype.card_fin]; omega)
  obtain ⟨r, e⟩ := triangle_reversal D hD h1 h2 h3 (n : ℤ) (by simp)
  refine ⟨_, r, ?_⟩
  have n11 : (11 : ℤ) ≤ n := by exact_mod_cast hn
  have p1 : 0 < 4 * (n : ℤ) ^ 2 - 37 * n + 29 := by nlinarith
  have p2 : 0 < 3 * ((n : ℤ) - 3) * (n - 7) * (4 * (n : ℤ) ^ 2 - 37 * n + 29) :=
    mul_pos (mul_pos (by linarith) (by linarith)) p1
  have : ((D.reverseOn {a, b, c}).cycleCount 8 : ℤ) < D.cycleCount 8 := by linarith
  exact_mod_cast this

/-- The lower half of the conjecture alone is false, also for large orders only. -/
theorem lower_half_false : ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ D T : Tournament (Fin n),
    D.DoublyRegular → T.Regular → D.cycleCount 8 ≤ T.cycleCount 8 := by
  rintro ⟨N, H⟩
  obtain ⟨n, h1, D, hD⟩ := doublyRegular_orders_unbounded (N + 11)
  obtain ⟨T, r, lt⟩ := lower_bound_fails (by omega) D hD
  exact absurd (H n (by omega) D T hD r) (by omega)

/-- **Conjecture 1 is false.** -/
theorem conjecture1_false : ¬ Conjecture1 := by
  rintro ⟨N, H⟩
  obtain ⟨p, h1, h2, h3⟩ := prime_order (N + 11)
  obtain ⟨δ, rfl⟩ : ∃ δ, p = 2 * δ + 1 := ⟨p / 2, by omega⟩
  obtain ⟨D, hD⟩ := exists_doublyRegular_of_prime h2 h3
  obtain ⟨T, r, lt⟩ := lower_bound_fails (by omega) D hD
  exact absurd ((H δ (by omega) T r).1 D hD) (by omega)

/-! ### Second result: 7-cycles -/

/-- The number of 7-cycles of a doubly regular tournament. -/
theorem doublyRegular_seven_cycles {V : Type*} [Fintype V] (D : Tournament V)
    (hD : D.DoublyRegular) (n : ℤ) (hn : n = Fintype.card V) :
    896 * (D.cycleCount 7 : ℤ) =
      (n + 1) * n * (n - 1) * (n - 3) * (n - 5) * (n ^ 2 - 6 * n + 1) := by
  classical
  have h := (doublyRegular_iff D).mp hD
  have e2 := h.1.E2_of_doublyRegular h.2
  have z : dE (sgn D) = 0 := by
    ext i j
    by_cases g : i = j
    · subst g; rw [h.1.dE_diag]; rfl
    · rw [h.1.dE_apply, h.2 i j g]; simp [g]
  have e := seven_gap D hD.1
  have q : 896 * (D.cycleCount 7 : ℚ) = (ord V + 1) * ord V * (ord V - 1) * (ord V - 3) *
      (ord V - 5) * (ord V ^ 2 - 6 * ord V + 1) := by
    simp only [e2, Ze, E3, Tr3, z, Matrix.zero_apply, Matrix.mul_zero, trace_zero] at e
    norm_num at e
    linarith
  subst hn
  simp only [ord] at q
  exact_mod_cast q

/-- **Upper half of the 7-cycle bound (p. 3 of the paper), order at least 17.** The number of
7-cycles of a regular tournament is at most the polynomial `c₇(DRₙ)`, also when `n ≡ 1 mod 4`.
Equality holds exactly for the doubly regular tournaments. -/
theorem seven_cycles_upper {V : Type*} [Fintype V] (T : Tournament V) (hT : T.Regular)
    (n : ℤ) (hn : n = Fintype.card V) (h17 : 17 ≤ n) :
    896 * (T.cycleCount 7 : ℤ) ≤
      (n + 1) * n * (n - 1) * (n - 3) * (n - 5) * (n ^ 2 - 6 * n + 1) ∧
    (896 * (T.cycleCount 7 : ℤ) =
      (n + 1) * n * (n - 1) * (n - 3) * (n - 5) * (n ^ 2 - 6 * n + 1) ↔ T.DoublyRegular) := by
  classical
  have h := (isSign_iff T).mp hT
  have n17 : 17 ≤ ord V := by
    rw [hn] at h17; unfold ord; exact_mod_cast h17
  have e := seven_gap T hT
  have d := h.deficit n17
  have nn := h.E2_nonneg
  refine ⟨?_, fun q => ?_, fun hD => doublyRegular_seven_cycles T hD n hn⟩
  · have q : 896 * (T.cycleCount 7 : ℚ) ≤ (ord V + 1) * ord V * (ord V - 1) * (ord V - 3) *
        (ord V - 5) * (ord V ^ 2 - 6 * ord V + 1) := by linarith
    subst hn
    simp only [ord] at q
    exact_mod_cast q
  · have q' : 896 * (T.cycleCount 7 : ℚ) = (ord V + 1) * ord V * (ord V - 1) * (ord V - 3) *
        (ord V - 5) * (ord V ^ 2 - 6 * ord V + 1) := by
      subst hn; simp only [ord]; exact_mod_cast q
    exact (doublyRegular_iff T).mpr ⟨h, h.doublyRegular_of_E2 (by linarith)⟩

/-- The same bound against an actual doubly regular tournament. -/
theorem seven_cycles_le {V : Type*} [Fintype V] (h17 : 17 ≤ Fintype.card V)
    (T D : Tournament V) (hT : T.Regular) (hD : D.DoublyRegular) :
    T.cycleCount 7 ≤ D.cycleCount 7 := by
  have a := (seven_cycles_upper T hT _ rfl (by exact_mod_cast h17)).1
  rw [← doublyRegular_seven_cycles D hD _ rfl] at a
  have : (T.cycleCount 7 : ℤ) ≤ D.cycleCount 7 := by linarith
  exact_mod_cast this

end SavchenkoEight
