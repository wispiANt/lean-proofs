module

public import MCycles
public import MCycles.Six.Joint
public import MCycles.NearMax

@[expose] public section

/-!
# Proofs of the statements in `Challenge.lean`
-/

namespace SavchenkoEight
open Tournament

/-- Counting cycles by closed injective sequences lists every cycle of length `m = k + 1` exactly
`m` times. (Indices are taken modulo `m`.) -/
theorem cycleCount_sequences {V : Type*} [Finite V] (T : Tournament V) (k : ℕ) (hk : 1 ≤ k) :
    (k + 1) * T.cycleCount (k + 1) =
      Nat.card {x : Fin (k + 1) → V // Function.Injective x ∧ ∀ i, T.arc (x i) (x (i + 1))} := by
  exact cycleCount_mul T k hk

/-- A doubly regular tournament with more than one vertex has order `3` modulo `4`. The exact comparison
below concerns orders `n ≡ 3 mod 4`. -/
theorem doublyRegular_order {V : Type*} [Fintype V] (D : Tournament V) (hD : D.DoublyRegular)
    (h2 : 2 ≤ Fintype.card V) : Fintype.card V % 4 = 3 := by
  exact dr_order D hD h2

/-- Doubly regular tournaments exist at every prime order `p ≡ 3 mod 4`. -/
theorem exists_doublyRegular_of_prime {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) :
    ∃ D : Tournament (Fin p), D.DoublyRegular := by
  exact paley_order hp h3

/-- **Strict comparison.** Let `m ≥ 5` be fixed, not a multiple of four. In all large orders every
doubly regular tournament has more `m`-cycles than every tournament that is not doubly regular. -/
theorem cycles_lt_doublyRegular (m : ℕ) (h5 : 5 ≤ m) (h4 : ¬ 4 ∣ m) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ T D : Tournament (Fin n), D.DoublyRegular → ¬ T.DoublyRegular →
      T.cycleCount m < D.cycleCount m := by
  exact strict m h5 h4

/-- **Main theorem.** For every fixed `m ≥ 5` with `4 ∤ m` there is `n₀` such that for every
`n ≥ n₀` with `n ≡ 3 mod 4` for which a doubly regular tournament of order `n` exists, every
tournament of order `n` with the most `m`-cycles is doubly regular. -/
theorem most_cycles_doublyRegular (m : ℕ) (h5 : 5 ≤ m) (h4 : ¬ 4 ∣ m) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → n % 4 = 3 → (∃ D : Tournament (Fin n), D.DoublyRegular) →
      ∀ T : Tournament (Fin n), (∀ T' : Tournament (Fin n), T'.cycleCount m ≤ T.cycleCount m) →
        T.DoublyRegular := by
  obtain ⟨N, hN⟩ := strict m h5 h4
  refine ⟨N, fun n hn _ ⟨D, hD⟩ T hT => ?_⟩
  by_contra h
  exact absurd (hN n hn T D hD h) (not_lt.mpr (hT D))

/-- **Conjecture (14) for `n ≡ 3 mod 4` and `m ≥ 5`.** The maximum of `cₘ` over all tournaments of
order `n` and its maximum over the doubly regular ones are the same number `M`. -/
theorem savchenko_14_three_mod_four (m : ℕ) (h5 : 5 ≤ m) (h4 : ¬ 4 ∣ m) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → n % 4 = 3 → (∃ D : Tournament (Fin n), D.DoublyRegular) →
      ∃ M : ℕ, IsGreatest {c | ∃ T : Tournament (Fin n), T.cycleCount m = c} M ∧
        IsGreatest {c | ∃ T : Tournament (Fin n), T.DoublyRegular ∧ T.cycleCount m = c} M := by
  obtain ⟨N, hN⟩ := strict m h5 h4
  refine ⟨N, fun n hn _ ⟨D, hD⟩ => ?_⟩
  have fin : (Set.range fun T : Tournament (Fin n) => T.cycleCount m).Finite := by
    refine (Set.finite_Iic (Fintype.card (Equiv.Perm (Fin n)))).subset ?_
    rintro _ ⟨T, rfl⟩
    show Set.ncard _ ≤ _
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  obtain ⟨M, ⟨T, hT⟩, hM⟩ := Set.exists_max_image _ id fin ⟨_, D, rfl⟩
  have top : ∀ T' : Tournament (Fin n), T'.cycleCount m ≤ T.cycleCount m := by
    intro T'; have := hM _ ⟨T', rfl⟩; rw [← hT] at this; exact this
  have dr : T.DoublyRegular := by
    by_contra h
    exact absurd (hN n hn T D hD h) (not_lt.mpr (top D))
  refine ⟨T.cycleCount m, ⟨⟨T, rfl⟩, ?_⟩, ⟨⟨T, dr, rfl⟩, ?_⟩⟩
  · rintro _ ⟨T', rfl⟩; exact top T'
  · rintro _ ⟨T', _, rfl⟩; exact top T'

/-- The theorem is not empty: at arbitrarily large orders the maximum of `cₘ` is attained, and
attained only by doubly regular tournaments. -/
theorem most_cycles_attained (m : ℕ) (h5 : 5 ≤ m) (h4 : ¬ 4 ∣ m) (N : ℕ) :
    ∃ n, N ≤ n ∧ n % 4 = 3 ∧ ∃ D : Tournament (Fin n), D.DoublyRegular ∧
      (∀ T : Tournament (Fin n), T.cycleCount m ≤ D.cycleCount m) ∧
      ∀ T : Tournament (Fin n), T.cycleCount m = D.cycleCount m → T.DoublyRegular := by
  obtain ⟨K, hK⟩ := strict m h5 h4
  obtain ⟨K', hK'⟩ := savchenko_14_three_mod_four m h5 h4
  obtain ⟨p, h1, h2, h3⟩ := prime_order (max N (max K K'))
  have a1 : N ≤ p := by omega
  have a2 : K ≤ p := by omega
  have a3 : K' ≤ p := by omega
  obtain ⟨D₀, hD₀⟩ := paley_order h2 h3
  obtain ⟨M, ⟨-, top⟩, ⟨⟨D, hD, rfl⟩, -⟩⟩ := hK' p a3 h3 ⟨D₀, hD₀⟩
  refine ⟨p, a1, h3, D, hD, fun T => top ⟨T, rfl⟩, fun T hT => ?_⟩
  by_contra h
  exact absurd (hK p a2 T D hD h) (by omega)

/-- For every tournament `T` and every nearly doubly regular `S` of the same order
at least nine, the advantage of `T` over `S` at six is at most `5n(n−1)(n−5)/96`. -/
theorem six_cycles_ndr_gap {n : ℕ} (T S : Tournament (Fin n))
    (hS : S.NearlyDoublyRegular) (hn : 9 ≤ n) :
    384 * ((T.cycleCount 6 : ℤ) - S.cycleCount 6) ≤
      20 * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 5) := by
  exact ndr_gap_comparison T S hS hn

/-- Partial answer to (14). The first clause gives the exact equality for eligible
lengths on the doubly regular branch. The second bounds the difference between the
two actual maxima at length six on the nearly doubly regular branch. -/
theorem savchenko_14_partial :
    (∀ m : ℕ, 5 ≤ m → ¬ 4 ∣ m →
      ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → n % 4 = 3 → (∃ D : Tournament (Fin n), D.DoublyRegular) →
        ∃ M : ℕ, IsGreatest {c | ∃ T : Tournament (Fin n), T.cycleCount m = c} M ∧
          IsGreatest {c | ∃ T : Tournament (Fin n), T.DoublyRegular ∧ T.cycleCount m = c} M) ∧
    (∀ n : ℕ, 9 ≤ n → n % 4 = 1 → (∃ S : Tournament (Fin n), S.NearlyDoublyRegular) →
      ∃ M L : ℕ, IsGreatest {c | ∃ T : Tournament (Fin n), T.cycleCount 6 = c} M ∧
        IsGreatest {c | ∃ T : Tournament (Fin n), T.NearlyDoublyRegular ∧ T.cycleCount 6 = c} L ∧
        L ≤ M ∧ 384 * ((M : ℤ) - L) ≤ 20 * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 5)) := by
  refine ⟨savchenko_14_three_mod_four, ?_⟩
  rintro n hn _ ⟨D, hD⟩
  obtain ⟨M, ⟨T, -, rfl⟩, top⟩ := greatest_six (n := n) (fun _ => True) ⟨D, trivial⟩
  obtain ⟨L, ⟨S, hS, rfl⟩, best⟩ :=
    greatest_six (n := n) Tournament.NearlyDoublyRegular ⟨D, hD⟩
  refine ⟨T.cycleCount 6, S.cycleCount 6, ⟨⟨T, rfl⟩, ?_⟩, ⟨⟨S, hS, rfl⟩, best⟩,
    top ⟨S, trivial, rfl⟩, six_cycles_ndr_gap T S hS hn⟩
  rintro _ ⟨U, rfl⟩
  exact top ⟨U, trivial, rfl⟩

/-- Savchenko (12) for arbitrary tournaments, including the equality criterion. -/
theorem five_cycles_upper {V : Type*} [Fintype V] (T : Tournament V)
    (n : ℤ) (hn : n = Fintype.card V) (h4 : n % 4 = 1) (h9 : 9 ≤ n) :
    160 * (T.cycleCount 5 : ℤ) ≤ n * (n - 1) * (n ^ 3 - 4 * n ^ 2 + n - 14) ∧
    (160 * (T.cycleCount 5 : ℤ) = n * (n - 1) * (n ^ 3 - 4 * n ^ 2 + n - 14) ↔
      T.NearlyDoublyRegular) := by
  exact SixGap.five_upper (asSix T) n hn h4 h9

/-- At five, each eligible comparator wins, and only eligible tournaments tie it. -/
theorem five_cycles_extremizers {n : ℕ} (hn : 7 ≤ n) (T D : Tournament (Fin n)) :
    (D.DoublyRegular → T.cycleCount 5 ≤ D.cycleCount 5 ∧
      (T.cycleCount 5 = D.cycleCount 5 ↔ T.DoublyRegular)) ∧
    (D.NearlyDoublyRegular → T.cycleCount 5 ≤ D.cycleCount 5 ∧
      (T.cycleCount 5 = D.cycleCount 5 ↔ T.NearlyDoublyRegular)) := by
  constructor
  · intro h
    apply SixGap.dr_five_le (asSix T) (asSix D) h
    simp only [SixGap.ord, Fintype.card_fin]
    exact_mod_cast hn
  · intro h
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have a := SixGap.ndr_order (asSix D) h
    rw [Fintype.card_fin] at a
    exact SixGap.five_le (asSix T) (asSix D) h rfl (by rw [Fintype.card_fin]; omega)

/-- Explicit finite maxima, witnessed by cyclic tournaments. -/
theorem five_cycles_max :
    IsGreatest {c | ∃ T : Tournament (Fin 9), T.cycleCount 5 = c} 180 ∧
    IsGreatest {c | ∃ T : Tournament (Fin 13), T.cycleCount 5 = c} 1482 := by
  obtain ⟨⟨⟨D, e⟩, a⟩, ⟨⟨S, f⟩, b⟩⟩ := SixGap.five_max
  refine ⟨⟨⟨⟨D.arc, D.irrefl, D.oneArc⟩, e⟩, ?_⟩, ⟨⟨⟨S.arc, S.irrefl, S.oneArc⟩, f⟩, ?_⟩⟩
  · rintro _ ⟨T, rfl⟩; exact a ⟨asSix T, rfl⟩
  · rintro _ ⟨T, rfl⟩; exact b ⟨asSix T, rfl⟩

/-- The polynomial upper bound applies at all orders from seven, including even ones. -/
theorem six_cycles_upper {V : Type*} [Fintype V] (T : Tournament V)
    (n : ℤ) (hn : n = Fintype.card V) (h7 : 7 ≤ n) :
    384 * (T.cycleCount 6 : ℤ) ≤ (n + 1) * n * (n - 1) * (n - 3) * (n ^ 2 - 6 * n + 3) := by
  exact SixGap.six_cycles_upper (asSix T) n hn h7

theorem six_cycles_eq_iff {V : Type*} [Fintype V] (T : Tournament V)
    (n : ℤ) (hn : n = Fintype.card V) (h8 : 8 ≤ n) :
    384 * (T.cycleCount 6 : ℤ) = (n + 1) * n * (n - 1) * (n - 3) * (n ^ 2 - 6 * n + 3) ↔
      T.DoublyRegular := by
  exact SixGap.six_cycles_eq_iff (asSix T) n hn h8

theorem six_cycles_tie_seven :
    ∃ T : Tournament (Fin 7), ¬ T.DoublyRegular ∧ T.cycleCount 6 = 35 := by
  exact ⟨⟨SixGap.tie7.arc, SixGap.tie7.irrefl, SixGap.tie7.oneArc⟩,
    SixGap.tie7_not_dr, SixGap.tie7_count⟩

/-- Joint five/six inequality, without any residue or existence assumption. -/
theorem joint_cycles {V : Type*} [Fintype V] (T : Tournament V)
    (n : ℤ) (hn : n = Fintype.card V) (h9 : 9 ≤ n) :
    1920 * (T.cycleCount 6 : ℤ) +
      (2*n-13) * (n*(n-1)*(n^3-4*n^2+n-14) - 160 * (T.cycleCount 5 : ℤ)) ≤
      5 * ((n+1)*n*(n-1)*(n-3)*(n^2-6*n+3) - 4*n*(n-1)*(2*n-17)) := by
  subst n
  have h := SixGap.joint (asSix T) (by unfold SixGap.ord; exact_mod_cast h9)
  unfold SixGap.ord at h
  exact_mod_cast h

theorem six_cycles_refined {V : Type*} [Fintype V] (T : Tournament V)
    (n : ℤ) (hn : n = Fintype.card V) (h4 : n % 4 = 1) (h9 : 9 ≤ n) :
    384 * (T.cycleCount 6 : ℤ) + 4*n*(n-1)*(2*n-17) ≤
      (n+1)*n*(n-1)*(n-3)*(n^2-6*n+3) := by
  have h := SixGap.six_refined (asSix T) (by omega) (by omega)
  subst n
  unfold SixGap.ord at h
  exact_mod_cast h

theorem joint_ndr_comparison {n : ℕ} (T S : Tournament (Fin n))
    (hS : S.NearlyDoublyRegular) (hn : 9 ≤ n) :
    96 * ((T.cycleCount 6 : ℤ) - S.cycleCount 6) +
      8 * (2*(n : ℤ)-13) * ((S.cycleCount 5 : ℤ) - T.cycleCount 5) ≤
      (n : ℤ) * ((n : ℤ)-1) * (3*(n : ℤ)-8) := by
  have h := SixGap.joint_comparison (asSix T) (asSix S) hS
    (by simp only [SixGap.ord, Fintype.card_fin]; exact_mod_cast hn)
  simp only [SixGap.ord, Fintype.card_fin] at h
  exact_mod_cast h

theorem six_cycles_sharper_gap {n : ℕ} (T S : Tournament (Fin n))
    (hS : S.NearlyDoublyRegular) (hn : 9 ≤ n) :
    96 * ((T.cycleCount 6 : ℤ) - S.cycleCount 6) ≤
      (n : ℤ) * ((n : ℤ)-1) * (3*(n : ℤ)-8) := by
  have h := SixGap.sharper_gap (asSix T) (asSix S) hS (by simpa using hn)
  simp only [SixGap.ord, Fintype.card_fin] at h
  exact_mod_cast h

/-- The six-cycle polynomial is attained for arbitrarily large orders. -/
theorem six_cycles_attained (N : ℕ) : ∃ n, N ≤ n ∧ ∃ D : Tournament (Fin n),
    D.DoublyRegular ∧ (∀ T : Tournament (Fin n), T.cycleCount 6 ≤ D.cycleCount 6) ∧
    384 * (D.cycleCount 6 : ℤ) =
      ((n : ℤ) + 1) * n * (n - 1) * (n - 3) * ((n : ℤ) ^ 2 - 6 * n + 3) := by
  obtain ⟨p, h1, h2, h3⟩ := prime_order (N + 8)
  obtain ⟨D, hD⟩ := exists_doublyRegular_of_prime h2 h3
  have e := (six_cycles_eq_iff D p (by simp) (by omega)).mpr hD
  refine ⟨p, by omega, D, hD, fun T => ?_, e⟩
  have u := six_cycles_upper T p (by simp) (by omega)
  rw [← e] at u
  omega

/-- The strict comparison in (15) at six, even for unrestricted competitors.
The right side is 384 times the random expectation on n+1 vertices. -/
theorem six_cycles_below_random_next {V : Type*} [Fintype V] (T : Tournament V)
    (n : ℤ) (hn : n = Fintype.card V) (h7 : 7 ≤ n) :
    384 * (T.cycleCount 6 : ℤ) < (n+1)*n*(n-1)*(n-2)*(n-3)*(n-4) := by
  have p : 0 < (n+1)*n*(n-1)*(n-3) :=
    mul_pos (mul_pos (mul_pos (by omega) (by omega)) (by omega)) (by omega)
  linarith only [p, six_cycles_upper T n hn h7]

theorem savchenko_14_strengthened :
    (∀ m : ℕ, 5 ≤ m → ¬ 4 ∣ m →
      ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → n % 4 = 3 → (∃ D : Tournament (Fin n), D.DoublyRegular) →
        ∃ M : ℕ, IsGreatest {c | ∃ T : Tournament (Fin n), T.cycleCount m = c} M ∧
          IsGreatest {c | ∃ T : Tournament (Fin n), T.DoublyRegular ∧ T.cycleCount m = c} M) ∧
    (∀ n : ℕ, 9 ≤ n → n % 4 = 1 → (∃ S : Tournament (Fin n), S.NearlyDoublyRegular) →
      ∃ M L : ℕ, IsGreatest {c | ∃ T : Tournament (Fin n), T.cycleCount 6 = c} M ∧
        IsGreatest {c | ∃ T : Tournament (Fin n), T.NearlyDoublyRegular ∧ T.cycleCount 6 = c} L ∧
        L ≤ M ∧ 96 * ((M : ℤ) - L) ≤ (n : ℤ) * ((n : ℤ) - 1) * (3 * (n : ℤ) - 8)) := by
  refine ⟨savchenko_14_three_mod_four, ?_⟩
  rintro n hn _ ⟨D, hD⟩
  obtain ⟨M, ⟨T, -, rfl⟩, top⟩ := greatest_six (n := n) (fun _ => True) ⟨D, trivial⟩
  obtain ⟨L, ⟨S, hS, rfl⟩, best⟩ :=
    greatest_six (n := n) Tournament.NearlyDoublyRegular ⟨D, hD⟩
  refine ⟨T.cycleCount 6, S.cycleCount 6, ⟨⟨T, rfl⟩, ?_⟩, ⟨⟨S, hS, rfl⟩, best⟩,
    top ⟨S, trivial, rfl⟩, six_cycles_sharper_gap T S hS hn⟩
  rintro _ ⟨U, rfl⟩
  exact top ⟨U, trivial, rfl⟩

end SavchenkoEight
