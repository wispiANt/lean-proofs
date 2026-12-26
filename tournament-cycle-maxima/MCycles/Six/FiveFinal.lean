module

public import MCycles.Six.Bound5
public import MCycles.Six.Examples
public import Mathlib.Order.Bounds.Basic

@[expose] public section

/-!
# Final forms of the theorems
-/

namespace SixGap
open Finset Matrix Tournament
open scoped Classical

theorem pm {x : ℚ} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  rwa [sq, mul_self_eq_one_iff] at h

section
variable {V : Type*} [Fintype V]

theorem signMatrix_mul (T : Tournament V) (i j : V) :
    (T.signMatrix * T.signMatrixᵀ) i j = mZ T i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]; rfl

theorem ndr_iff_matrix (T : Tournament V) :
    T.NearlyDoublyRegular ↔ T.Regular ∧
      ∀ i j, i ≠ j → (T.signMatrix * T.signMatrixᵀ) i j = 1 ∨
        (T.signMatrix * T.signMatrixᵀ) i j = -3 := by
  rw [nearlyDoublyRegular_iff]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j =>
    imp_congr_right fun _ => ?_
  rw [signMatrix_mul, mM_cast]
  generalize mZ T i j = z
  constructor
  · intro h
    have h : (z - 1) * (z + 3) = 0 := by
      have : (z + 1) ^ 2 = 4 := by exact_mod_cast h
      linear_combination this
    rcases mul_eq_zero.mp h with a | a
    · left; omega
    · right; omega
  · rintro (rfl | rfl) <;> norm_num

theorem card_out_in (T : Tournament V) (v : V) :
    {w | T.arc v w}.ncard + {w | T.arc w v}.ncard + 1 = Fintype.card V := by
  have e : ((({w | T.arc v w}.ncard + {w | T.arc w v}.ncard + 1 : ℕ)) : ℚ) =
      (Fintype.card V : ℕ) := by
    push_cast
    simp only [ncard_sum, ← sum_add_distrib]
    have : ∀ w, (if T.arc v w then (1 : ℚ) else 0) + (if T.arc w v then 1 else 0) =
        1 - if v = w then 1 else 0 := by
      intro w; have := T.irrefl v
      by_cases h : v = w
      · subst h; simp [this]
      · have := T.oneArc v w h
        split_ifs <;> first | (exfalso; tauto) | norm_num
    simp [this, sum_sub_distrib]
  exact_mod_cast e

theorem ndr_order [Nonempty V] (D : Tournament V) (hD : D.NearlyDoublyRegular) :
    Fintype.card V % 4 = 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have a := card_out_in D v
  have b := hD.1 v
  have c := (hD.2 v).1.1
  rw [Nat.card_coe_set_eq, Nat.even_iff] at c
  omega

/-- Near regular tournaments are the regular ones with one vertex removed. -/
theorem nearRegular_delete {V : Type*} [Finite V] (T : Tournament V) :
    T.NearRegular ↔ ∃ R : Tournament (Option V), R.Regular ∧
      ∀ v w, R.arc (some v) (some w) ↔ T.arc v w := by
  have := Fintype.ofFinite V
  rw [nearRegular_iff_rs]
  constructor
  · intro h
    let R : Tournament (Option V) :=
      { arc := fun x y => match x, y with
          | some v, some w => T.arc v w
          | some v, none => rs (sgn T) v = -1
          | none, some v => rs (sgn T) v = 1
          | none, none => False
        irrefl := by rintro (_ | v); exacts [id, T.irrefl v]
        oneArc := by
          have k : ∀ v, rs (sgn T) v = -1 ↔ ¬ rs (sgn T) v = 1 := by
            intro v
            rcases pm (h v) with a | a <;> rw [a] <;> norm_num
          rintro (_ | v) (_ | w) ne
          · exact absurd rfl ne
          · show rs (sgn T) w = 1 ↔ ¬ rs (sgn T) w = -1
            rw [k]; simp
          · exact k v
          · exact T.oneArc v w fun e => ne (by rw [e]) }
    refine ⟨R, ?_, fun _ _ => Iff.rfl⟩
    have col : ∀ v, sgn R (some v) none = -rs (sgn T) v := by
      intro v
      rcases pm (h v) with a | a
      · rw [(sgn_isSkew R).skew none (some v), sgn_of_arc R (show R.arc none (some v) from a), a]
      · rw [sgn_of_arc R (show R.arc (some v) none from a), a]; norm_num
    rw [regular_iff]
    rintro (_ | v)
    · rw [rs, Fintype.sum_option, (sgn_isSkew R).diag]
      simp only [(sgn_isSkew R).skew (some _) none, col, neg_neg, (sgn_isSkew T).sum_s, add_zero]
    · rw [rs, Fintype.sum_option, col]
      have : ∑ w, sgn R (some v) (some w) = rs (sgn T) v := rfl
      rw [this]; ring
  · rintro ⟨R, hR, ha⟩ v
    have r := (regular_iff R).mp hR (some v)
    rw [rs, Fintype.sum_option] at r
    have : ∑ w, sgn R (some v) (some w) = rs (sgn T) v := by
      simp only [rs, sgn, ha]
    rw [this] at r
    have := (sgn_isSkew R).sq (some v) none (by simp)
    linear_combination this + (rs (sgn T) v - sgn R (some v) none) * r

theorem ndr_five (D : Tournament V) (hD : D.NearlyDoublyRegular) (n : ℤ)
    (hn : n = Fintype.card V) :
    160 * (D.cycleCount 5 : ℤ) = n * (n - 1) * (n ^ 3 - 4 * n ^ 2 + n - 14) := by
  obtain ⟨r, m⟩ := (nearlyDoublyRegular_iff D).mp hD
  have e := deficit_eq_zero D r m
  have o : ord V = (n : ℚ) := by rw [hn, ord]; norm_num
  rw [o] at e
  have : (160 * (D.cycleCount 5 : ℤ) : ℚ) = n * (n - 1) * (n ^ 3 - 4 * n ^ 2 + n - 14) := by
    push_cast; linarith
  exact_mod_cast this

theorem five_upper (T : Tournament V) (n : ℤ) (hn : n = Fintype.card V) (h4 : n % 4 = 1)
    (h9 : 9 ≤ n) :
    160 * (T.cycleCount 5 : ℤ) ≤ n * (n - 1) * (n ^ 3 - 4 * n ^ 2 + n - 14) ∧
    (160 * (T.cycleCount 5 : ℤ) = n * (n - 1) * (n ^ 3 - 4 * n ^ 2 + n - 14) ↔
      T.NearlyDoublyRegular) := by
  obtain ⟨a, b⟩ := deficit_nonneg T (by omega) (by omega)
  have o : ord V = (n : ℚ) := by rw [hn, ord]; norm_num
  rw [o] at a b
  refine ⟨?_, ?_⟩
  · have : (160 * (T.cycleCount 5 : ℤ) : ℚ) ≤ n * (n - 1) * (n ^ 3 - 4 * n ^ 2 + n - 14) := by
      push_cast; linarith
    exact_mod_cast this
  · rw [nearlyDoublyRegular_iff, ← b, sub_eq_zero, eq_comm]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h

theorem five_le {W : Type*} [Fintype W] (T : Tournament V) (D : Tournament W)
    (hD : D.NearlyDoublyRegular) (hc : Fintype.card V = Fintype.card W)
    (h9 : 9 ≤ Fintype.card V) :
    T.cycleCount 5 ≤ D.cycleCount 5 ∧
    (T.cycleCount 5 = D.cycleCount 5 ↔ T.NearlyDoublyRegular) := by
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have o := ndr_order D hD
  obtain ⟨a, b⟩ := five_upper T (Fintype.card V : ℤ) rfl (by omega) (by omega)
  have c := ndr_five D hD (Fintype.card V : ℤ) (by exact_mod_cast hc)
  rw [← c] at a b
  exact ⟨by omega, by rw [← b]; omega⟩

end

theorem five_max :
    IsGreatest {c | ∃ T : Tournament (Fin 9), T.cycleCount 5 = c} 180 ∧
    IsGreatest {c | ∃ T : Tournament (Fin 13), T.cycleCount 5 = c} 1482 := by
  refine ⟨⟨⟨rotNine, ?_⟩, ?_⟩, ⟨⟨rotThirteen, ?_⟩, ?_⟩⟩
  · have := ndr_five _ rotNine_nearlyDoublyRegular 9 (by simp)
    norm_num at this; omega
  · rintro _ ⟨T, rfl⟩
    have := (five_upper T 9 (by simp) (by norm_num) (by norm_num)).1
    norm_num at this; omega
  · have := ndr_five _ rotThirteen_nearlyDoublyRegular 13 (by simp)
    norm_num at this; omega
  · rintro _ ⟨T, rfl⟩
    have := (five_upper T 13 (by simp) (by norm_num) (by norm_num)).1
    norm_num at this; omega

end SixGap
