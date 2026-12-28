module

public import FixedProof.Scores.CompA

@[expose] public section

/-!
# The mean over a partner of offset `l`, and over a partner of offset `0` that is completed
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {r : ℕ} {B L κ e : ℤ} {p₁ : ℝ} {R : ℤ}

/-- the `L²` norm of a function of two orders -/
noncomputable def n2 (U V : Finset α) (F : Od U → Od V → ℝ) : ℝ := √(E2 U V fun w w' => F w w' ^ 2)

theorem n2_nonneg (F : Od U → Od V → ℝ) : 0 ≤ n2 U V F := Real.sqrt_nonneg _
theorem n2_sq (F : Od U → Od V → ℝ) : n2 U V F ^ 2 = E2 U V fun w w' => F w w' ^ 2 := Real.sq_sqrt (E2_nonneg fun _ _ => sq_nonneg _)
theorem n2_cs (F H : Od U → Od V → ℝ) : |E2 U V fun w w' => F w w' * H w w'| ≤ n2 U V F * n2 U V H := E2_cs F H

theorem n2_add (F H : Od U → Od V → ℝ) : n2 U V (fun w w' => F w w' + H w w') ≤ n2 U V F + n2 U V H := by
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (n2_nonneg _) (n2_nonneg _), ?_⟩
  have e : (fun w w' => (F w w' + H w w') ^ 2) = fun w w' => F w w' ^ 2 + (2 * (F w w' * H w w') + H w w' ^ 2) := by funext w w'; ring
  rw [e, E2_add, E2_add, E2_mul, ← n2_sq, ← n2_sq]
  nlinarith [(abs_le.1 (n2_cs F H)).2]

theorem n2_mul (c : ℝ) (F : Od U → Od V → ℝ) : n2 U V (fun w w' => c * F w w') = |c| * n2 U V F := by
  unfold n2
  simp only [mul_pow]
  rw [E2_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem n2_sum {ι : Type*} (s : Finset ι) (F : ι → Od U → Od V → ℝ) : n2 U V (fun w w' => ∑ i ∈ s, F i w w') ≤ ∑ i ∈ s, n2 U V (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [n2, E2_const]
  | insert a s ha ih => simp only [sum_insert ha]; exact (n2_add _ _).trans (by gcongr)

theorem n2_mono {F H : Od U → Od V → ℝ} (h : ∀ w w', |F w w'| ≤ |H w w'|) : n2 U V F ≤ n2 U V H :=
  Real.sqrt_le_sqrt (E2_mono fun w w' => sq_le_sq.2 (h w w'))

/-- a bound against every function of the row bounds the norm -/
theorem n2_le_of {F : Od U → Od V → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : |E2 U V fun w w' => F w w' * F w w'| ≤ n2 U V F * a) : n2 U V F ≤ a := by
  rcases (n2_nonneg F).eq_or_lt with h0 | h0
  · rw [← h0]; exact ha
  · have e : E2 U V (fun w w' => F w w' * F w w') = n2 U V F * n2 U V F := by
      rw [← sq, n2_sq]; congr 1; funext w w'; ring
    rw [e, abs_of_nonneg (by positivity)] at h
    exact le_of_mul_le_mul_left h h0

/-- the sizes used here, symmetric in the two sides -/
structure Cmp (M N : ℕ) (B κ e : ℤ) (p₁ : ℝ) : Prop where
  hp : 0 < p₁
  hB : 0 ≤ B
  hM : 0 < M
  hN : 0 < N
  a1 : p₁ * M + B + 1 ≤ κ
  a2 : p₁ * N + B + 1 ≤ e
  b1 : 2 * (κ : ℝ) + 2 * B + 2 + p₁ * M ≤ M
  b2 : 2 * (e : ℝ) + 2 * B + 2 + p₁ * N ≤ N

theorem Cmp.swap {M N : ℕ} (h : Cmp M N B κ e p₁) : Cmp N M B e κ p₁ := ⟨h.hp, h.hB, h.hN, h.hM, h.a2, h.a1, h.b2, h.b1⟩

theorem NumO.cmp {M N : ℕ} (h : NumO r M N B L κ e p₁ R) (hM : 0 < M) (hN : 0 < N) : Cmp M N B κ e p₁ := by
  obtain ⟨hB, hL⟩ := h.LB
  have hp := h.hp
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast h.hr
  have R1 : (2 : ℝ) * B + 2 ≤ R := by
    have h1 := h.hR
    have : (3 : ℤ) ≤ r := by exact_mod_cast h.hr
    have : (2 : ℤ) * B + 2 ≤ R := by nlinarith
    exact_mod_cast this
  have Br : (0 : ℝ) ≤ B := by exact_mod_cast hB
  have k1 := h.k1
  have k1' := h.k1'
  have k2 : (r : ℝ) * κ + 1 ≤ M := by exact_mod_cast h.k2
  have k2' := h.k2'
  have pM : 0 < p₁ * M := mul_pos hp (by exact_mod_cast hM)
  have pN : 0 < p₁ * N := mul_pos hp (by exact_mod_cast hN)
  exact ⟨hp, hB, hM, hN, by linarith, by linarith, by nlinarith, by nlinarith⟩

theorem Cmp.pos (hn : Cmp U.card V.card B κ e p₁) {j l : ℤ} (hj : |j| ≤ B) (hl : |l| ≤ B) :
    ∃ (Q₀ : Finset (Fin U.card)) (T₀ : Finset (Fin V.card)), Disjoint (pI U κ j) Q₀ ∧ Disjoint (pO V e j) T₀ ∧
      Q₀.card = (pI U κ l).card ∧ T₀.card = (pO V e l).card ∧ ((pI U κ j).card : ℤ) = κ + j ∧ ((pO V e j).card : ℤ) = e - j ∧
      (Q₀.card : ℤ) = κ + l ∧ (T₀.card : ℤ) = e - l := by
  have hj' := abs_le.1 hj
  have hl' := abs_le.1 hl
  have pM : 0 ≤ p₁ * U.card := mul_nonneg hn.hp.le (Nat.cast_nonneg _)
  have pN : 0 ≤ p₁ * V.card := mul_nonneg hn.hp.le (Nat.cast_nonneg _)
  have a1 : B + 1 ≤ κ := by exact_mod_cast (by linarith [hn.a1] : (B : ℝ) + 1 ≤ κ)
  have a2 : B + 1 ≤ e := by exact_mod_cast (by linarith [hn.a2] : (B : ℝ) + 1 ≤ e)
  have b1 : 2 * κ + 2 * B + 2 ≤ U.card := by exact_mod_cast (by linarith [hn.b1] : 2 * (κ : ℝ) + 2 * B + 2 ≤ U.card)
  have b2 : 2 * e + 2 * B + 2 ≤ V.card := by exact_mod_cast (by linarith [hn.b2] : 2 * (e : ℝ) + 2 * B + 2 ≤ V.card)
  have c1 : ((iv U.card (κ + j) (κ + j + (κ + l))).card : ℤ) = κ + l := by rw [card_iv (by linarith) (by linarith) (by linarith)]; ring
  have c2 : ((iv V.card (e - j) (e - j + (e - l))).card : ℤ) = e - l := by rw [card_iv (by linarith) (by linarith) (by linarith)]; ring
  have d1 : ((pI U κ l).card : ℤ) = κ + l := by unfold pI; rw [card_iv le_rfl (by linarith) (by linarith)]; ring
  have d2 : ((pO V e l).card : ℤ) = e - l := by unfold pO; rw [card_iv le_rfl (by linarith) (by linarith)]; ring
  exact ⟨iv _ (κ + j) (κ + j + (κ + l)), iv _ (e - j) (e - j + (e - l)), iv_disj le_rfl, iv_disj le_rfl, by omega, by omega,
    by unfold pI; rw [card_iv le_rfl (by linarith) (by linarith)]; ring, by unfold pO; rw [card_iv le_rfl (by linarith) (by linarith)]; ring, c1, c2⟩

/-- `ψ` at the row of offset `n` -/
noncomputable def rw' (κ e n : ℤ) (ψ : Finset α → Finset α → ℝ) (w : Od U) (w' : Od V) : ℝ := ψ (w.im (pI U κ n)) (w'.im (pO V e n))
/-- the mean of `ψ` over a partner of offset `n` disjoint from the row of offset `0` -/
noncomputable def dm (κ e n : ℤ) (ψ : Finset α → Finset α → ℝ) (w : Od U) (w' : Od V) : ℝ :=
  dis2 U V (pI U κ n).card (pO V e n).card ψ (w.im (pI U κ 0)) (w'.im (pO V e 0))

/-- `comp_step` between the offsets `n` and `n + 1` -/
theorem dm_step (hn : Cmp U.card V.card B κ e p₁) {n : ℤ} (h0 : 0 ≤ n) (hB : n + 1 ≤ B) (ψ : Finset α → Finset α → ℝ) :
    n2 U V (fun w w' => dm κ e n (cup U ψ) w w' - dm κ e (n + 1) ψ w w') ≤ 1 / (p₁ ^ 4 * U.card) * n2 U V (rw' κ e (n + 1) ψ) := by
  have hp := hn.hp
  have hU := hn.hM
  have B0 := hn.hB
  have a0 : |(0 : ℤ)| ≤ B := by rw [abs_zero]; linarith
  have a1 : |n| ≤ B := by rw [abs_of_nonneg h0]; linarith
  have a2 : |n + 1| ≤ B := by rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨Q, T, d1, d2, c1, c2, -, -, c5, c6⟩ := hn.pos a0 a1
  obtain ⟨Q₀, T₀, d1', d2', c1', c2', c3, -, c5', c6'⟩ := hn.pos a0 a2
  have n0r : (0 : ℝ) ≤ n := by exact_mod_cast h0
  have n1r : (n : ℝ) + 1 ≤ B := by exact_mod_cast hB
  have y1 := hn.a1
  have y2 := hn.b1
  have q1 : Q₀.card = Q.card + 1 := by omega
  have q2 : T₀.card + 1 = T.card := by omega
  have c3r : ((pI U κ 0).card : ℝ) = κ + 0 := by exact_mod_cast c3
  have c5r : (Q₀.card : ℝ) = κ + (n + 1) := by exact_mod_cast c5'
  have ro : n2 U V (rw' κ e (n + 1) ψ) = √(E2 U V fun w w' => ψ (w.im Q₀) (w'.im T₀) ^ 2) := by
    unfold n2 rw'; rw [E2_row c1' c2' fun A A' => ψ A A' ^ 2]
  refine n2_le_of (mul_nonneg (by positivity) (n2_nonneg _)) ?_
  have key := comp_step hp hU d1 d2 d1' d2' q1 q2 (by rw [c3r]; linarith) (by rw [c5r]; linarith) (by rw [c3r, c5r]; linarith)
    (fun X Y => dis2 U V Q.card T.card (cup U ψ) X Y - dis2 U V Q₀.card T₀.card ψ X Y) ψ
  rw [ro]
  unfold dm
  rw [← c1, ← c2, ← c1', ← c2']
  refine key.trans (le_of_eq ?_)
  unfold n2; ring

theorem cup_n2 (hn : Cmp U.card V.card B κ e p₁) {n : ℤ} (h0 : 0 ≤ n) (hB : n + 1 ≤ B) (ψ : Finset α → Finset α → ℝ) :
    n2 U V (rw' κ e n (cup U ψ)) ≤ n2 U V (rw' κ e (n + 1) ψ) := by
  obtain ⟨-, -, -, -, -, -, c3, c4, c5, c6⟩ := hn.pos (j := n) (l := n + 1) (by rw [abs_of_nonneg h0]; linarith) (by rw [abs_of_nonneg (by linarith)]; linarith)
  obtain ⟨Q₀, T₀, -, -, c1', c2', -, -, c5', c6'⟩ := hn.pos (j := n) (l := n + 1) (by rw [abs_of_nonneg h0]; linarith) (by rw [abs_of_nonneg (by linarith)]; linarith)
  exact Real.sqrt_le_sqrt (up_sq (by omega) (by omega))

/-- **Completing a disjoint partner** costs `C n / m` -/
theorem dm_iter (hn : Cmp U.card V.card B κ e p₁) : ∀ (n : ℕ) (ψ : Finset α → Finset α → ℝ), (n : ℤ) ≤ B →
    n2 U V (fun w w' => dm κ e 0 ((cup U)^[n] ψ) w w' - dm κ e n ψ w w') ≤ n / (p₁ ^ 4 * U.card) * n2 U V (rw' κ e n ψ)
  | 0, ψ, _ => by simp [n2, E2_const]
  | n + 1, ψ, h => by
    have hp := hn.hp
    push_cast at h ⊢
    have i1 := dm_iter hn n (cup U ψ) (by linarith)
    have i2 := dm_step hn (by positivity : (0 : ℤ) ≤ n) h ψ
    have i3 := cup_n2 hn (by positivity : (0 : ℤ) ≤ n) h ψ
    rw [Function.iterate_succ_apply]
    have e : (fun (w : Od U) (w' : Od V) => dm κ e 0 ((cup U)^[n] (cup U ψ)) w w' - dm κ e (n + 1) ψ w w') = fun w w' =>
        (dm κ e 0 ((cup U)^[n] (cup U ψ)) w w' - dm κ e n (cup U ψ) w w') + (dm κ e n (cup U ψ) w w' - dm κ e (n + 1) ψ w w') := by
      funext w w'; ring
    rw [e]
    refine (n2_add _ _).trans ((add_le_add (i1.trans (mul_le_mul_of_nonneg_left i3 (by positivity))) i2).trans (le_of_eq ?_))
    ring

/-- the completed function is the conditional mean given the row of offset `0` -/
theorem cond_iter (hn : Cmp U.card V.card B κ e p₁) (χ : Finset α → Finset α → ℝ) : ∀ (n : ℕ) (ψ : Finset α → Finset α → ℝ), (n : ℤ) ≤ B →
    E2 U V (fun w w' => rw' κ e 0 χ w w' * rw' κ e 0 ((cup U)^[n] ψ) w w') = E2 U V fun w w' => rw' κ e 0 χ w w' * rw' κ e n ψ w w'
  | 0, ψ, _ => rfl
  | n + 1, ψ, h => by
    push_cast at h ⊢
    have n0 : (0 : ℤ) ≤ n := by positivity
    rw [Function.iterate_succ_apply, cond_iter hn χ n (cup U ψ) (by linarith)]
    have pM : 0 ≤ p₁ * U.card := mul_nonneg hn.hp.le (Nat.cast_nonneg _)
    have pN : 0 ≤ p₁ * V.card := mul_nonneg hn.hp.le (Nat.cast_nonneg _)
    have a1 : B + 1 ≤ κ := by exact_mod_cast (by linarith [hn.a1] : (B : ℝ) + 1 ≤ κ)
    have a2 : B + 1 ≤ e := by exact_mod_cast (by linarith [hn.a2] : (B : ℝ) + 1 ≤ e)
    have b1 : 2 * κ + 2 * B + 2 ≤ U.card := by exact_mod_cast (by linarith [hn.b1] : 2 * (κ : ℝ) + 2 * B + 2 ≤ U.card)
    have b2 : 2 * e + 2 * B + 2 ≤ V.card := by exact_mod_cast (by linarith [hn.b2] : 2 * (e : ℝ) + 2 * B + 2 ≤ V.card)
    have ni : ((κ + n).toNat : ℤ) = κ + n := Int.toNat_of_nonneg (by linarith)
    have nk : ((e - n - 1).toNat : ℤ) = e - n - 1 := Int.toNat_of_nonneg (by linarith)
    let i : Fin U.card := ⟨(κ + n).toNat, by omega⟩
    let k : Fin V.card := ⟨(e - n - 1).toNat, by omega⟩
    have hi : (i : ℤ) = κ + n := ni
    have hk : (k : ℤ) = e - n - 1 := nk
    have q1 : insert i (pI U κ n) = pI U κ (n + 1) := by
      ext x; simp only [pI, mem_iv, mem_insert, Fin.ext_iff]; omega
    have q2 : (pO V e n).erase k = pO V e (n + 1) := by
      ext x; simp only [pO, mem_iv, mem_erase, ne_eq, Fin.ext_iff]; omega
    have key := cond_step (P := pI U κ 0) (Q := pI U κ n) (S := pO V e 0) (T := pO V e n) (iv_sub (by linarith)) (iv_sub (by linarith)) (i := i)
      (by simp only [pI, mem_iv]; omega) (k := k) (by simp only [pO, mem_iv]; omega) χ ψ
    rw [q1, q2] at key
    exact key

theorem n2_swap (F : Od U → Od V → ℝ) : n2 V U (fun w' w => F w w') = n2 U V F := by
  unfold n2; rw [E2_swap fun w w' => F w w' ^ 2]

/-- **both signs**: `ψ₀` is the conditional mean of `ψ(X_l)` given `X₀`, and the disjoint means of `ψ₀` and `ψ` are close -/
theorem complete (hn : Cmp U.card V.card B κ e p₁) {l : ℤ} (hl : |l| ≤ B) (ψ : Finset α → Finset α → ℝ) : ∃ ψ₀ : Finset α → Finset α → ℝ,
    n2 U V (fun w w' => dm κ e 0 ψ₀ w w' - dm κ e l ψ w w') ≤ |(l : ℝ)| / (p₁ ^ 4 * (min U.card V.card : ℕ)) * n2 U V (rw' κ e l ψ) ∧
      ∀ χ : Finset α → Finset α → ℝ, E2 U V (fun w w' => rw' κ e 0 χ w w' * rw' κ e 0 ψ₀ w w') = E2 U V fun w w' => rw' κ e 0 χ w w' * rw' κ e l ψ w w' := by
  have hp := hn.hp
  have mU : ((min U.card V.card : ℕ) : ℝ) ≤ U.card := by exact_mod_cast min_le_left _ _
  have mV : ((min U.card V.card : ℕ) : ℝ) ≤ V.card := by exact_mod_cast min_le_right _ _
  have m0 : (0 : ℝ) < ((min U.card V.card : ℕ) : ℝ) := by exact_mod_cast lt_min hn.hM hn.hN
  rcases le_total 0 l with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have hl' : (n : ℤ) ≤ B := by simpa using hl
    refine ⟨(cup U)^[n] ψ, (dm_iter hn n ψ hl').trans ?_, fun χ => cond_iter hn χ n ψ hl'⟩
    refine mul_le_mul_of_nonneg_right ?_ (n2_nonneg _)
    simp only [Int.cast_natCast, Nat.abs_cast]
    gcongr
  · obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
    obtain rfl : l = -n := by linarith
    have hl' : (n : ℤ) ≤ B := by simpa using hl
    let ψ' : Finset α → Finset α → ℝ := fun Y X => ψ X Y
    have pi : ∀ x : ℤ, pI V e x = pO V e (-x) := fun x => by unfold pI pO; rw [sub_neg_eq_add]
    have po : ∀ x : ℤ, pO U κ x = pI U κ (-x) := fun x => by unfold pI pO; rw [sub_eq_add_neg]
    refine ⟨fun X Y => (cup V)^[n] ψ' Y X, ?_, fun χ => ?_⟩
    · have k := dm_iter hn.swap n ψ' hl'
      have e1 : ∀ (x : ℤ) (g : Finset α → Finset α → ℝ) (w' : Od V) (w : Od U), dm (U := V) (V := U) e κ x g w' w = dm κ e (-x) (fun X Y => g Y X) w w' := by
        intro x g w' w
        unfold dm
        rw [pi, po, pi, po, neg_zero]
        exact dis2_swap (U := U) (V := V) _ _ (fun X Y => g Y X) _ _
      have e0 : ∀ (w' : Od V) (w : Od U), rw' (U := V) (V := U) e κ n ψ' w' w = rw' κ e (-n) ψ w w' := by
        intro w' w; unfold rw'; rw [pi, po]
      have e2 : n2 V U (rw' e κ n ψ') = n2 U V (rw' κ e (-n) ψ) := by
        rw [← n2_swap (U := U) (V := V)]
        exact congrArg (n2 V U) (funext fun w' => funext fun w => e0 w' w)
      simp only [e1, neg_zero] at k
      rw [e2, n2_swap fun w w' => dm κ e 0 (fun X Y => (cup V)^[n] ψ' Y X) w w' - dm κ e (-n) ψ w w'] at k
      refine k.trans (mul_le_mul_of_nonneg_right ?_ (n2_nonneg _))
      push_cast
      rw [abs_neg, Nat.abs_cast]
      have := mV
      push_cast at this m0
      gcongr
    · have k := cond_iter hn.swap (fun Y X => χ X Y) n ψ' hl'
      have e1 : ∀ (x : ℤ) (g : Finset α → Finset α → ℝ) (w' : Od V) (w : Od U), rw' (U := V) (V := U) e κ x g w' w = rw' κ e (-x) (fun X Y => g Y X) w w' := by
        intro x g w' w; unfold rw'; rw [pi, po]
      simp only [e1, neg_zero] at k
      rw [E2_swap fun w w' => rw' κ e 0 χ w w' * rw' κ e 0 (fun X Y => (cup V)^[n] ψ' Y X) w w', E2_swap fun w w' => rw' κ e 0 χ w w' * rw' κ e (-n) ψ w w'] at k
      exact k

end Last
