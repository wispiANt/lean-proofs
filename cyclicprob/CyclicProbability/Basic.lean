module
/- Modified by wispiANt to use public imports and an exposed public section. -/
/-
Copyright (c) 2026 Lean Research Lab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Proof Worker 4.2
-/
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Cyclic Probability: Core Definitions, Dedekind-ψ Identity, and p-Group Formula

For a finite group `G`, the cyclic probability `cyclicProb G` (`θ(G)`) is the rational
probability `|{(x, y) ∈ G × G : ⟨x, y⟩ is cyclic}| / |G|^2`.

In this file we establish:
1. Arithmetic properties of the Dedekind ψ-function `dedekindPsi` and Jordan's second
   totient `jordanJ2`, including `n.totient * dedekindPsi n = jordanJ2 n`, coprime
   multiplicativity, prime-power formulas, and `∑ d ∈ n.divisors, jordanJ2 d = n ^ 2`.
2. Exact counting of generating pairs in finite cyclic groups (`jordanJ2 |C|`), the
   cyclic-subgroup sum `|G|^2 θ(G) = ∑_{C ≤ G cyclic} J_2(|C|)`, and the element-order
   identity `|G|^2 θ(G) = ∑_{g ∈ G} ψ_D(o(g))`.
3. Isomorphism invariance, `θ(G) = 1 ↔ IsCyclic G`, `θ(G) ≤ cp(G)`, quotient monotonicity
   `θ(G) ≤ θ(G ⧸ N)`, coprime direct-product multiplicativity, and the exact `p`-group
   bridge `|P|^2 θ(P) = 1 + ((p + 1) / p) * (ψ(P) - 1)`.
-/

@[expose] public section
namespace CyclicProbability

open scoped BigOperators

/-! ### Arithmetic functions: Dedekind ψ and Jordan J₂ -/

/-- The Dedekind ψ-function `ψ_D(n) = n ∏_{p ∣ n} (1 + 1/p)`, defined on `ℕ`. -/
def dedekindPsi (n : ℕ) : ℕ :=
  (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p + 1)

/-- Jordan's second totient function `J₂(n) = n^2 ∏_{p ∣ n} (1 - 1/p^2)`, defined on `ℕ`. -/
def jordanJ2 (n : ℕ) : ℕ :=
  (n ^ 2 / ∏ p ∈ n.primeFactors, p ^ 2) * ∏ p ∈ n.primeFactors, (p ^ 2 - 1)

@[simp]
theorem dedekindPsi_zero : dedekindPsi 0 = 0 := by
  simp [dedekindPsi]

@[simp]
theorem dedekindPsi_one : dedekindPsi 1 = 1 := by
  simp [dedekindPsi]

@[simp]
theorem jordanJ2_zero : jordanJ2 0 = 0 := by
  simp [jordanJ2]

@[simp]
theorem jordanJ2_one : jordanJ2 1 = 1 := by
  simp [jordanJ2]

theorem totient_mul_dedekindPsi (n : ℕ) : n.totient * dedekindPsi n = jordanJ2 n := by
  set P := ∏ p ∈ n.primeFactors, p
  have hPpos : 0 < P := Finset.prod_pos fun p hp ↦ Nat.pos_of_mem_primeFactors hp
  obtain ⟨q, hq⟩ := Nat.prod_primeFactors_dvd n
  have hdiv1 : n / P = q := by
    rw [hq, Nat.mul_div_cancel_left q hPpos]
  have hprod_sq : (∏ p ∈ n.primeFactors, p ^ 2) = P ^ 2 := by
    rw [Finset.prod_pow]
  have hdiv2 : n ^ 2 / (∏ p ∈ n.primeFactors, p ^ 2) = q ^ 2 := by
    rw [hprod_sq, hq, mul_pow, Nat.mul_div_cancel_left (q ^ 2) (pow_pos hPpos 2)]
  rw [Nat.totient_eq_div_primeFactors_mul, dedekindPsi, jordanJ2, hdiv1, hdiv2]
  have hmul :
      (∏ p ∈ n.primeFactors, (p - 1)) * (∏ p ∈ n.primeFactors, (p + 1)) =
        ∏ p ∈ n.primeFactors, (p ^ 2 - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [mul_comm (p - 1), ← Nat.sq_sub_sq, one_pow]
  calc
    (q * ∏ p ∈ n.primeFactors, (p - 1)) * (q * ∏ p ∈ n.primeFactors, (p + 1))
        = q ^ 2 * ((∏ p ∈ n.primeFactors, (p - 1)) * (∏ p ∈ n.primeFactors, (p + 1))) := by ring
    _ = q ^ 2 * ∏ p ∈ n.primeFactors, (p ^ 2 - 1) := by rw [hmul]

theorem dedekindPsi_mul {m n : ℕ} (h : m.Coprime n) :
    dedekindPsi (m * n) = dedekindPsi m * dedekindPsi n := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hpf : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors :=
    Nat.primeFactors_mul hm0 hn0
  have hdisj : Disjoint m.primeFactors n.primeFactors := h.disjoint_primeFactors
  set Pm := ∏ p ∈ m.primeFactors, p
  set Pn := ∏ p ∈ n.primeFactors, p
  have hPm : 0 < Pm := Finset.prod_pos fun p hp ↦ Nat.pos_of_mem_primeFactors hp
  have hPn : 0 < Pn := Finset.prod_pos fun p hp ↦ Nat.pos_of_mem_primeFactors hp
  obtain ⟨qm, hqm⟩ := Nat.prod_primeFactors_dvd m
  obtain ⟨qn, hqn⟩ := Nat.prod_primeFactors_dvd n
  have hdivm : m / Pm = qm := by rw [hqm, Nat.mul_div_cancel_left qm hPm]
  have hdivn : n / Pn = qn := by rw [hqn, Nat.mul_div_cancel_left qn hPn]
  have hdivmn : (m * n) / (Pm * Pn) = qm * qn := by
    have hmn : m * n = (Pm * Pn) * (qm * qn) := by rw [hqm, hqn]; ring
    rw [hmn, Nat.mul_div_cancel_left (qm * qn) (mul_pos hPm hPn)]
  rw [dedekindPsi, dedekindPsi, dedekindPsi, hpf,
    Finset.prod_union hdisj, Finset.prod_union hdisj]
  change ((m * n) / (Pm * Pn)) *
      ((∏ p ∈ m.primeFactors, (p + 1)) * ∏ p ∈ n.primeFactors, (p + 1)) =
    ((m / Pm) * ∏ p ∈ m.primeFactors, (p + 1)) *
      ((n / Pn) * ∏ p ∈ n.primeFactors, (p + 1))
  rw [hdivm, hdivn, hdivmn]
  ring

theorem jordanJ2_mul {m n : ℕ} (h : m.Coprime n) :
    jordanJ2 (m * n) = jordanJ2 m * jordanJ2 n := by
  rw [← totient_mul_dedekindPsi, ← totient_mul_dedekindPsi, ← totient_mul_dedekindPsi,
    Nat.totient_mul h, dedekindPsi_mul h]
  ring

theorem dedekindPsi_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    dedekindPsi (p ^ k) = p ^ (k - 1) * (p + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hpf : (p ^ (j + 1)).primeFactors = {p} :=
    Nat.primeFactors_prime_pow (Nat.succ_ne_zero j) hp
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [dedekindPsi, hpf, Finset.prod_singleton, Finset.prod_singleton,
    pow_succ, Nat.mul_div_cancel _ hp.pos]

theorem jordanJ2_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    jordanJ2 (p ^ k) = p ^ (2 * k - 2) * (p ^ 2 - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.succ_eq_add_one]
  rw [← totient_mul_dedekindPsi, Nat.totient_prime_pow_succ hp j,
    dedekindPsi_prime_pow hp (Nat.succ_pos j)]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hmul : (p - 1) * (p + 1) = p ^ 2 - 1 := by
    rw [mul_comm, ← Nat.sq_sub_sq, one_pow]
  have hexp : 2 * (j + 1) - 2 = j + j := by omega
  rw [hexp, pow_add]
  calc
    p ^ j * (p - 1) * (p ^ j * (p + 1)) = p ^ j * p ^ j * ((p - 1) * (p + 1)) := by ring
    _ = p ^ j * p ^ j * (p ^ 2 - 1) := by rw [hmul]

theorem dedekindPsi_pos {n : ℕ} (hn : 0 < n) : 0 < dedekindPsi n := by
  set P := ∏ p ∈ n.primeFactors, p
  have hPpos : 0 < P := Finset.prod_pos fun p hp ↦ Nat.pos_of_mem_primeFactors hp
  obtain ⟨q, hq⟩ := Nat.prod_primeFactors_dvd n
  have hqpos : 0 < q := by
    rcases eq_or_ne q 0 with rfl | hq0
    · rw [mul_zero] at hq; omega
    · exact Nat.pos_of_ne_zero hq0
  have hdiv : n / P = q := by rw [hq, Nat.mul_div_cancel_left q hPpos]
  rw [dedekindPsi, hdiv]
  exact mul_pos hqpos (Finset.prod_pos fun p _ ↦ Nat.succ_pos p)

theorem jordanJ2_pos {n : ℕ} (hn : 0 < n) : 0 < jordanJ2 n := by
  rw [← totient_mul_dedekindPsi]
  exact mul_pos (Nat.totient_pos.mpr hn) (dedekindPsi_pos hn)

theorem sum_divisors_jordanJ2_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∑ d ∈ (p ^ k).divisors, jordanJ2 d = p ^ (2 * k) := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  change ∑ i ∈ Finset.range (k + 1), jordanJ2 (p ^ i) = p ^ (2 * k)
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, jordanJ2_prime_pow hp (Nat.succ_pos j)]
    have hexp : 2 * (j + 1) - 2 = 2 * j := by omega
    have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
    rw [hexp]
    zify [hp2]
    ring

theorem sum_divisors_jordanJ2 {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, jordanJ2 d = n ^ 2 := by
  let F : ℕ → ℕ := fun m ↦ ∑ d ∈ m.divisors, jordanJ2 d
  have hF1 : F 1 = 1 := by simp [F]
  have hFmul : ∀ {a b : ℕ}, a.Coprime b → F (a * b) = F a * F b := by
    intro a b hab
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [F]
    rcases eq_or_ne b 0 with rfl | hb0
    · simp [F]
    dsimp [F]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
      rw [Nat.mem_divisors]
      exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero ha0 hb0⟩
    · rintro ⟨d₁, d₂⟩ hp₁ ⟨e₁, e₂⟩ hp₂ heq
      dsimp at heq
      rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp₁ hp₂
      have hc1 : d₁.Coprime e₂ := (hab.coprime_dvd_left hp₁.1.1).coprime_dvd_right hp₂.2.1
      have hc2 : e₁.Coprime d₂ := (hab.coprime_dvd_left hp₂.1.1).coprime_dvd_right hp₁.2.1
      have hd1 : d₁ = e₁ := Nat.dvd_antisymm
        (hc1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right d₁ d₂))
        (hc2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right e₁ e₂))
      subst hd1
      have hp1pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hp₁.1.1 (Nat.pos_of_ne_zero ha0)
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp1pos heq)
    · intro d hd
      rw [Nat.mem_divisors] at hd
      refine ⟨(d.gcd a, d.gcd b), ?_, ?_⟩
      · rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
        exact ⟨⟨Nat.gcd_dvd_right d a, ha0⟩, ⟨Nat.gcd_dvd_right d b, hb0⟩⟩
      · dsimp
        rw [← hab.gcd_mul d, Nat.gcd_eq_left hd.1]
    · intro p hp
      rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
      exact (jordanJ2_mul ((hab.coprime_dvd_left hp.1.1).coprime_dvd_right hp.2.1)).symm
  change F n = n ^ 2
  rw [Nat.multiplicative_factorization F (@hFmul) hF1 hn]
  nth_rw 2 [← Nat.prod_factorization_pow_eq_self hn]
  unfold Finsupp.prod
  dsimp [F]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [sum_divisors_jordanJ2_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  ring

/-! ### Generating pairs in a finite cyclic group -/

section CyclicGeneratingPairs

open scoped Classical in
theorem card_closure_pair_eq_top {α : Type*} [Group α] [Fintype α] [IsCyclic α] :
    (Finset.univ.filter fun p : α × α ↦ Subgroup.closure ({p.1, p.2} : Set α) = ⊤).card =
      jordanJ2 (Fintype.card α) := by
  set n := Fintype.card α
  have hn0 : 0 < n := Fintype.card_pos
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := α)
  rw [Nat.card_eq_fintype_card] at hg
  have hzg_top : Subgroup.zpowers g = ⊤ := by
    have hcard : Fintype.card (Subgroup.zpowers g) = n := by
      rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hg]
    have hsub : (Finset.univ.filter fun x : α ↦ x ∈ Subgroup.zpowers g) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
        rw [Finset.card_univ, ← Fintype.card_subtype, hcard])
    ext x
    simp only [Subgroup.mem_top, iff_true]
    have hx : x ∈ Finset.univ.filter (fun y : α ↦ y ∈ Subgroup.zpowers g) := by
      rw [hsub]; exact Finset.mem_univ x
    exact (Finset.mem_filter.mp hx).2
  have hsub_pow : ∀ {m : ℕ}, m ∣ n →
      Fintype.card (Subgroup.zpowers (g ^ (n / m))) = m ∧
      ∀ x : α, x ^ m = 1 ↔ x ∈ Subgroup.zpowers (g ^ (n / m)) := by
    intro m hm
    have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm hn0
    have hord : orderOf (g ^ (n / m)) = m := by
      rw [orderOf_pow, hg, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hm),
        Nat.div_div_self hm hn0.ne']
    have hcard : Fintype.card (Subgroup.zpowers (g ^ (n / m))) = m := by
      rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hord]
    refine ⟨hcard, fun x ↦ ⟨fun hxm ↦ ?_, fun hx ↦ ?_⟩⟩
    · have hxmem : x ∈ Subgroup.zpowers g := by rw [hzg_top]; trivial
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxmem
      have hpow1 : g ^ (k * (m : ℤ)) = 1 := by
        rw [zpow_mul, zpow_natCast]; exact hxm
      have hdvdZ : (orderOf g : ℤ) ∣ k * (m : ℤ) := orderOf_dvd_iff_zpow_eq_one.mpr hpow1
      rw [hg] at hdvdZ
      have hn_eq : (n : ℤ) = ((n / m : ℕ) : ℤ) * (m : ℤ) := by
        exact_mod_cast (Nat.div_mul_cancel hm).symm
      rw [hn_eq] at hdvdZ
      have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast hmpos.ne'
      obtain ⟨q, hq⟩ := (mul_dvd_mul_iff_right hmZ).mp hdvdZ
      refine Subgroup.mem_zpowers_iff.mpr ⟨q, ?_⟩
      rw [hq, ← zpow_natCast, ← zpow_mul]
    · have h1 : (⟨x, hx⟩ : Subgroup.zpowers (g ^ (n / m))) ^
          Fintype.card (Subgroup.zpowers (g ^ (n / m))) = 1 := pow_card_eq_one
      have h2 : x ^ Fintype.card (Subgroup.zpowers (g ^ (n / m))) = 1 := congrArg Subtype.val h1
      rwa [hcard] at h2
  have hcard_prod_pow : ∀ {m : ℕ}, m ∣ n →
      (Finset.univ.filter fun p : α × α ↦ p ^ m = 1).card = m ^ 2 := by
    intro m hm
    obtain ⟨hcard, hiff⟩ := hsub_pow hm
    have hsingle : (Finset.univ.filter fun x : α ↦ x ^ m = 1).card = m := by
      have heq : (Finset.univ.filter fun x : α ↦ x ^ m = 1) =
          Finset.univ.filter (fun x : α ↦ x ∈ Subgroup.zpowers (g ^ (n / m))) := by
        ext x; simp [hiff x]
      rw [heq, ← Fintype.card_subtype, hcard]
    have hprod : (Finset.univ.filter fun p : α × α ↦ p ^ m = 1) =
        (Finset.univ.filter fun x : α ↦ x ^ m = 1) ×ˢ
          (Finset.univ.filter fun y : α ↦ y ^ m = 1) := by
      ext ⟨x, y⟩
      simp [Prod.ext_iff]
    rw [hprod, Finset.card_product, hsingle, sq]
  have hord_eq : ∀ m : ℕ, m ∣ n →
      (Finset.univ.filter fun p : α × α ↦ orderOf p = m).card = jordanJ2 m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      intro hm
      have hm0 : m ≠ 0 := (Nat.pos_of_dvd_of_pos hm hn0).ne'
      have hsum1 :
          (∑ d ∈ m.divisors, (Finset.univ.filter fun p : α × α ↦ orderOf p = d).card) =
            ∑ d ∈ m.divisors, jordanJ2 d := by
        rw [sum_card_orderOf_eq_card_pow_eq_one hm0, hcard_prod_pow hm, sum_divisors_jordanJ2 hm0]
      have hsum_prop :
          (∑ d ∈ m.properDivisors, (Finset.univ.filter fun p : α × α ↦ orderOf p = d).card) =
            ∑ d ∈ m.properDivisors, jordanJ2 d := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Nat.mem_properDivisors] at hd
        exact IH d hd.2 (hd.1.trans hm)
      rw [← Nat.cons_self_properDivisors hm0, Finset.sum_cons, Finset.sum_cons, hsum_prop]
        at hsum1
      exact Nat.add_right_cancel hsum1
  have hfilter_eq :
      (Finset.univ.filter fun p : α × α ↦ Subgroup.closure ({p.1, p.2} : Set α) = ⊤) =
        Finset.univ.filter (fun p : α × α ↦ orderOf p = n) := by
    ext p
    rcases p with ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hp_pow : ((x, y) : α × α) ^ n = 1 := by
      ext <;> simp [n, pow_card_eq_one]
    have hm_dvd : orderOf ((x, y) : α × α) ∣ n := orderOf_dvd_of_pow_eq_one hp_pow
    constructor
    · intro htop
      obtain ⟨hcard_m, hiff_m⟩ := hsub_pow hm_dvd
      have hpm : ((x, y) : α × α) ^ orderOf ((x, y) : α × α) = 1 := pow_orderOf_eq_one _
      have hxm : x ^ orderOf ((x, y) : α × α) = 1 := congrArg Prod.fst hpm
      have hym : y ^ orderOf ((x, y) : α × α) = 1 := congrArg Prod.snd hpm
      have hle : (⊤ : Subgroup α) ≤ Subgroup.zpowers (g ^ (n / orderOf ((x, y) : α × α))) := by
        rw [← htop, Subgroup.closure_le]
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hzx | hzy
        · exact hzx ▸ (hiff_m x).mp hxm
        · exact hzy ▸ (hiff_m y).mp hym
      have heq_sub : Subgroup.zpowers (g ^ (n / orderOf ((x, y) : α × α))) = ⊤ := top_unique hle
      have htop_card : Nat.card (⊤ : Subgroup α) = n := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_congr Subgroup.topEquiv.toEquiv
      calc
        orderOf ((x, y) : α × α) =
            Nat.card (Subgroup.zpowers (g ^ (n / orderOf ((x, y) : α × α)))) := by
              rw [Nat.card_eq_fintype_card, hcard_m]
        _ = Nat.card (⊤ : Subgroup α) := by rw [heq_sub]
        _ = n := htop_card
    · intro hord_n
      let K := Subgroup.closure ({x, y} : Set α)
      set k := Fintype.card K
      have hxK : x ∈ K := Subgroup.subset_closure (by simp)
      have hyK : y ∈ K := Subgroup.subset_closure (by simp)
      have hxk : x ^ k = 1 :=
        congrArg Subtype.val (pow_card_eq_one (x := (⟨x, hxK⟩ : K)))
      have hyk : y ^ k = 1 :=
        congrArg Subtype.val (pow_card_eq_one (x := (⟨y, hyK⟩ : K)))
      have hpk : ((x, y) : α × α) ^ k = 1 := Prod.ext hxk hyk
      have hnk : n ∣ k := hord_n ▸ orderOf_dvd_of_pow_eq_one hpk
      have hkpos : 0 < k := Fintype.card_pos (α := K)
      have hkle : k ≤ n := Fintype.card_subtype_le (fun z : α ↦ z ∈ K)
      have hkeq : k = n := Nat.le_antisymm hkle (Nat.le_of_dvd hkpos hnk)
      have hfc : (Finset.univ.filter fun z : α ↦ z ∈ K).card = k :=
        (Fintype.card_subtype (fun z : α ↦ z ∈ K)).symm
      have hsub : (Finset.univ.filter fun z : α ↦ z ∈ K) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
          rw [Finset.card_univ, hfc, hkeq])
      ext z
      simp only [Subgroup.mem_top, iff_true]
      have hz : z ∈ Finset.univ.filter (fun w : α ↦ w ∈ K) := by
        rw [hsub]; exact Finset.mem_univ z
      exact (Finset.mem_filter.mp hz).2
  rw [hfilter_eq, hord_eq n dvd_rfl]

end CyclicGeneratingPairs

/-! ### Cyclic probability definitions and main structural identities -/

/-- Ordered pairs `(x, y) ∈ G × G` generating a cyclic subgroup of `G`. -/
noncomputable def cyclicPairs (G : Type*) [Group G] [Fintype G] : Finset (G × G) := by
  classical
  exact Finset.univ.filter fun p ↦ IsCyclic (Subgroup.closure ({p.1, p.2} : Set G))

/-- The cyclic probability `θ(G) = |{(x, y) ∈ G × G : ⟨x, y⟩ is cyclic}| / |G|^2`. -/
noncomputable def cyclicProb (G : Type*) [Group G] [Fintype G] : ℚ :=
  ((cyclicPairs G).card : ℚ) / ((Fintype.card G : ℚ) ^ 2)

/-- Ordered commuting pairs `(x, y) ∈ G × G`. -/
noncomputable def commutingPairs (G : Type*) [Group G] [Fintype G] : Finset (G × G) := by
  classical
  exact Finset.univ.filter fun p ↦ Commute p.1 p.2

/-- The commuting probability `cp(G) = |{(x, y) ∈ G × G : x y = y x}| / |G|^2`. -/
noncomputable def commutingProb (G : Type*) [Group G] [Fintype G] : ℚ :=
  ((commutingPairs G).card : ℚ) / ((Fintype.card G : ℚ) ^ 2)

/-- The sum of element orders `ψ(G) = ∑_{g ∈ G} o(g)`. -/
noncomputable def sumOfOrders (G : Type*) [Group G] [Fintype G] : ℕ :=
  ∑ g : G, orderOf g

/-- The `Finset` of cyclic subgroups of a finite group `G`. -/
noncomputable def cyclicSubgroups (G : Type*) [Group G] [Fintype G] : Finset (Subgroup G) := by
  classical
  letI : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  letI : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  exact Finset.univ.filter fun C ↦ IsCyclic C

@[simp]
theorem mem_cyclicPairs {G : Type*} [Group G] [Fintype G] (p : G × G) :
    p ∈ cyclicPairs G ↔ IsCyclic (Subgroup.closure ({p.1, p.2} : Set G)) := by
  classical
  simp [cyclicPairs]

@[simp]
theorem mem_commutingPairs {G : Type*} [Group G] [Fintype G] (p : G × G) :
    p ∈ commutingPairs G ↔ Commute p.1 p.2 := by
  classical
  simp [commutingPairs]

@[simp]
theorem mem_cyclicSubgroups {G : Type*} [Group G] [Fintype G] (C : Subgroup G) :
    C ∈ cyclicSubgroups G ↔ IsCyclic C := by
  classical
  unfold cyclicSubgroups
  simp

theorem card_cyclicPairs_eq_sum_jordanJ2 (G : Type*) [Group G] [Fintype G] :
    (cyclicPairs G).card = ∑ C ∈ cyclicSubgroups G, jordanJ2 (Nat.card C) := by
  classical
  have hmaps : ∀ p ∈ cyclicPairs G,
      Subgroup.closure ({p.1, p.2} : Set G) ∈ cyclicSubgroups G := by
    intro p hp
    rw [mem_cyclicSubgroups]
    exact (mem_cyclicPairs p).mp hp
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  have hC_cyc : IsCyclic C := (mem_cyclicSubgroups C).mp hC
  have hfib_eq :
      (cyclicPairs G).filter (fun p ↦ Subgroup.closure ({p.1, p.2} : Set G) = C) =
        Finset.univ.filter (fun p : G × G ↦ Subgroup.closure ({p.1, p.2} : Set G) = C) := by
    ext p
    simp only [Finset.mem_filter, mem_cyclicPairs, Finset.mem_univ, true_and,
      and_iff_right_iff_imp]
    intro hp
    rw [hp]
    exact hC_cyc
  rw [hfib_eq, Nat.card_eq_fintype_card, ← card_closure_pair_eq_top (α := C)]
  symm
  refine Finset.card_bij (fun (q : C × C) _ ↦ (q.1.val, q.2.val)) ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hmap := congrArg (Subgroup.map C.subtype) hq.2
    rw [MonoidHom.map_closure, Set.image_pair, ← MonoidHom.range_eq_map,
      Subgroup.subtype_range] at hmap
    exact hmap
  · rintro ⟨q₁a, q₁b⟩ _ ⟨q₂a, q₂b⟩ _ heq
    dsimp at heq
    injection heq with h1 h2
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_filter] at hp
    have hx : x ∈ C := hp.2 ▸ Subgroup.subset_closure (by simp)
    have hy : y ∈ C := hp.2 ▸ Subgroup.subset_closure (by simp)
    refine ⟨(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Subgroup.map_injective C.subtype_injective ?_⟩
    rw [MonoidHom.map_closure, Set.image_pair, ← MonoidHom.range_eq_map, Subgroup.subtype_range]
    exact hp.2

theorem sum_jordanJ2_eq_sum_dedekindPsi (G : Type*) [Group G] [Fintype G] :
    ∑ C ∈ cyclicSubgroups G, jordanJ2 (Nat.card C) = ∑ g : G, dedekindPsi (orderOf g) := by
  classical
  have hmaps : ∀ g ∈ (Finset.univ : Finset G), Subgroup.zpowers g ∈ cyclicSubgroups G := by
    intro g _
    rw [mem_cyclicSubgroups]
    infer_instance
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  have : IsCyclic C := (mem_cyclicSubgroups C).mp hC
  have hconst :
      ∑ g ∈ Finset.univ.filter (fun g : G ↦ Subgroup.zpowers g = C), dedekindPsi (orderOf g) =
        (Finset.univ.filter (fun g : G ↦ Subgroup.zpowers g = C)).card *
          dedekindPsi (Nat.card C) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [Finset.mem_filter] at hg
    rw [← Nat.card_zpowers, hg.2]
  rw [hconst, ← totient_mul_dedekindPsi]
  congr 1
  rw [Nat.card_eq_fintype_card, ← IsCyclic.card_orderOf_eq_totient (α := C) dvd_rfl]
  refine Finset.card_bij (fun (x : C) _ ↦ x.val) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hle : Subgroup.zpowers x.val ≤ C := Subgroup.zpowers_le.mpr x.2
    have hcard_ge : Nat.card C ≤ Nat.card (Subgroup.zpowers x.val) := by
      rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx.2, ← Nat.card_eq_fintype_card]
    exact Subgroup.eq_of_le_of_card_ge hle hcard_ge
  · intro x₁ _ x₂ _ heq
    exact Subtype.ext heq
  · intro g hg
    rw [Finset.mem_filter] at hg
    have hgC : g ∈ C := hg.2 ▸ Subgroup.mem_zpowers g
    refine ⟨⟨g, hgC⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Subgroup.orderOf_mk, ← Nat.card_zpowers, hg.2, Nat.card_eq_fintype_card]

theorem card_cyclicPairs_eq_sum_dedekindPsi (G : Type*) [Group G] [Fintype G] :
    (cyclicPairs G).card = ∑ g : G, dedekindPsi (orderOf g) := by
  rw [card_cyclicPairs_eq_sum_jordanJ2, sum_jordanJ2_eq_sum_dedekindPsi]

theorem card_sq_mul_cyclicProb_eq_sum_jordanJ2 (G : Type*) [Group G] [Fintype G] :
    (Fintype.card G : ℚ) ^ 2 * cyclicProb G =
      ∑ C ∈ cyclicSubgroups G, (jordanJ2 (Nat.card C) : ℚ) := by
  have hcard : (Fintype.card G : ℚ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [cyclicProb, mul_div_cancel₀ _ hcard, card_cyclicPairs_eq_sum_jordanJ2, Nat.cast_sum]

theorem card_sq_mul_cyclicProb_eq_sum_dedekindPsi (G : Type*) [Group G] [Fintype G] :
    (Fintype.card G : ℚ) ^ 2 * cyclicProb G =
      ∑ g : G, (dedekindPsi (orderOf g) : ℚ) := by
  have hcard : (Fintype.card G : ℚ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [cyclicProb, mul_div_cancel₀ _ hcard, card_cyclicPairs_eq_sum_dedekindPsi, Nat.cast_sum]

theorem cyclicProb_congr {G₁ G₂ : Type*} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    (e : G₁ ≃* G₂) : cyclicProb G₁ = cyclicProb G₂ := by
  rw [cyclicProb, cyclicProb, card_cyclicPairs_eq_sum_dedekindPsi,
    card_cyclicPairs_eq_sum_dedekindPsi, Fintype.card_congr e.toEquiv]
  congr 2
  rw [← e.toEquiv.sum_comp (fun g ↦ dedekindPsi (orderOf g))]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  change dedekindPsi (orderOf g) = dedekindPsi (orderOf (e g))
  rw [MulEquiv.orderOf_eq]

theorem sumOfOrders_congr {G₁ G₂ : Type*} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    (e : G₁ ≃* G₂) : sumOfOrders G₁ = sumOfOrders G₂ := by
  unfold sumOfOrders
  rw [← e.toEquiv.sum_comp orderOf]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  change orderOf g = orderOf (e g)
  rw [MulEquiv.orderOf_eq]

theorem cyclicProb_pos (G : Type*) [Group G] [Fintype G] : 0 < cyclicProb G := by
  rw [cyclicProb]
  have hden : 0 < (Fintype.card G : ℚ) ^ 2 := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2
  have hnum : 0 < (cyclicPairs G).card := by
    rw [card_cyclicPairs_eq_sum_dedekindPsi]
    exact Finset.sum_pos (fun g _ ↦ dedekindPsi_pos (orderOf_pos g)) Finset.univ_nonempty
  exact div_pos (Nat.cast_pos.mpr hnum) hden

theorem cyclicProb_le_one (G : Type*) [Group G] [Fintype G] : cyclicProb G ≤ 1 := by
  classical
  have hden : 0 < (Fintype.card G : ℚ) ^ 2 := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2
  rw [cyclicProb, div_le_iff₀ hden, one_mul]
  have hle : (cyclicPairs G).card ≤ Fintype.card (G × G) := Finset.card_le_univ _
  rw [Fintype.card_prod, ← sq] at hle
  exact_mod_cast hle

theorem cyclicProb_eq_one_iff (G : Type*) [Group G] [Fintype G] :
    cyclicProb G = 1 ↔ IsCyclic G := by
  classical
  have hden : (Fintype.card G : ℚ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [cyclicProb, div_eq_one_iff_eq hden]
  norm_cast
  rw [sq, ← Fintype.card_prod]
  constructor
  · intro hcard
    have hall_fin : cyclicPairs G = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ, hcard])
    have hall : ∀ x y : G, IsCyclic (Subgroup.closure ({x, y} : Set G)) := by
      intro x y
      have hmem : (x, y) ∈ cyclicPairs G := by rw [hall_fin]; exact Finset.mem_univ _
      exact (mem_cyclicPairs (x, y)).mp hmem
    obtain ⟨x, -, hx_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset G) (fun g : G ↦ orderOf g)
        ⟨(1 : G), Finset.mem_univ (1 : G)⟩
    refine ⟨⟨x, fun y ↦ ?_⟩⟩
    let H := Subgroup.closure ({x, y} : Set G)
    have : IsCyclic H := hall x y
    obtain ⟨z, hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
    have hxH : x ∈ H := Subgroup.subset_closure (by simp)
    have hyH : y ∈ H := Subgroup.subset_closure (by simp)
    have hz_le : orderOf z.val ≤ orderOf x := hx_max z.val (Finset.mem_univ _)
    have hzx_sub : Subgroup.zpowers x ≤ H := Subgroup.zpowers_le.mpr hxH
    have hzx_card : Nat.card H ≤ Nat.card (Subgroup.zpowers x) := by
      rw [Nat.card_zpowers, ← hz, ← Subgroup.orderOf_coe z]
      exact hz_le
    have hH_eq : Subgroup.zpowers x = H := Subgroup.eq_of_le_of_card_ge hzx_sub hzx_card
    have hyz : y ∈ Subgroup.zpowers x := hH_eq.symm ▸ hyH
    exact Subgroup.mem_zpowers_iff.mp hyz
  · intro _
    have hall : cyclicPairs G = Finset.univ := by
      ext p
      simp only [mem_cyclicPairs, Finset.mem_univ, iff_true]
      infer_instance
    rw [hall, Finset.card_univ]

theorem cyclicProb_le_commutingProb (G : Type*) [Group G] [Fintype G] :
    cyclicProb G ≤ commutingProb G := by
  classical
  rw [cyclicProb, commutingProb]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  norm_cast
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [mem_cyclicPairs] at hp
  rw [mem_commutingPairs]
  let H := Subgroup.closure ({p.1, p.2} : Set G)
  have : IsCyclic H := hp
  have hp1 : p.1 ∈ H := Subgroup.subset_closure (by simp)
  have hp2 : p.2 ∈ H := Subgroup.subset_closure (by simp)
  have hcomm : (⟨p.1, hp1⟩ : H) * ⟨p.2, hp2⟩ = ⟨p.2, hp2⟩ * ⟨p.1, hp1⟩ :=
    IsCyclic.commGroup.mul_comm _ _
  exact congrArg Subtype.val hcomm

theorem cyclicProb_le_quotient {G : Type*} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)] :
    cyclicProb G ≤ cyclicProb (G ⧸ N) := by
  classical
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  let pairMap : G × G → (G ⧸ N) × (G ⧸ N) := fun p ↦ (π p.1, π p.2)
  have himg : (cyclicPairs G).image pairMap ⊆ cyclicPairs (G ⧸ N) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    rw [mem_cyclicPairs] at hp ⊢
    let H := Subgroup.closure ({p.1, p.2} : Set G)
    have : IsCyclic H := hp
    have hmap : Subgroup.map π H = Subgroup.closure ({π p.1, π p.2} : Set (G ⧸ N)) := by
      rw [MonoidHom.map_closure, Set.image_pair]
    have hrange : (π.comp H.subtype).range = Subgroup.map π H := by
      ext z
      simp
    rw [← hmap, ← hrange]
    exact isCyclic_of_surjective (π.comp H.subtype).rangeRestrict
      (π.comp H.subtype).rangeRestrict_surjective
  have hfib : ∀ q ∈ (cyclicPairs G).image pairMap,
      ((cyclicPairs G).filter (fun p ↦ pairMap p = q)).card ≤ Fintype.card N ^ 2 := by
    rintro ⟨u, v⟩ _
    have hsub : (cyclicPairs G).filter (fun p ↦ pairMap p = (u, v)) ⊆
        (Finset.univ.filter fun x : G ↦ π x = u) ×ˢ
          (Finset.univ.filter fun y : G ↦ π y = v) := by
      rintro ⟨x, y⟩ hxy
      rw [Finset.mem_filter] at hxy
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, (Prod.ext_iff.mp hxy.2).1⟩,
        ⟨Finset.mem_univ _, (Prod.ext_iff.mp hxy.2).2⟩⟩
    have hcoset : ∀ w : G ⧸ N,
        (Finset.univ.filter fun x : G ↦ π x = w).card = Fintype.card N := by
      intro w
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N w
      symm
      refine Finset.card_bij (fun (n : N) _ ↦ g * n.val) ?_ ?_ ?_
      · intro n _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp [π, QuotientGroup.mk'_apply]
      · intro n₁ _ n₂ _ heq
        exact Subtype.ext (mul_left_cancel heq)
      · intro x hx
        rw [Finset.mem_filter] at hx
        have hxN : g⁻¹ * x ∈ N := QuotientGroup.eq.mp hx.2.symm
        refine ⟨⟨g⁻¹ * x, hxN⟩, Finset.mem_univ _, by group⟩
    calc
      ((cyclicPairs G).filter (fun p ↦ pairMap p = (u, v))).card
          ≤ ((Finset.univ.filter fun x : G ↦ π x = u) ×ˢ
              (Finset.univ.filter fun y : G ↦ π y = v)).card := Finset.card_le_card hsub
      _ = Fintype.card N ^ 2 := by rw [Finset.card_product, hcoset u, hcoset v, sq]
  have hcard_le : (cyclicPairs G).card ≤ Fintype.card N ^ 2 * (cyclicPairs (G ⧸ N)).card := by
    calc
      (cyclicPairs G).card ≤ Fintype.card N ^ 2 * ((cyclicPairs G).image pairMap).card :=
        Finset.card_le_mul_card_image (cyclicPairs G) (Fintype.card N ^ 2) hfib
      _ ≤ Fintype.card N ^ 2 * (cyclicPairs (G ⧸ N)).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card himg)
  have hGcard : Fintype.card G = Fintype.card (G ⧸ N) * Fintype.card N := by
    simpa only [Nat.card_eq_fintype_card] using
      Subgroup.card_eq_card_quotient_mul_card_subgroup N
  have hNpos : (0 : ℚ) < (Fintype.card N : ℚ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2
  have hQpos : (0 : ℚ) < (Fintype.card (G ⧸ N) : ℚ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2
  rw [cyclicProb, cyclicProb, hGcard, Nat.cast_mul, mul_pow,
    div_le_iff₀ (mul_pos hQpos hNpos)]
  have hcast : ((cyclicPairs G).card : ℚ) ≤
      (Fintype.card N : ℚ) ^ 2 * ((cyclicPairs (G ⧸ N)).card : ℚ) := by
    exact_mod_cast hcard_le
  calc
    ((cyclicPairs G).card : ℚ)
        ≤ (Fintype.card N : ℚ) ^ 2 * ((cyclicPairs (G ⧸ N)).card : ℚ) := hcast
    _ = ((cyclicPairs (G ⧸ N)).card : ℚ) / (Fintype.card (G ⧸ N) : ℚ) ^ 2 *
          ((Fintype.card (G ⧸ N) : ℚ) ^ 2 * (Fintype.card N : ℚ) ^ 2) := by
      field_simp [hQpos.ne']

theorem cyclicProb_prod_of_coprime {G₁ G₂ : Type*} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    (h : (Fintype.card G₁).Coprime (Fintype.card G₂)) :
    cyclicProb (G₁ × G₂) = cyclicProb G₁ * cyclicProb G₂ := by
  have hsum : (cyclicPairs (G₁ × G₂)).card = (cyclicPairs G₁).card * (cyclicPairs G₂).card := by
    rw [card_cyclicPairs_eq_sum_dedekindPsi, card_cyclicPairs_eq_sum_dedekindPsi,
      card_cyclicPairs_eq_sum_dedekindPsi, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ ?_
    have hcop : (orderOf g₁).Coprime (orderOf g₂) :=
      (h.coprime_dvd_left orderOf_dvd_card).coprime_dvd_right orderOf_dvd_card
    rw [Prod.orderOf_mk, hcop.lcm_eq_mul, dedekindPsi_mul hcop]
  rw [cyclicProb, cyclicProb, cyclicProb, hsum, Fintype.card_prod]
  push_cast
  ring

theorem p_mul_sum_dedekindPsi_pGroup {G : Type*} [Group G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (hP : IsPGroup p G) :
    p * (∑ g : G, dedekindPsi (orderOf g)) + 1 = (p + 1) * sumOfOrders G := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hterm : ∀ g : G, g ≠ 1 → p * dedekindPsi (orderOf g) = (p + 1) * orderOf g := by
    intro g hg
    obtain ⟨k, hk⟩ := hP.exists_orderOf_eq_pow g
    have hkpos : 0 < k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [pow_zero, orderOf_eq_one_iff] at hk
        exact absurd hk hg
      · exact Nat.pos_of_ne_zero hk0
    rw [hk, dedekindPsi_prime_pow hp hkpos]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]
    ring
  unfold sumOfOrders
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))]
  simp only [orderOf_one, dedekindPsi_one, mul_one]
  have herase :
      (∑ x ∈ Finset.univ.erase (1 : G), p * dedekindPsi (orderOf x)) =
        ∑ x ∈ Finset.univ.erase (1 : G), (p + 1) * orderOf x := by
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    exact hterm g (Finset.ne_of_mem_erase hg)
  rw [herase]
  omega

theorem card_sq_mul_cyclicProb_pGroup {G : Type*} [Group G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (hP : IsPGroup p G) :
    (Fintype.card G : ℚ) ^ 2 * cyclicProb G =
      1 + ((p + 1 : ℚ) / p) * ((sumOfOrders G : ℚ) - 1) := by
  rw [card_sq_mul_cyclicProb_eq_sum_dedekindPsi, ← Nat.cast_sum]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hnat : (p : ℚ) * ((∑ g : G, dedekindPsi (orderOf g) : ℕ) : ℚ) + 1 =
      ((p : ℚ) + 1) * (sumOfOrders G : ℚ) := by
    exact_mod_cast p_mul_sum_dedekindPsi_pGroup hp hP
  field_simp [hp0]
  linarith

theorem cyclicProb_two_group {G : Type*} [Group G] [Fintype G]
    {a : ℕ} (ha : Fintype.card G = 2 ^ a) :
    cyclicProb G = (3 * (sumOfOrders G : ℚ) - 1) / (2 : ℚ) ^ (2 * a + 1) := by
  have hP : IsPGroup 2 G := IsPGroup.of_card (by rw [Nat.card_eq_fintype_card]; exact ha)
  have hsq : (Fintype.card G : ℚ) ^ 2 * cyclicProb G =
      1 + ((2 + 1 : ℚ) / 2) * ((sumOfOrders G : ℚ) - 1) :=
    card_sq_mul_cyclicProb_pGroup Nat.prime_two hP
  rw [ha, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm a 2] at hsq
  rw [eq_div_iff (pow_ne_zero _ (by norm_num)), pow_succ]
  linarith

end CyclicProbability
