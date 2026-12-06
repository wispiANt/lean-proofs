module

public import Tuza32.TheoremA

@[expose] public section

open Finset

namespace Tuza32

/-! The packing bounds use one Boolean per unordered pair. The checks only search
ordered triples and pairs of triples, not all subsets of triples. -/

private abbrev Upper (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private def orient {n : ℕ} (bits : Upper n → Bool) (u v : Fin n) : Prop :=
  if h : u < v then bits ⟨(u, v), h⟩ = true
  else if h' : v < u then bits ⟨(v, u), h'⟩ = false else False

private instance {n : ℕ} (bits : Upper n → Bool) (u v : Fin n) :
    Decidable (orient bits u v) := by
  unfold orient
  infer_instance

private theorem orient_rep {n : ℕ} (adj : Fin n → Fin n → Prop) (hT : IsTournament adj) :
    ∃ bits, orient bits = adj := by
  classical
  refine ⟨fun p => decide (adj p.1.1 p.1.2), ?_⟩
  funext u v
  apply propext
  rcases lt_trichotomy u v with h | rfl | h
  · simp [orient, h]
  · simp [orient, hT.irrefl]
  · simp [orient, h, not_lt_of_gt h, hT.tour u v h.ne']

private abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n

private instance {n : ℕ} (bits : Upper n → Bool) (t : Triple n) :
    Decidable (TT (orient bits) t) := by
  unfold TT
  infer_instance

private def transitiveList {n : ℕ} (bits : Upper n → Bool) : List (Triple n) :=
  let vs := List.finRange n
  (vs.flatMap fun a => vs.flatMap fun b => vs.map fun c => (a, b, c)).filter
    fun t => decide (TT (orient bits) t)

private theorem tt_of_mem {n : ℕ} {bits : Upper n → Bool} {t : Triple n}
    (ht : t ∈ transitiveList bits) : TT (orient bits) t := by
  simp only [transitiveList, List.mem_filter, decide_eq_true_eq] at ht
  exact ht.2

private theorem four_check (bits : Upper 4 → Bool) : transitiveList bits ≠ [] := by
  revert bits
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem five_check (bits : Upper 5 → Bool) :
    ((transitiveList bits).any fun t => (transitiveList bits).any fun u =>
      decide (t ≠ u ∧ Disjoint (arcs t) (arcs u))) = true := by
  revert bits
  decide +kernel

/-- Every tournament on five vertices has two arc-disjoint transitive triples. -/
theorem nuLB_five : NuLB 5 2 := by
  intro adj hT
  obtain ⟨bits, rfl⟩ := orient_rep adj hT
  obtain ⟨t, ht, hu⟩ := List.any_eq_true.mp (five_check bits)
  obtain ⟨u, hu, hpair⟩ := List.any_eq_true.mp hu
  obtain ⟨hne, hdisj⟩ := of_decide_eq_true hpair
  refine ⟨{t, u}, ⟨?_, ?_⟩, by simp [hne]⟩
  · intro x hx
    rcases (show x = t ∨ x = u by simpa using hx) with rfl | rfl
    · exact tt_of_mem ht
    · exact tt_of_mem hu
  · intro x hx y hy hxy
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hdisj
    · exact hdisj.symm
    · exact (hxy rfl).elim

/-- Every tournament on four vertices has a transitive triple. -/
theorem nuLB_four : NuLB 4 1 := by
  intro adj hT
  obtain ⟨bits, rfl⟩ := orient_rep adj hT
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ (four_check bits)
  refine ⟨{t}, ⟨?_, ?_⟩, by simp⟩
  · intro x hx
    rw [mem_singleton.1 hx]
    exact tt_of_mem ht
  · simp

/-- The empty packing gives the lower bound on three vertices. -/
theorem nuLB_three : NuLB 3 0 := by
  intro adj _
  exact ⟨∅, ⟨by simp, by simp⟩, Nat.zero_le _⟩

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

/-- The mean score of an order-`n` tournament, over the rationals. -/
def scoreMean (n : ℕ) : ℚ := ((n : ℚ) - 1) / 2

private theorem sum_outdeg (hT : IsTournament adj) :
    ∑ v, (outdeg adj v : ℚ) = n * scoreMean n := by
  classical
  let e : Fin n → Fin n → ℚ := fun u v => if adj u v then 1 else 0
  have hd (u : Fin n) : (outdeg adj u : ℚ) = ∑ v, e u v := by
    rw [outdeg, card_filter, Nat.cast_sum]
    exact sum_congr rfl fun v _ => by by_cases h : adj u v <;> simp [e, h]
  have he (u v : Fin n) : e u v + e v u = if u = v then 0 else 1 := by
    by_cases huv : u = v
    · subst v; simp [e, hT.irrefl]
    · by_cases h : adj u v
      · simp [e, huv, h, hT.asymm h]
      · simp [e, huv, h, (hT.tour v u (Ne.symm huv)).2 h]
  have hrow (u : Fin n) : ∑ v, (if u = v then 0 else 1 : ℚ) = (n : ℚ) - 1 := by
    calc
      _ = ∑ v : Fin n, (1 - (if v = u then 1 else 0) : ℚ) := by
        refine sum_congr rfl fun v _ => ?_
        by_cases h : u = v <;> simp [h, eq_comm]
      _ = _ := by simp [sum_sub_distrib]
  have htotal : (∑ u, ∑ v, e u v) + (∑ u, ∑ v, e u v) = (n : ℚ) * ((n : ℚ) - 1) := by
    conv_lhs => rhs; rw [sum_comm]
    simp only [← sum_add_distrib, he, hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [hd, scoreMean]
  linarith

/-- The transitive-triple count equals the score variance term plus the mean term. -/
theorem ttCount_score (hT : IsTournament adj) :
    (ttCount adj : ℚ) =
      ((∑ v, ((outdeg adj v : ℚ) - scoreMean n)^2) +
        n * scoreMean n * (scoreMean n - 1)) / 2 := by
  have hchoose : (ttCount adj : ℚ) =
      ((∑ v, (outdeg adj v : ℚ)^2) - n * scoreMean n) / 2 := by
    rw [ttCount_eq hT, Nat.cast_sum]
    simp only [Nat.cast_choose_two, show ∀ d : ℚ, d * (d - 1) / 2 = (d^2 - d) / 2 by
      intro d; ring, ← sum_div, sum_sub_distrib, sum_outdeg hT]
  have hsquare : (∑ v, ((outdeg adj v : ℚ) - scoreMean n)^2) =
      (∑ v, (outdeg adj v : ℚ)^2) - 2 * scoreMean n * (∑ v, (outdeg adj v : ℚ)) +
        n * (scoreMean n)^2 := by
    simp only [show ∀ d μ : ℚ, (d - μ)^2 = d^2 - (2 * μ) * d + μ^2 by
      intros; ring, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hchoose, hsquare, sum_outdeg hT]
  ring

/-- The transitive-triple count for balanced scores: equal scores at odd order and scores on
both sides of the half-integral mean at even order. -/
def tMin (n : ℕ) : ℚ :=
  if Even n then (n : ℚ) * ((n : ℚ) - 2)^2 / 8
  else (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3) / 8

theorem tMin_even (h : Even n) : tMin n = (n : ℚ) * ((n : ℚ) - 2)^2 / 8 := by
  simp [tMin, h]

theorem tMin_odd (h : Odd n) :
    tMin n = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 3) / 8 := by
  simp [tMin, Nat.not_even_iff_odd.2 h]

private theorem tMin_eq_score (n : ℕ) :
    tMin n = ((∑ _v : Fin n, if Even n then (1 / 4 : ℚ) else 0) +
      n * scoreMean n * (scoreMean n - 1)) / 2 := by
  by_cases h : Even n <;> simp [tMin, h, scoreMean, nsmul_eq_mul] <;> ring

private theorem centered_sq_ge (n d : ℕ) :
    (if Even n then (1 / 4 : ℚ) else 0) ≤ ((d : ℚ) - scoreMean n)^2 := by
  by_cases h : Even n
  · simp only [h, ite_true]
    obtain ⟨k, rfl⟩ := h
    simp only [scoreMean, Nat.cast_add]
    by_cases hd : k ≤ d
    · have hq : (k : ℚ) ≤ d := by exact_mod_cast hd
      nlinarith [sq_nonneg ((d : ℚ) - k)]
    · have hq : (d : ℚ) + 1 ≤ k := by exact_mod_cast (show d + 1 ≤ k by omega)
      nlinarith [sq_nonneg ((d : ℚ) - k + 1)]
  · simpa [h] using sq_nonneg ((d : ℚ) - scoreMean n)

/-- Every tournament has at least the transitive-triple count of balanced scores. -/
theorem ttCount_ge_tMin (hT : IsTournament adj) : tMin n ≤ (ttCount adj : ℚ) := by
  rw [tMin_eq_score, ttCount_score hT]
  gcongr with v _
  exact centered_sq_ge n (outdeg adj v)

/-- A tournament whose scores are balanced attains the bound. -/
theorem ttCount_eq_tMin_of_balanced (hT : IsTournament adj)
    (hbal : ∀ v, outdeg adj v = (n - 1) / 2 ∨ outdeg adj v = n / 2) :
    (ttCount adj : ℚ) = tMin n := by
  rw [ttCount_score hT, tMin_eq_score]
  congr 2
  refine sum_congr rfl fun v _ => ?_
  have hn : 0 < n := Nat.zero_lt_of_lt v.isLt
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have he : Even n := ⟨k, hk⟩
    have hkq : (n : ℚ) = (k : ℚ) + k := by exact_mod_cast hk
    simp only [he, ite_true, scoreMean, hkq]
    obtain h | h := hbal v
    · have hd : outdeg adj v + 1 = k := by omega
      have hdq : (outdeg adj v : ℚ) + 1 = k := by exact_mod_cast hd
      rw [← hdq]
      ring
    · have hd : outdeg adj v = k := by omega
      rw [hd]
      ring
  · have ho : Odd n := ⟨k, hk⟩
    have hkq : (n : ℚ) = 2 * (k : ℚ) + 1 := by exact_mod_cast hk
    have hd : outdeg adj v = k := by rcases hbal v with h | h <;> omega
    simp only [Nat.not_even_iff_odd.2 ho, ite_false, scoreMean, hkq, hd]
    ring

end Tuza32
