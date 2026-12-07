module

public import Mathlib
public import Baranyai.Rounding
public import Baranyai.Step

/-!
# Baranyai's theorem (general class sizes)

`BaranyaiStep.exists_good` at stage `m = n`, with the rounding lemma `Baranyai.rounding_fintype`
plugged in for `hround`. At `m = n` every `k`-set `S` has exactly one class `j` with `M j S = 1`
(and `M j S = 0` for every other set); label `S` by that class.
-/

@[expose] public section

open Finset

/-- Baranyai's theorem with prescribed class sizes, allowing empty classes. -/
theorem baranyai (n k t : ℕ) (a : Fin t → ℕ)
    (ha : ∑ i, a i = n.choose k) :
    ∃ label : ↥((Finset.univ : Finset (Fin n)).powersetCard k) → Fin t,
      let edges := (Finset.univ : Finset (Fin n)).powersetCard k
      let parts := fun i => edges.attach.filter (fun e => label e = i)
      ∀ i, (parts i).card = a i ∧
        ∀ v : Fin n,
          let d := ((parts i).filter (fun e => v ∈ e.val)).card
          d = (k * a i) / n ∨ d = (k * a i + n - 1) / n := by
  classical
  obtain ⟨M, hM⟩ :=
    BaranyaiStep.exists_good (fun A => Baranyai.rounding_fintype A) a ha n le_rfl
  -- a `k`-set is held exactly once in total
  have hsum : ∀ S : Finset (Fin n), S.card = k → ∑ j, M j S = 1 := by
    intro S hS
    rw [hM.cover S (fun x _ => x.isLt) hS.le, hS]
    simp
  -- no other set is held
  have hzero : ∀ j (S : Finset (Fin n)), S.card ≠ k → M j S = 0 := by
    intro j S hS
    by_contra h
    have hle := (hM.supp j S h).2
    have hc := hM.cover S (fun x _ => x.isLt) hle
    rw [Nat.sub_self, Nat.choose_eq_zero_of_lt (by omega)] at hc
    have h1 := Finset.single_le_sum (f := fun j => M j S) (fun _ _ => Nat.zero_le _)
      (mem_univ j)
    try simp only at h1
    omega
  have hex : ∀ e : ↥((univ : Finset (Fin n)).powersetCard k), ∃ j, M j e.val ≠ 0 := by
    intro e
    have h1 := hsum e.val (mem_powersetCard.mp e.property).2
    by_contra h
    simp only [not_exists, not_not] at h
    simp [h] at h1
  choose label hlabel using hex
  have hM1 : ∀ j (e : ↥((univ : Finset (Fin n)).powersetCard k)),
      M j e.val = if label e = j then 1 else 0 := by
    intro j e
    have h1 := hsum e.val (mem_powersetCard.mp e.property).2
    have hsplit := Finset.add_sum_erase univ (fun j => M j e.val) (mem_univ (label e))
    have hl := hlabel e
    try simp only at hsplit
    split_ifs with hj
    · subst hj
      omega
    · have h2 := Finset.single_le_sum (f := fun j => M j e.val) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨Ne.symm hj, mem_univ j⟩)
      try simp only at h2
      omega
  -- weighted sums of the table are sums over the edges of the indicator of the label
  have hsumM : ∀ i (w : Finset (Fin n) → ℕ),
      ∑ S, w S * M i S = ∑ e ∈ ((univ : Finset (Fin n)).powersetCard k).attach,
        w e.val * (if label e = i then 1 else 0) := by
    intro i w
    have hsub := Finset.sum_subset (subset_univ ((univ : Finset (Fin n)).powersetCard k))
      (f := fun S => w S * M i S) (fun S _ hS => by
        have h0 := hzero i S (fun h => hS (mem_powersetCard.mpr ⟨subset_univ _, h⟩))
        simp [h0])
    rw [← hsub, ← Finset.sum_attach ((univ : Finset (Fin n)).powersetCard k)]
    exact Finset.sum_congr rfl (fun e _ => by simp only [hM1 i e])
  refine ⟨label, ?_⟩
  dsimp only
  intro i
  have hsz : (((univ : Finset (Fin n)).powersetCard k).attach.filter
      (fun e => label e = i)).card = a i := by
    rw [Finset.card_filter, ← hM.size i]
    have h1 := hsumM i (fun _ => 1)
    simp only [one_mul] at h1
    rw [h1]
  refine ⟨hsz, fun v => ?_⟩
  have hdeg : ((((univ : Finset (Fin n)).powersetCard k).attach.filter
      (fun e => label e = i)).filter (fun e => v ∈ e.val)).card = BaranyaiStep.deg M i v := by
    rw [Finset.filter_filter, Finset.card_filter, BaranyaiStep.deg]
    rw [show (∑ S, if v ∈ S then M i S else 0) = ∑ S, (if v ∈ S then 1 else 0) * M i S from
      Finset.sum_congr rfl (fun S _ => by split_ifs <;> simp)]
    have h1 := hsumM i (fun S => if v ∈ S then 1 else 0)
    try simp only at h1
    rw [h1]
    exact Finset.sum_congr rfl (fun e _ => by split_ifs <;> simp_all)
  have hb := hM.degree i v v.isLt
  have hcq := BaranyaiStep.c_le_q (k * a i) n (by have := v.isLt; omega)
  rw [hdeg]
  omega
