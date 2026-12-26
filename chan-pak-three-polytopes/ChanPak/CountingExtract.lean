module

public import ChanPak.CountingPoly

@[expose] public section


/-! Evaluating the cleared numerator at -1/3 selects matchings. -/
noncomputable section
open Polynomial
open scoped Classical
namespace ChanPak.Counting

def pole : ℚ := -1/3

def scale (k : ℕ) : ℕ → ℚ
  | 0 => 1
  | n+1 => (cut (3*k) (n+1) (3*min (n+1) k)).eval pole *
      (if n+1 ≤ k then (↑(n+1 : ℕ) : ℚ) else ↑(n+1-k : ℕ)) * scale k n

theorem scale_ne (k n : ℕ) : scale k n ≠ 0 := by
  induction n with
  | zero => simp [scale]
  | succ n ih =>
    rw [scale, cut, eval_prod]
    refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) ?_) ih
    · intro c hc h
      rw [Finset.mem_erase, Finset.mem_range] at hc
      simp only [lin, eval_add, eval_mul, eval_C, eval_X, pole] at h
      have hc' : (c : ℚ) = 3 * (↑(n+1 : ℕ) : ℚ) := by linarith
      have : c = 3*(n+1) := by exact_mod_cast hc'
      omega
    · split
      · positivity
      · exact Nat.cast_ne_zero.mpr (by omega)

private theorem kill (k j a : ℕ) (hj : j ≤ k) (ha : a ≠ 3*j) :
    (cut (3*k) j a).eval pole = 0 := by
  rw [cut, eval_prod]
  apply Finset.prod_eq_zero (i := 3*j)
  · rw [Finset.mem_erase, Finset.mem_range]
    omega
  · simp only [lin, eval_add, eval_mul, eval_C, eval_X, pole, Nat.cast_mul, Nat.cast_ofNat]
    ring

variable {E V : Type} [Fintype V] [DecidableEq E]
variable (R : E → V → Prop) (k : ℕ)

def perfectSets (S : Finset E) : Finset (Finset E) :=
  (S.powersetCard k).filter (fun T => (covered R T).card = 3*k)

private theorem perfectSets_sum (S : Finset E) :
    ∑ e ∈ S, ((perfectSets R k (S.erase e)).card : ℚ) =
      (↑(S.card-k : ℕ) : ℚ) * (perfectSets R k S).card := by
  have hf (e : E) : perfectSets R k (S.erase e) =
      (perfectSets R k S).filter (fun T => e ∉ T) := by
    ext
    simp only [perfectSets, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
    tauto
  simp_rw [hf, ← Finset.sum_boole]
  rw [Finset.sum_comm, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun T hT => ?_
  have ht := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1
  rw [Finset.sum_boole, show S.filter (fun e => e ∉ T) = S \ T by ext; simp,
    Finset.card_sdiff_of_subset ht.1, ht.2]

/-- For triples, pairwise disjointness is inherited by every subset. -/
def Hereditary (R : E → V → Prop) : Prop :=
  ∀ {S T : Finset E}, T ⊆ S → (covered R S).card = 3*S.card → (covered R T).card = 3*T.card

private theorem extract_le (hr : Hereditary R) (n : ℕ) (hn : n ≤ k)
    (S : Finset E) (hs : S.card = n) :
    (num R (3*k) n S).eval pole =
      if (covered R S).card = 3*n then scale k n else 0 := by
  induction n generalizing S with
  | zero => simp [num, Finset.card_eq_zero.mp hs, covered, scale]
  | succ n ih =>
    rw [num, eval_mul]
    split
    next h =>
      have hsum : ∀ e ∈ S, (num R (3*k) n (S.erase e)).eval pole = scale k n := by
        intro e he
        have he' : (S.erase e).card = n := by rw [Finset.card_erase_of_mem he, hs]; rfl
        have hv := hr (Finset.erase_subset e S) (hs.symm ▸ h)
        rw [ih (by omega) _ he', ite_eq_left (he' ▸ hv)]
      rw [eval_finsetSum, Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul,
        hs, h, scale, min_eq_left hn, ite_eq_left hn, mul_assoc]
    next h => rw [kill _ _ _ hn h, zero_mul]

theorem extract (hv : Fintype.card V = 3*k) (hr : Hereditary R)
    (n : ℕ) (hn : k ≤ n) (S : Finset E) (hs : S.card = n) :
    (num R (3*k) n S).eval pole = scale k n * (perfectSets R k S).card := by
  induction n, hn using Nat.le_induction generalizing S with
  | base =>
    rw [extract_le R k hr k le_rfl S hs]
    unfold perfectSets
    rw [show S.powersetCard k = {S} by rw [← hs, Finset.powersetCard_self]]
    split <;> rename_i h <;> simp [Finset.filter_singleton, h]
  | succ n hn ih =>
    rw [num, eval_mul, eval_finsetSum]
    have hsum : ∀ e ∈ S, (num R (3*k) n (S.erase e)).eval pole =
        scale k n * (perfectSets R k (S.erase e)).card := by
      intro e he
      exact ih _ (by rw [Finset.card_erase_of_mem he, hs]; rfl)
    rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum, perfectSets_sum R k S]
    by_cases h : (perfectSets R k S).Nonempty
    · obtain ⟨T,ht⟩ := h
      obtain ⟨ht',hc⟩ := Finset.mem_filter.mp ht
      have sub := (Finset.mem_powersetCard.mp ht').1
      have sub' : covered R T ⊆ covered R S := by
        intro v hv
        obtain ⟨_, e, he, hr⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, sub he, hr⟩
      have heq := le_antisymm ((Finset.card_le_univ (covered R S)).trans hv.le)
        (hc.ge.trans (Finset.card_le_card sub'))
      rw [heq, hs, scale, min_eq_right (by omega), ite_eq_right (by omega)]
      ring
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

end ChanPak.Counting
