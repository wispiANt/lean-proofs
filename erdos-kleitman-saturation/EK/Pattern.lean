module
public import EK.Tiny
@[expose] public section

open Finset
namespace EK.SliceProof

/-- The very short patterns cost a factor exponentially smaller than the
gain charged to a single exceptional coordinate. -/
theorem pattern_small (r : ℕ) (hr : 10000000 ≤ r) :
    (univ.filter fun U : Finset (Fin r) => 10000 * U.card ≤ r).card ≤ 2^(r/50) := by
  have ht := small_subsets (univ : Finset (Fin r)) (r/10000) (2^10) (by decide)
  rw [card_univ,Fintype.card_fin] at ht
  have h := Nat.pow_le_pow_left (near_one (2^10) 512 (by decide) (by decide)) (r/512)
  rw [Nat.mul_pow,← pow_mul,← pow_mul] at h
  have g := near_one (2^10) (r%512) (by omega) (by decide)
  have e := Nat.mul_le_mul h g
  rw [← pow_add,Nat.mul_mul_mul_comm,← pow_add,← pow_succ,Nat.div_add_mod] at e
  have he := ht.trans (Nat.mul_le_mul_right _ e)
  rw [Nat.mul_comm (2^(r/512+1)),Nat.mul_assoc,← pow_mul 2 10 (r/10000),← pow_add] at he
  apply le_trans _ ((Nat.le_of_mul_le_mul_left he (Nat.pow_pos (by decide))).trans
    (Nat.pow_le_pow_right (by decide) (by omega)))
  apply card_le_card
  intro X hx
  exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),(Nat.le_div_iff_mul_le (by decide)).mpr
    (by rw [Nat.mul_comm]; exact (mem_filter.mp hx).2)⟩

/-- Give an unchosen element weight 3 and a chosen one weight 2. The
cleared denominator also permits thresholds above the ground set size. -/
theorem weighted_tail {V : Type*} [DecidableEq V] (B : Finset V) (t : ℕ) :
    3^B.card * 2^t * (B.powerset.filter fun Y => Y.card ≤ t).card ≤ 5^B.card * 3^t := by
  induction B using Finset.induction_on generalizing t with
  | empty => simpa [filter_singleton] using Nat.pow_le_pow_left (by decide : 2 ≤ 3) t
  | @insert x B hx ih =>
    rw [card_insert_of_notMem hx]
    cases t with
    | zero =>
      have h : ((insert x B).powerset.filter fun Y => Y.card ≤ 0) ⊆ {∅} := by
        intro Y hy
        simpa using (mem_filter.mp hy).2
      simp only [pow_zero,Nat.mul_one]
      exact (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 3 ≤ 5) _) (card_le_card h)).trans
        (by simp)
    | succ t =>
      have hs : ((insert x B).powerset.filter (fun Y => Y.card ≤ t+1)) ⊆
          (B.powerset.filter (fun Y => Y.card ≤ t+1)) ∪
          (B.powerset.filter (fun Y => Y.card ≤ t)).image (insert x) := by
        intro Y hy
        obtain ⟨hm,hc⟩ := mem_filter.mp hy
        rw [powerset_insert] at hm
        rcases mem_union.mp hm with h|h
        · exact mem_union_left _ (mem_filter.mpr ⟨h,hc⟩)
        obtain ⟨Z,hz,rfl⟩ := mem_image.mp h
        rw [card_insert_of_notMem (show x ∉ Z from fun h => hx (mem_powerset.mp hz h))] at hc
        exact mem_union_right _ (mem_image.mpr ⟨Z,mem_filter.mpr ⟨hz,Nat.le_of_succ_le_succ hc⟩,rfl⟩)
      have hle := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
      refine (Nat.mul_le_mul_left _ hle).trans ?_
      rw [Nat.mul_add,pow_succ 3 B.card,pow_succ 5 B.card,show 5^B.card*5 =
        5^B.card * (3+2) from rfl,Nat.mul_add (5^B.card),Nat.add_mul]
      apply Nat.add_le_add
      · rw [Nat.mul_right_comm (3^B.card) 3,Nat.mul_right_comm _ 3,
          Nat.mul_right_comm (5^B.card) 3]
        exact Nat.mul_le_mul_right _ (ih (t+1))
      · rw [pow_succ 2,pow_succ 3 t,Nat.mul_mul_mul_comm (3^B.card) 3,Nat.mul_right_comm,
          Nat.mul_mul_mul_comm (5^B.card) 2,Nat.mul_comm 3 2]
        exact Nat.mul_le_mul_right _ (ih t)

set_option exponentiation.threshold 300 in
theorem pattern_mid (r : ℕ) (hr : 10000000 ≤ r) :
    (univ.filter fun U : Finset (Fin r) => 5 * U.card ≤ 2*r).card ≤ 2^(98*r/100) := by
  let t := 2*r/5
  have h := weighted_tail (univ : Finset (Fin r)) t
  rw [card_univ,Fintype.card_fin] at h
  have hh : 5^r * 3^t ≤ 3^r * 2^t * 2^(98*r/100) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 200 ≠ 0)).mp
    have hp := Nat.pow_le_pow_left (show (5:ℕ)^200 ≤ 3^120 * 2^275 by decide) r
    rw [← pow_mul,Nat.mul_comm 200 r,pow_mul,Nat.mul_pow,← pow_mul,← pow_mul] at hp
    rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,← pow_mul 5 r,← pow_mul 3 t,← pow_mul 3 r,← pow_mul 2 t,
      ← pow_mul 2 (98*r/100),Nat.mul_assoc (3^(r*200)),← pow_add]
    refine (Nat.mul_le_mul_right _ hp).trans ?_
    rw [Nat.mul_right_comm,← pow_add]
    rw [← pow_mul 2 275]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by unfold t; omega))
      (Nat.pow_le_pow_right (by decide) (by unfold t; omega))
  apply le_trans _ (Nat.le_of_mul_le_mul_left (h.trans hh)
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))
  apply card_le_card
  intro X hx
  exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),(Nat.le_div_iff_mul_le (by decide)).mpr
    (by rw [Nat.mul_comm]; exact (mem_filter.mp hx).2)⟩

theorem poly_absorb (L : ℕ) : ∃ R : ℕ, ∀ r ≥ R, 20*L*r^61 ≤ 2^(r/200) := by
  refine ⟨max (12500*100) (20*L),?_⟩
  intro r hr
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hr
  let k := r/12500
  have hk : 100 ≤ k := by unfold k; omega
  have hm : 12500*(k+1) ≤ 2^k := by
    clear_value k
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ]; omega
  have ht : r ≤ 2^k := by unfold k at *; omega
  refine (Nat.mul_le_mul h₂ (le_refl (r^61))).trans ?_
  rw [Nat.mul_comm,← pow_succ]
  refine (Nat.pow_le_pow_left ht _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)

end EK.SliceProof
