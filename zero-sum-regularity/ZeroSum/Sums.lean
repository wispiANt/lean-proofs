module
public import ZeroSum.Profile
public section
namespace ZeroSum

open Finset

/-- With two entries prescribed, three available colors suffice to complete
a zero sum. Center at the color of p so that only one inverse is needed. -/
theorem fill {k T : ℕ} [NeZero k] (hk : 3 ≤ k) (f : ℕ → ZMod k)
    (h : 3 ≤ ((Finset.Icc 1 T).image f).card) (s : Finset (Fin k))
    (hs : s.card = k - 2) (p r : ℕ) (hp : p ∈ Finset.Icc 1 T) (hr : r ∈ Finset.Icc 1 T) :
    ∃ t : Fin k → ℕ, (∀ i ∈ s, t i ∈ Finset.Icc 1 T) ∧
      f r + f p + (∑ i ∈ s, f (t i)) = 0 := by
  classical
  let g := fun j => f j - f p
  let A := fun u : Finset (Fin k) => univ.filter fun x : ZMod k =>
    ∃ t : Fin k → ℕ, (∀ i ∈ u, t i ∈ Icc 1 T) ∧ (∑ i ∈ u, g (t i)) = x
  have zero (u) : 0 ∈ A u := by
    exact mem_filter.mpr ⟨mem_univ _, fun _ => p, fun _ _ => hp, by simp [g]⟩
  have step {u : Finset (Fin k)} {i} (hi : i ∉ u) {x} (hx : x ∈ A u)
      {j} (hj : j ∈ Icc 1 T) : x + g j ∈ A (insert i u) := by
    obtain ⟨t,ht,he⟩ := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, Function.update t i j, ?_, ?_⟩
    · intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · simpa using hj
      · rw [Function.update_of_ne (show l ≠ i from fun e => hi (e ▸ hl))]
        exact ht l hl
    · rw [sum_insert hi, Function.update_self, add_comm x, ← he]
      congr 1
      exact sum_congr rfl fun l hl => by
        rw [Function.update_of_ne (show l ≠ i from fun e => hi (e ▸ hl))]
  -- If the inverse is missing, each additional index strictly increases
  -- the number of sums. Otherwise translation by g r would permute them.
  have grow (u : Finset (Fin k)) (hu : u.Nonempty) (hm : -g r ∉ A u) :
      u.card + 2 ≤ (A u).card := by
    induction u using Finset.induction_on with
    | empty => simp at hu
    | @insert i u hi ih =>
      rw [card_insert_of_notMem hi]
      by_cases hn : u.Nonempty
      · have sub : A u ⊆ A (insert i u) := fun x hx => by
          simpa [g] using step hi hx hp
        have strict : A u ⊂ A (insert i u) := by
          refine ⟨sub, fun back => ?_⟩
          have eq : (A u).image (fun x => x + g r) = A u := by
            apply eq_of_subset_of_card_le
            · intro y hy
              obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
              exact back (step hi hx hr)
            · rw [card_image_of_injective _ (add_left_injective _)]
          obtain ⟨x,hx,he⟩ := mem_image.mp (eq.symm ▸ zero u :
            0 ∈ (A u).image (fun x => x + g r))
          exact hm (sub ((eq_neg_of_add_eq_zero_left he) ▸ hx))
        have := card_lt_card strict
        have := ih hn (fun hx => hm (sub hx))
        omega
      · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
        refine h.trans (card_le_card_of_injOn (fun x => x - f p) ?_
          sub_left_injective.injOn)
        intro y hy
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        simpa [g] using step (notMem_empty i) (zero ∅) hj
  have hit : -g r ∈ A s := by
    by_contra hm
    have lower := grow s (card_pos.mp (by omega)) hm
    have upper := card_le_univ (A s)
    rw [ZMod.card] at upper
    exact hm (by rw [eq_univ_of_card (A s) (by rw [ZMod.card]; omega)]; exact mem_univ _)
  obtain ⟨t,ht,he⟩ := (mem_filter.mp hit).2
  refine ⟨t,ht,?_⟩
  unfold g at he
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hs, Nat.cast_sub (by omega),
    ZMod.natCast_self, Nat.cast_ofNat] at he
  rw [sub_eq_iff_eq_add.mp he]
  ring

end ZeroSum
