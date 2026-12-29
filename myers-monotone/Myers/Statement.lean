module

public import Myers.Definitions

@[expose] public section

open Finset
namespace Myers
set_option linter.all false
theorem myersNumber_eq (k n : ℕ) (hk : 0 < k) : myersNumber k n = F k n := by
  have hf : ⌊(n : ℚ) / k⌋₊ = n / k := Nat.floor_div_eq_div n k
  unfold myersNumber F
  rw [hf, add_comm]
  rcases Nat.eq_zero_or_pos (n % k) with h | h
  · simp [h]
  · have : ⌈(n : ℚ) / k⌉₊ = n / k + 1 := by
      have hk' : (0 : ℚ) < k := by exact_mod_cast hk
      have e : (k : ℚ) * (n / k : ℕ) + (n % k : ℕ) = n := by exact_mod_cast Nat.div_add_mod n k
      have h1 : (0 : ℚ) < (n % k : ℕ) := by exact_mod_cast h
      have h2 : ((n % k : ℕ) : ℚ) < k := by exact_mod_cast Nat.mod_lt n hk
      rw [Nat.ceil_eq_iff (by omega)]
      constructor
      · rw [lt_div_iff₀ hk']; push_cast; nlinarith
      · rw [div_le_iff₀ hk']; push_cast; nlinarith
    rw [this]

/-! ### Sanity checks -/
example : (List.range 12).map (F 2) = [0,0,0,0,0,1,2,5,8,14,20,30] := by decide
example : F 3 9 = 0 ∧ F 3 10 = 1 ∧ F 1 7 = 21 := by decide
/-- small orders by brute force: `k = 1, 2, 3` and `n ≤ 4` -/
example : ∀ n ∈ range 5, ∀ k ∈ Icc 1 3, ∀ π : Equiv.Perm (Fin n), F k n ≤ monoCount π (k+1) := by
  decide +kernel
/-- equality at `k = 2`, `n = 5`: the minimum over all permutations is exactly one -/
example : (∀ π : Equiv.Perm (Fin 5), 1 ≤ monoCount π 3) ∧ ∃ π : Equiv.Perm (Fin 5), monoCount π 3 = 1 := by
  decide +kernel

/-- short permutations: `n < k + 1` -/
theorem lower_short (k n : ℕ) (h : n < k + 1) (π : Equiv.Perm (Fin n)) : F k n = 0 ∧ monoCount π (k+1) = 0 := by
  constructor
  · have : n / k + 1 < k + 1 ∨ k = 1 ∨ k = 0 := by
      rcases k with _ | _ | k
      · simp
      · simp
      · left; have : n / (k+2) ≤ 1 := by
          calc n / (k+2) ≤ (k+2)/(k+2) := Nat.div_le_div_right (by omega)
            _ = 1 := Nat.div_self (by omega)
        have e : k + 1 + 1 = k + 2 := rfl
        rw [e]; omega
    rcases this with h | rfl | rfl
    · simp [F, Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show n / k < k + 1 by omega)]
    · interval_cases n <;> decide
    · interval_cases n; decide
  · unfold monoCount
    rw [powersetCard_eq_empty.2 (by rw [card_univ, Fintype.card_fin]; exact h)]; simp

/-- the case `k = 1` -/
theorem lower_one (n : ℕ) (π : Equiv.Perm (Fin n)) : monoCount π 2 = F 1 n := by
  have : F 1 n = n.choose 2 := by simp [F, Nat.mod_one]
  rw [this, monoCount, filter_true_of_mem, card_powersetCard, card_univ, Fintype.card_fin]
  intro s hs
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hs).2
  wlog h : a < b generalizing a b
  · rw [pair_comm]
    exact this b a hab.symm (by rwa [pair_comm]) (lt_of_le_of_ne (not_lt.1 h) hab.symm)
  rcases lt_or_gt_of_ne (π.injective.ne hab) with h' | h'
  · left; intro x hx y hy hxy; simp at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact h' | (exfalso; order)
  · right; intro x hx y hy hxy; simp at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact h' | (exfalso; order)

/-! ### Two injective coordinates instead of a permutation -/
/-- Every pair of injective coordinates on `n` points is the graph of a permutation, with the same
monotone sets. -/
theorem exists_perm {n : ℕ} (p q : Fin n → ℕ) (hp : Function.Injective p) (hq : Function.Injective q) (j : ℕ) :
    ∃ π : Equiv.Perm (Fin n), monoCount π j = #{s ∈ powersetCard j (univ : Finset (Fin n)) |
      (∀ x ∈ s, ∀ y ∈ s, p x < p y → q x < q y) ∨ (∀ x ∈ s, ∀ y ∈ s, p x < p y → q y < q x)} := by
  -- `sort` lists the points in increasing order of the coordinate
  have mono (f : Fin n → ℕ) (hf : Function.Injective f) : StrictMono (f ∘ Tuple.sort f) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)
  let a := Tuple.sort p
  let b := Tuple.sort q
  have ha : ∀ i j, p (a i) < p (a j) ↔ i < j := fun i j => (mono p hp).lt_iff_lt
  have hb : ∀ x y, b.symm x < b.symm y ↔ q x < q y := fun x y => by
    rw [← (mono q hq).lt_iff_lt]; simp [b]
  refine ⟨a.trans b.symm, ?_⟩
  unfold monoCount
  refine card_bij' (fun s _ => s.map a.toEmbedding) (fun s _ => s.map a.symm.toEmbedding) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, card_map] at hs ⊢
    refine ⟨hs.1, hs.2.imp ?_ ?_⟩ <;>
    · intro h
      simp only [mem_map_equiv]
      intro x hx y hy hxy
      have := h hx hy (by rw [← ha]; simpa using hxy)
      simpa [hb] using this
  · intro s hs
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, card_map] at hs ⊢
    refine ⟨hs.1, hs.2.imp ?_ ?_⟩ <;>
    · intro h x hx y hy hxy
      simp only [mem_coe, mem_map_equiv, Equiv.symm_symm] at hx hy
      have := h _ hx _ hy ((ha _ _).2 hxy)
      simpa [hb] using this
  · intro s _; ext x; simp [mem_map_equiv]
  · intro s _; ext x; simp [mem_map_equiv]

theorem card_residue (k n i : ℕ) (hi : i < k) :
    #{x : Fin n | x.1 % k = i} = n / k + if i < n % k then 1 else 0 := by
  have h1 : #{x : Fin n | x.1 % k = i} = Nat.count (· ≡ i [MOD k]) n := by
    rw [Nat.count_eq_card_filter_range]
    refine card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx; simpa [Nat.ModEq, Nat.mod_eq_of_lt hi] using hx
    · intro x _ y _ h; exact Fin.ext h
    · intro x hx; simp [Nat.ModEq, Nat.mod_eq_of_lt hi] at hx; exact ⟨⟨x, hx.1⟩, by simpa using hx.2, rfl⟩
  rw [h1, Nat.count_modEq_card _ (by omega), Nat.mod_eq_of_lt hi]

/-- The upper bound: `k` increasing blocks, with positions and values in opposite block order. -/
theorem upper (k n : ℕ) (hk : 0 < k) : ∃ π : Equiv.Perm (Fin n), monoCount π (k + 1) = F k n := by
  let p : Fin n → ℕ := fun x => (x.1 % k) * n + x.1
  let q : Fin n → ℕ := fun x => (k - 1 - x.1 % k) * n + x.1
  have key : ∀ (c d : ℕ) (x y : Fin n), c * n + x.1 < d * n + y.1 ↔ c < d ∨ c = d ∧ x < y := by
    intro c d x y
    have hx := x.2; have hy := y.2
    rcases lt_trichotomy c d with h | rfl | h
    · simp only [h, true_or, iff_true]; nlinarith [Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)]
    · simp
    · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
      constructor
      · intro; nlinarith
      · rintro (h' | ⟨h', _⟩) <;> omega
  have hp : Function.Injective p := fun x y h => by
    have h1 := key (x.1 % k) (y.1 % k) x y; have h2 := key (y.1 % k) (x.1 % k) y x
    simp only [p] at h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h' <;> rcases lt_trichotomy (x.1 % k) (y.1 % k) with h3 | h3 | h3 <;> simp_all
  have hq : Function.Injective q := fun x y h => by
    have h1 := key (k - 1 - x.1 % k) (k - 1 - y.1 % k) x y
    have h2 := key (k - 1 - y.1 % k) (k - 1 - x.1 % k) y x
    simp only [q] at h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h' <;>
      rcases lt_trichotomy (k - 1 - x.1 % k) (k - 1 - y.1 % k) with h3 | h3 | h3 <;> simp_all
  obtain ⟨π, hπ⟩ := exists_perm p q hp hq (k + 1)
  refine ⟨π, hπ.trans ?_⟩
  have hset : {s ∈ powersetCard (k+1) (univ : Finset (Fin n)) |
      (∀ x ∈ s, ∀ y ∈ s, p x < p y → q x < q y) ∨ (∀ x ∈ s, ∀ y ∈ s, p x < p y → q y < q x)} =
      (range k).biUnion fun i => powersetCard (k+1) {x : Fin n | x.1 % k = i} := by
    ext s
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_biUnion, mem_range]
    constructor
    · rintro ⟨hc, h | h⟩
      · obtain ⟨x, hx⟩ : s.Nonempty := card_pos.1 (by omega)
        refine ⟨x.1 % k, Nat.mod_lt _ hk, fun y hy => ?_, hc⟩
        have hxk := Nat.mod_lt x.1 hk; have hyk := Nat.mod_lt y.1 hk
        simp only [mem_filter, mem_univ, true_and]
        by_contra hne
        rcases lt_or_gt_of_ne hne with h' | h'
        · have := h y hy x hx ((key _ _ _ _).2 (Or.inl h')); rw [key] at this; omega
        · have := h x hx y hy ((key _ _ _ _).2 (Or.inl h')); rw [key] at this; omega
      · exfalso
        obtain ⟨x, hx, y, hy, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
          (s := s) (t := range k) (f := fun x => x.1 % k) (by simp [hc]) (fun x _ => by simpa using Nat.mod_lt _ hk)
        wlog hlt : x < y generalizing x y
        · exact this y hy x hx hne.symm he.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
        have h1 := h x hx y hy ((key _ _ _ _).2 (Or.inr ⟨he, hlt⟩))
        rw [key, he] at h1; rcases h1 with h1 | h1
        · omega
        · exact absurd h1.2 (not_lt.2 hlt.le)
    · rintro ⟨i, _, hs, hc⟩
      refine ⟨hc, Or.inl fun x hx y hy hxy => ?_⟩
      have h1 := (mem_filter.1 (hs hx)).2; have h2 := (mem_filter.1 (hs hy)).2
      rw [key] at hxy ⊢
      rw [h1, h2] at hxy ⊢; simpa using hxy
  rw [hset, card_biUnion]
  · simp only [card_powersetCard]
    rw [sum_congr rfl fun i hi => by rw [card_residue k n i (mem_range.1 hi)]]
    rw [sum_congr rfl fun i _ => show ((n / k + if i < n % k then 1 else 0).choose (k+1)) =
      if i < n % k then (n/k+1).choose (k+1) else (n/k).choose (k+1) by split_ifs <;> rfl]
    rw [sum_ite, sum_const, sum_const, filter_not, card_sdiff_of_subset (filter_subset _ _)]
    have : {x ∈ range k | x < n % k} = range (n % k) := by
      ext x; have := Nat.mod_lt n hk; simp; omega
    simp [this, F, add_comm]
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro s h1 h2
    rw [mem_powersetCard] at h1 h2
    obtain ⟨x, hx⟩ : s.Nonempty := card_pos.1 (by omega)
    exact hij ((mem_filter.1 (h1.1 hx)).2.symm.trans (mem_filter.1 (h2.1 hx)).2)

/-- What remains for `Statement` is the lower bound. -/
theorem statement_of_lower (h : ∀ k n, 0 < k → ∀ π : Equiv.Perm (Fin n), F k n ≤ monoCount π (k+1)) :
    Statement := fun k n hk _ => by
  rw [myersNumber_eq k n hk]; exact ⟨h k n hk, upper k n hk⟩

end Myers
