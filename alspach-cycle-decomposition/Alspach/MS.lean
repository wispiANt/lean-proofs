module

public import Alspach.Lists

@[expose] public section

namespace Alspach

private def blocks (n a b c h : ℕ) : List ℕ :=
  List.replicate a 3 ++ List.replicate b 4 ++ List.replicate c 5 ++ List.replicate h n

private theorem order_ge_seven {n : ℕ} {M : List ℕ} (h : IsAdmissible n M)
    (hN : 2 ≤ nu n M) (hother : ∃ x ∈ M, x ≠ 3 ∧ x ≠ n) : 7 ≤ n := by
  have lower (L : List ℕ) (hL : ∀ x ∈ L, 3 ≤ x) :
      n * nu n L + (if ∃ x ∈ L, x ≠ n then 3 else 0) ≤ L.sum := by
    classical
    induction L with
    | nil => simp [nu]
    | cons x L ih =>
      specialize ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))
      have hx := hL x (by simp)
      by_cases e : x = n
      · subst x
        simpa [nu, List.count_cons, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using Nat.add_le_add_left ih n
      · rw [List.sum_cons]
        have he : ∃ y ∈ x :: L, y ≠ n := ⟨x, by simp, e⟩
        simp only [if_pos he, nu, List.count_cons, beq_iff_eq, if_neg e, Nat.add_zero]
        simp only [nu] at ih
        split_ifs at ih <;> omega
  obtain ⟨x, hx, _, hxn⟩ := hother
  have hlow := lower M (fun y hy => (h.1 y hy).1)
  rw [if_pos ⟨x, hx, hxn⟩, h.2] at hlow
  have hn3 : 3 ≤ n := by
    have hm : n ∈ M := List.count_pos_iff.1 (by simpa only [nu] using (show 0 < nu n M by omega))
    exact (h.1 n hm).1
  by_contra! hn
  have hh : (n - 1) / 2 ≤ 2 := by omega
  have hu := Nat.mul_le_mul_left n hh
  have hl := Nat.mul_le_mul_left n hN
  omega

private theorem block_perm {n : ℕ} {M : List ℕ} (hn : 7 ≤ n)
    (h : ∀ x ∈ M, 3 ≤ x ∧ x ≤ n) :
    M.Perm (blocks n (nu 3 M) (nu 4 M) (nu 5 M) (nu n M) ++
      M.filter (fun x => decide (6 ≤ x ∧ x + 1 ≤ n))) := by
  generalize he : M.filter (fun x => decide (6 ≤ x ∧ x + 1 ≤ n)) = K
  have hK : ∀ x ∈ K, 6 ≤ x ∧ x + 1 ≤ n := by
    rw [← he]
    intro x hx
    simpa using (List.mem_filter.1 hx).2
  apply List.perm_iff_count.2
  intro x
  simp only [blocks, nu, List.count_append, List.count_replicate, beq_iff_eq]
  by_cases h3 : x = 3
  · subst x
    have hz : K.count 3 = 0 := List.count_eq_zero.2 (fun h => by have := hK _ h; omega)
    simp [hz, show n ≠ 3 by omega]
  by_cases h4 : x = 4
  · subst x
    have hz : K.count 4 = 0 := List.count_eq_zero.2 (fun h => by have := hK _ h; omega)
    simp [hz, show n ≠ 4 by omega]
  by_cases h5 : x = 5
  · subst x
    have hz : K.count 5 = 0 := List.count_eq_zero.2 (fun h => by have := hK _ h; omega)
    simp [hz, show n ≠ 5 by omega]
  by_cases hx : x = n
  · subst x
    have hz : K.count n = 0 := List.count_eq_zero.2 (fun h => by have := hK _ h; omega)
    simp [hz, Ne.symm h3, Ne.symm h4, Ne.symm h5]
  simp only [Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm hx, if_false, Nat.zero_add]
  by_cases hm : x ∈ M
  · have := h x hm
    rw [← he, List.count_filter (by simpa using (show 6 ≤ x ∧ x + 1 ≤ n by omega))]
  · rw [List.count_eq_zero.2 hm, List.count_eq_zero.2]
    rw [← he]
    exact fun hx => hm (List.mem_filter.1 hx).1

private theorem split_blocks (n a b c h A B C H : ℕ) (K : List ℕ) :
    (blocks n (a+A) (b+B) (c+C) (h+H) ++ K).Perm
      ((blocks n a b c h ++ K) ++ blocks n A B C H) := by
  apply List.perm_iff_count.2
  intro x
  simp only [blocks, List.count_append, List.count_replicate]
  split_ifs <;> omega

/-- V, Lemma 6 (MsLemma), properties (1)–(6). A permutation expresses a partition
of length occurrences, so the result does not depend on the list order. -/
theorem msLemma {n : ℕ} {M : List ℕ} (h : IsAncestor n M) (hN : 2 ≤ nu n M)
    (hother : ∃ x ∈ M, x ≠ 3 ∧ x ≠ n) :
    ∃ S T : List ℕ, M.Perm (S ++ T) ∧
      (∃ j : ℕ, 2 ≤ j ∧ j ≤ 8 ∧ S.sum = j * n ∧ (nu 5 M ≤ 2 → j ≤ 7)) ∧
      (S.sum = 2*n → nu n S = 1 ∧ ∃ h ≥ 1, T = List.replicate h n) ∧
      (S.sum = 3*n → nu n S ≤ 1 ∧ ∃ h ≥ 1, T = List.replicate h n) ∧
      ((∃ j : ℕ, 4 ≤ j ∧ j ≤ 8 ∧ S.sum = j*n) → 3 ≤ nu 5 M →
        nu n S = 0 ∧ ∃ r h : ℕ, 2 ≤ h ∧ T = List.replicate (r*n) 5 ++ List.replicate h n) ∧
      ((∃ j : ℕ, 4 ≤ j ∧ j ≤ 7 ∧ S.sum = j*n) → nu 5 M ≤ 2 →
        nu n S = 0 ∧ ∃ t q h : ℕ, 2 ≤ h ∧
          T = List.replicate (t*n) 3 ++ List.replicate (q*n) 4 ++ List.replicate h n) ∧
      ¬ (∃ t : ℕ, 3*t = 5*n ∧ S.Perm (List.replicate t 3)) := by
  classical
  obtain ⟨ha, hmid, h54, h53, h453, _, _⟩ := h
  have hn := order_ge_seven ha hN hother
  have hp := block_perm hn ha.1
  let K := M.filter (fun x => decide (6 ≤ x ∧ x + 1 ≤ n))
  have hKm : ∀ x ∈ K, 6 ≤ x ∧ x + 1 ≤ n := by
    intro x hx
    simpa using (List.mem_filter.1 hx).2
  have hkl : K.length ≤ 1 := by simpa only [K, nuMid, List.countP_eq_length_filter] using hmid
  have hks : K.sum < n := by
    cases he : K with
    | nil => simp; omega
    | cons x xs =>
      have hx := hKm x (by rw [he]; simp)
      have hkl' : xs.length + 1 ≤ 1 := by simpa only [he, List.length_cons] using hkl
      have hxs : xs = [] := List.length_eq_zero_iff.1 (by omega)
      simp [hxs]; omega
  have hkN : K.count n = 0 := List.count_eq_zero.2 (fun h => by have := hKm _ h; omega)
  let A := nu 3 M / n
  let B := nu 4 M / n
  let C := nu 5 M / n
  let a := nu 3 M % n
  let b := nu 4 M % n
  let c := nu 5 M % n
  let H := nu n M
  have hA : nu 3 M = a + A*n := by simpa [a, A, Nat.mul_comm n] using (Nat.mod_add_div (nu 3 M) n).symm
  have hB : nu 4 M = b + B*n := by simpa [b, B, Nat.mul_comm n] using (Nat.mod_add_div (nu 4 M) n).symm
  have hC : nu 5 M = c + C*n := by simpa [c, C, Nat.mul_comm n] using (Nat.mod_add_div (nu 5 M) n).symm
  have hlt (x : ℕ) : x % n < n := Nat.mod_lt _ (by omega)
  have halt : a < n := hlt _
  have hblt : b < n := hlt _
  have hclt : c < n := hlt _
  have hmle (x : ℕ) : x % n ≤ x := Nat.mod_le _ _
  have hale : a ≤ nu 3 M := hmle _
  have hble : b ≤ nu 4 M := hmle _
  have hcle : c ≤ nu 5 M := hmle _
  let s := 3*a + 4*b + 5*c + K.sum
  have hs9 : s < 9*n := by
    dsimp [s]
    by_cases h5 : 3 ≤ nu 5 M
    · have f := h54 h5
      have g := h53 (by omega)
      omega
    · omega
  have hs8 : nu 5 M ≤ 2 → s < 8*n := by
    intro h5
    dsimp [s]
    by_cases hf : 1 ≤ nu 5 M ∧ 1 ≤ nu 4 M
    · have := h453 hf.2 hf.1
      omega
    · omega
  have hsum := hp.sum_eq
  change M.sum = (blocks n (nu 3 M) (nu 4 M) (nu 5 M) H ++ K).sum at hsum
  rw [ha.2, hA, hB, hC] at hsum
  simp only [blocks, List.sum_append, List.sum_replicate_nat] at hsum
  have hsum' : ((n-1)/2) * n = s + (3*A + 4*B + 5*C + H)*n := by
    dsimp [s]
    calc
      _ = n * ((n-1)/2) := Nat.mul_comm ..
      _ = (a+A*n)*3 + (b+B*n)*4 + (c+C*n)*5 + H*n + K.sum := hsum
      _ = _ := by ring
  have hl : 3*A + 4*B + 5*C + H ≤ (n-1)/2 := by
    by_contra! hh
    have := Nat.mul_lt_mul_of_pos_right hh (show 0 < n by omega)
    omega
  let j := (n-1)/2 - (3*A + 4*B + 5*C + H)
  have hsj : s = j*n := by
    dsimp [j]
    rw [Nat.sub_mul, hsum']
    omega
  have hj8 : j ≤ 8 := by
    by_contra! hh
    have := Nat.mul_le_mul_right n hh
    omega
  have hj7 : nu 5 M ≤ 2 → j ≤ 7 := by
    intro h5
    by_contra! hh
    have := Nat.mul_le_mul_right n hh
    have := hs8 h5
    omega
  have highAC : 3 ≤ nu 5 M → A = 0 ∧ B = 0 := by
    intro h5
    have := h53 (by omega)
    have := h54 h5
    exact ⟨Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)⟩
  have lowC : nu 5 M ≤ 2 → C = 0 := fun h5 => Nat.div_eq_of_lt (by omega)
  have hnon : 0 < b + c + K.sum + B + C := by
    by_contra! hzero
    have hb0 : nu 4 M = 0 := by rw [hB, show B=0 by omega, show b=0 by omega]; simp
    have hc0 : nu 5 M = 0 := by rw [hC, show C=0 by omega, show c=0 by omega]; simp
    obtain ⟨x, hx, h3, hxN⟩ := hother
    have hx' := hp.mem_iff.1 hx
    have hKnil : K = [] := by
      cases e : K with
      | nil => rfl
      | cons y ys =>
        have := hKm y (by rw [e]; simp)
        simp [e] at hzero
        omega
    change x ∈ blocks n (nu 3 M) (nu 4 M) (nu 5 M) H ++ K at hx'
    simp [blocks, hb0, hc0, hKnil, h3, hxN] at hx'
  -- Add one full block in the priority order prescribed by the paper.
  let d4 := if j < 4 ∧ 0 < B then 1 else 0
  let d5 := if j < 4 ∧ B = 0 ∧ 0 < C then 1 else 0
  let d3 := if j < 4 ∧ B = 0 ∧ C = 0 ∧ 0 < A then 1 else 0
  let dN := if (j = 1 ∨ j = 2) ∧ A = 0 ∧ B = 0 ∧ C = 0 then 1 else 0
  have hds : d3 ≤ A ∧ d4 ≤ B ∧ d5 ≤ C ∧ dN ≤ H := by
    dsimp [d3, d4, d5, dN, H]
    split_ifs <;> omega
  let l := j + 3*d3 + 4*d4 + 5*d5 + dN
  have hjzero : j = 0 → b = 0 ∧ c = 0 ∧ K.sum = 0 := by
    intro hz
    rw [hz, Nat.zero_mul] at hsj
    dsimp [s] at hsj
    omega
  have hlrange : 2 ≤ l ∧ l ≤ 8 ∧ (nu 5 M ≤ 2 → l ≤ 7) := by
    have := lowC
    dsimp [l, d3, d4, d5, dN]
    split_ifs <;> (first | omega | (constructor; · omega; constructor; · omega; intro h5; have := hj7 h5; omega) |
      (have hz := hjzero (by omega); omega))
  have hlow : l ≤ 3 → A - d3 = 0 ∧ B - d4 = 0 ∧ C - d5 = 0 ∧ dN ≤ 1 := by
    dsimp [l, d3, d4, d5, dN]
    split_ifs <;> omega
  have htwo : l = 2 → dN = 1 := by
    dsimp [l, d3, d4, d5, dN]
    split_ifs <;> omega
  have hlarge : 4 ≤ l → dN = 0 := by
    dsimp [l, d3, d4, d5, dN]
    split_ifs <;> omega
  have hkeep : 0 < b + d4*n + (c+d5*n) + K.sum := by
    by_contra! hz
    have he : j < 4 := by
      by_contra! hh
      have := Nat.mul_le_mul_right n hh
      dsimp [s] at hsj
      omega
    by_cases hb' : 0 < B
    · have : d4 = 1 := if_pos ⟨he, hb'⟩
      rw [this, Nat.one_mul] at hz
      omega
    · have : d5 = 1 := if_pos ⟨he, by omega, by omega⟩
      rw [this, Nat.one_mul] at hz
      omega
  let S := blocks n (a+d3*n) (b+d4*n) (c+d5*n) dN ++ K
  let T := blocks n ((A-d3)*n) ((B-d4)*n) ((C-d5)*n) (H-dN)
  have hpart : M.Perm (S ++ T) := by
    change M.Perm (blocks n (nu 3 M) (nu 4 M) (nu 5 M) H ++ K) at hp
    rw [hA, hB, hC, show H = dN + (H-dN) by omega,
      show a+A*n = (a+d3*n) + (A-d3)*n by
        rw [Nat.sub_mul, Nat.add_assoc, Nat.add_sub_of_le (Nat.mul_le_mul_right n hds.1)],
      show b+B*n = (b+d4*n) + (B-d4)*n by
        rw [Nat.sub_mul, Nat.add_assoc, Nat.add_sub_of_le (Nat.mul_le_mul_right n hds.2.1)],
      show c+C*n = (c+d5*n) + (C-d5)*n by
        rw [Nat.sub_mul, Nat.add_assoc, Nat.add_sub_of_le (Nat.mul_le_mul_right n hds.2.2.1)]] at hp
    exact hp.trans (split_blocks ..)
  have hS : S.sum = l*n := by
    simp only [S, blocks, List.sum_append, List.sum_replicate_nat]
    calc
      _ = s + (3*d3+4*d4+5*d5+dN)*n := by dsimp [s]; ring
      _ = _ := by rw [hsj]; dsimp [l]; ring
  have hSN : nu n S = dN := by
    simp [S, blocks, nu, List.count_replicate, hkN,
      show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega,
      show 3 ≠ n by omega, show 4 ≠ n by omega, show 5 ≠ n by omega]
  have eqmul {u v : ℕ} (h : u*n = v*n) : u = v := by
    by_contra hh
    rcases lt_or_gt_of_ne hh with hh | hh <;>
      have := Nat.mul_lt_mul_of_pos_right hh (show 0 < n by omega) <;> omega
  have htlow (hh : l ≤ 3) : T = List.replicate (H-dN) n := by
    obtain ⟨h1, h2, h3, _⟩ := hlow hh
    simp [T, blocks, h1, h2, h3]
  refine ⟨S, T, hpart, ⟨l, hlrange.1, hlrange.2.1, hS, hlrange.2.2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h2
    have hl2 := eqmul (hS.symm.trans h2)
    have hd := htwo hl2
    exact ⟨hSN.trans hd, H-dN, by omega, htlow (by omega)⟩
  · intro h3
    have hl3 := eqmul (hS.symm.trans h3)
    have hd := (hlow (by omega)).2.2.2
    exact ⟨by omega, H-dN, by omega, htlow (by omega)⟩
  · rintro ⟨v, hv, _, hSv⟩ h5
    have hlv := eqmul (hS.symm.trans hSv)
    have hd := hlarge (by omega)
    obtain ⟨hA0, hB0⟩ := highAC h5
    refine ⟨hSN.trans hd, C-d5, H-dN, by omega, ?_⟩
    simp [T, blocks, hA0, hB0]
  · rintro ⟨v, hv, _, hSv⟩ h5
    have hlv := eqmul (hS.symm.trans hSv)
    have hd := hlarge (by omega)
    refine ⟨hSN.trans hd, A-d3, B-d4, H-dN, by omega, ?_⟩
    simp [T, blocks, lowC h5]
  · rintro ⟨t, _, ht⟩
    have hs3 : ∀ x ∈ S, x = 3 := by
      intro x hx
      exact (List.mem_replicate.1 (ht.mem_iff.1 hx)).2
    have h4z : b+d4*n = 0 := by
      by_contra! hz
      have hm : 4 ∈ S := by
        simp only [S, blocks, List.mem_append, List.mem_replicate]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨by omega, trivial⟩)))
      have := hs3 4 hm
      omega
    have h5z : c+d5*n = 0 := by
      by_contra! hz
      have hm : 5 ∈ S := by
        simp only [S, blocks, List.mem_append, List.mem_replicate]
        exact Or.inl (Or.inl (Or.inr ⟨by omega, trivial⟩))
      have := hs3 5 hm
      omega
    have hkz : K.sum = 0 := by
      cases e : K with
      | nil => simp
      | cons x xs =>
        have hx : x ∈ K := by rw [e]; simp
        have hm : x ∈ S := List.mem_append.2 (Or.inr hx)
        have := hs3 x hm
        have := hKm x hx
        omega
    omega

end Alspach
