module

public import Alspach.SofData3

@[expose] public section

/-!
# SOF, strip `S = {1,2,3}`: Lemma 46 of V (arXiv:1204.3709, §6.1.1)

* `Small M`: every entry of `M` is 3, 4 or 5; `sum_eq_counts`, `sub345` (count bookkeeping);
* `HasDecomp P n M`: a decomposition of the strip `J_n` whose lengths are a reordering of `M`;
  `HasDecomp.concat` is V's concatenation;
* `lemma46`: `J_n → M` for every list `M` of 3s, 4s and 5s with sum `3n` (V Lemma 46);
* `HasDecompK n k M` and `glue47`: the long-cycle form used by Lemma 47 (`Alspach/Sof3L47.lean`).
-/

namespace Alspach.JFW.Sof3

open Alspach.JFW List

/-- Every entry is 3, 4 or 5. -/
def Small (M : List ℕ) : Prop := ∀ m ∈ M, m = 3 ∨ m = 4 ∨ m = 5

theorem Small.of_subset {M N : List ℕ} (h : Small M) (hs : ∀ x ∈ N, x ∈ M) : Small N :=
  fun x hx => h x (hs x hx)

theorem sum_eq_counts {M : List ℕ} (hM : Small M) :
    M.sum = 3 * M.count 3 + 4 * M.count 4 + 5 * M.count 5 := by
  induction M with
  | nil => simp
  | cons m M ih =>
    have ih := ih (fun x hx => hM x (List.mem_cons_of_mem _ hx))
    rcases hM m List.mem_cons_self with rfl | rfl | rfl <;>
      simp only [List.sum_cons, List.count_cons] <;> simp <;> omega

theorem length_eq_counts {M : List ℕ} (hM : Small M) :
    M.length = M.count 3 + M.count 4 + M.count 5 := by
  induction M with
  | nil => simp
  | cons m M ih =>
    have ih := ih (fun x hx => hM x (List.mem_cons_of_mem _ hx))
    rcases hM m List.mem_cons_self with rfl | rfl | rfl <;>
      simp only [List.length_cons, List.count_cons] <;> simp <;> omega

/-- The list with `a` threes, `b` fours and `c` fives. -/
def rep (a b c : ℕ) : List ℕ := replicate a 3 ++ replicate b 4 ++ replicate c 5

theorem sum_rep (a b c : ℕ) : (rep a b c).sum = 3 * a + 4 * b + 5 * c := by
  simp [rep, List.sum_replicate]; ring

theorem small_rep (a b c : ℕ) : Small (rep a b c) := by
  intro x hx
  simp only [rep, List.mem_append, List.mem_replicate] at hx
  omega

theorem sub345 {M : List ℕ} {a b c : ℕ} (h3 : a ≤ M.count 3) (h4 : b ≤ M.count 4)
    (h5 : c ≤ M.count 5) : rep a b c <+~ M := by
  rw [List.subperm_ext_iff]
  intro x hx
  simp only [rep, List.mem_append, List.mem_replicate] at hx
  rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;>
    simp [rep, List.count_append, List.count_replicate] <;> omega

/-- A decomposition of the strip `J_n` whose lengths are a reordering of `M`. -/
def HasDecomp (P : Shape) (n : ℕ) (M : List ℕ) : Prop :=
  ∃ cs : List (List ℕ), IsDecomp (edges P n) cs ∧ (cs.map List.length).Perm M

theorem HasDecomp.perm {P : Shape} {n : ℕ} {M M' : List ℕ} (h : HasDecomp P n M)
    (hp : M.Perm M') : HasDecomp P n M' :=
  let ⟨cs, h1, h2⟩ := h; ⟨cs, h1, h2.trans hp⟩

/-- V §6.1.1: concatenation `J_x → X` and `J_y → Y` give `J_{x+y} → X, Y`. -/
theorem HasDecomp.concat {P : Shape} {x y : ℕ} {X Y : List ℕ} (hX : HasDecomp P x X)
    (hY : HasDecomp P y Y) : HasDecomp P (x + y) (X ++ Y) := by
  obtain ⟨cs, hcs, hcl⟩ := hX
  obtain ⟨ds, hds, hdl⟩ := hY
  obtain ⟨h, hl⟩ := Alspach.JFW.concat hcs hds
  exact ⟨_, h, by rw [hl]; exact hcl.append hdl⟩

theorem hasDecomp_of {P : Shape} {n : ℕ} {cs : List (List ℕ)} {L M : List ℕ}
    (h : IsDecomp (edges P n) cs) (hl : cs.map List.length = L) (hp : L.Perm M) :
    HasDecomp P n M :=
  ⟨cs, h, hl ▸ hp⟩

/-- Split off `rep a b c` from `M`: the rest is a list of 3s, 4s and 5s with the remaining sum. -/
theorem split_rep {M : List ℕ} {a b c : ℕ} (hM : Small M) (h3 : a ≤ M.count 3)
    (h4 : b ≤ M.count 4) (h5 : c ≤ M.count 5) :
    ∃ Y, M.Perm (rep a b c ++ Y) ∧ Small Y ∧ M.sum = 3 * a + 4 * b + 5 * c + Y.sum := by
  obtain ⟨l, hl, hsub⟩ := sub345 (M := M) h3 h4 h5
  obtain ⟨Y, hY0⟩ := hsub.exists_perm_append
  have hY : M.Perm (rep a b c ++ Y) := hY0.trans (hl.append_right Y)
  refine ⟨Y, hY, hM.of_subset fun x hx => hY.symm.subset (List.mem_append_right _ hx), ?_⟩
  rw [hY.sum_eq, List.sum_append, sum_rep]

/-- The inductive step of Lemma 46: split off a base decomposition `J_y → rep a b c`. -/
theorem step46 {n y a b c : ℕ} {M : List ℕ}
    (ih : ∀ m < n, ∀ M : List ℕ, Small M → M.sum = 3 * m → HasDecomp .s3 m M)
    (hb : HasDecomp .s3 y (rep a b c)) (hy : 3 * a + 4 * b + 5 * c = 3 * y) (hy1 : 1 ≤ y)
    (hM : Small M) (hs : M.sum = 3 * n) (h3 : a ≤ M.count 3) (h4 : b ≤ M.count 4)
    (h5 : c ≤ M.count 5) : HasDecomp .s3 n M := by
  obtain ⟨Y, hY, hYs, hsum⟩ := split_rep hM h3 h4 h5
  have hYsum : Y.sum = 3 * (n - y) := by omega
  have hrest := ih (n - y) (by omega) Y hYs hYsum
  have h := hrest.concat hb
  rw [show n - y + y = n by omega] at h
  exact h.perm (List.perm_append_comm.trans hY.symm)

theorem base_j1 : HasDecomp .s3 1 (rep 1 0 0) := hasDecomp_of j1_3_dec j1_3_len (by decide)
theorem base_j3 : HasDecomp .s3 3 (rep 0 1 1) := hasDecomp_of j3_45_dec j3_45_len (by decide)
theorem base_j4 : HasDecomp .s3 4 (rep 0 3 0) := hasDecomp_of j4_444_dec j4_444_len (by decide)
theorem base_j5 : HasDecomp .s3 5 (rep 0 0 3) := hasDecomp_of j5_555_dec j5_555_len (by decide)

/-- **V Lemma 46.** If `M` is a list of 3s, 4s and 5s with sum `3n`, then `J_n → M`. -/
theorem lemma46 (n : ℕ) : ∀ M : List ℕ, Small M → M.sum = 3 * n → HasDecomp .s3 n M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M hM hs
  have hc := sum_eq_counts hM
  have hl := length_eq_counts hM
  rcases Nat.eq_zero_or_pos M.length with h0 | hpos
  · have hM0 : M = [] := List.eq_nil_of_length_eq_zero h0
    subst hM0
    have hn : n = 0 := by simp at hs; omega
    subst hn
    exact ⟨[], isDecomp_strip (by decide +kernel), List.Perm.refl _⟩
  · have key : 1 ≤ M.count 3 ∨ (1 ≤ M.count 4 ∧ 1 ≤ M.count 5) ∨ 3 ≤ M.count 4 ∨
        3 ≤ M.count 5 := by omega
    rcases key with h | ⟨h4, h5⟩ | h | h
    · exact step46 ih base_j1 rfl le_rfl hM hs h (Nat.zero_le _) (Nat.zero_le _)
    · exact step46 ih base_j3 rfl (by norm_num) hM hs (Nat.zero_le _) h4 h5
    · exact step46 ih base_j4 rfl (by norm_num) hM hs (Nat.zero_le _) h (Nat.zero_le _)
    · exact step46 ih base_j5 rfl (by norm_num) hM hs (Nat.zero_le _) (Nat.zero_le _) h

/-! ## The long-cycle form (Lemma 47) -/

/-- `J_n → M, k` with the `k`-cycle first and on the vertices `{0, …, k-1}` (V Lemma 47). -/
def HasDecompK (n k : ℕ) (M : List ℕ) : Prop :=
  ∃ C rest, IsDecomp (edges .s3 n) (C :: rest) ∧ KPrefix k C ∧ (rest.map List.length).Perm M

/-- V Lemma 47, proof: a table entry `J_x → X, k` followed by `J_y → Y` from Lemma 46. -/
theorem glue47 {x k a b c n : ℕ} {cs : List (List ℕ)} {M : List ℕ}
    (hdec : IsDecomp (edges .s3 x) cs) (hside : KPrefix k (cs.headD []))
    (hlen : (cs.tail.map List.length).Perm (rep a b c)) (hne : cs ≠ [])
    (hx : 3 * a + 4 * b + 5 * c + k = 3 * x)
    (hM : Small M) (hs : M.sum + k = 3 * n) (h3 : a ≤ M.count 3) (h4 : b ≤ M.count 4)
    (h5 : c ≤ M.count 5) : HasDecompK n k M := by
  obtain ⟨C, rest, rfl⟩ : ∃ C rest, cs = C :: rest := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons C rest => exact ⟨C, rest, rfl⟩
  obtain ⟨Y, hY, hYs, hsum⟩ := split_rep hM h3 h4 h5
  obtain ⟨ds, hds, hdl⟩ := lemma46 (n - x) Y hYs (by omega)
  obtain ⟨h, -⟩ := Alspach.JFW.concat hdec hds
  rw [show x + (n - x) = n by omega] at h
  refine ⟨C, rest ++ ds.map (List.map (fun v => x + v)), h, hside, ?_⟩
  rw [List.map_append, map_length_map]
  exact (hlen.append hdl).trans hY.symm

end Alspach.JFW.Sof3
