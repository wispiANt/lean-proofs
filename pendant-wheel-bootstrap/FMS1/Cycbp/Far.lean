module

public import FMS1.Cycbp.CyclePend
import all FMS1.Cycbp.CyclePend
public import FMS1.Cycbp.PathRound
import all FMS1.Cycbp.PathRound

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Cycbp/Far.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-
# Far pairs (stage 5, part 2): Lemma "topath", short paths, Theorem "far pairs"

Paper: `sec_paths.tex`, Lemma "topath" (via (Mono)), Lemma "difference 3", Lemma "an ordering",
Lemma "short paths", Theorem "far pairs". The round bound is stated in the form used by the upper
bound: a pair joined by a path on `m ≥ k` vertices is joined by round `max((k+1)/2, r(m,k))`.

Status: see the end of the file.
-/

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

/-- **Lemma "topath".** If `x`, `y` are the ends of a path of `G` on `m` vertices and the ends of `P_m`
are adjacent in `P_m^t`, then `xy` is an edge of `G_t` (by (Mono)). -/
theorem topath {G : SimpleGraph V} {m t : ℕ} {f : ℕ → V} {x y : V} (hf : IsPathFn G m f x y)
    (h : (PP k m t).Adj ⟨0, hf.pos⟩ ⟨m - 1, by have := hf.pos; omega⟩) : (proc k G t).Adj x y := by
  let φf : Fin m → V := fun i => f i.val
  have hφ : Function.Injective φf := fun i j e => Fin.ext (hf.inj _ _ i.2 j.2 e)
  let φ : Fin m ↪ V := ⟨φf, hφ⟩
  have hle : (pathGraph m).map φ ≤ G := by
    intro a b hab
    rw [SimpleGraph.map_adj] at hab
    obtain ⟨i, j, hij, rfl, rfl⟩ := hab
    rw [pathGraph_adj] at hij
    change G.Adj (f i.val) (f j.val)
    rcases hij with h | h
    · have := hf.adj i.val (by omega); rwa [h] at this
    · have := hf.adj j.val (by omega); rw [h] at this; exact this.symm
  have h1 := proc_le_proc (k := k) hle t
  rw [proc_map] at h1
  have h2 := h1 ((SimpleGraph.map_adj φ _ _ _).mpr ⟨_, _, h, rfl, rfl⟩)
  change (proc k G t).Adj (f 0) (f (m - 1)) at h2
  rwa [hf.start, hf.stop] at h2

/-! ## Lemma "difference 3" and Lemma "an ordering" -/

/-- **Lemma "difference 3".** `k ≥ 7`, `n ≥ b + 3`, `2 ≤ x ≤ b - 3`: `{x, x+3}` is an edge of `P_n^2`,
by `x‥2, b+2, b+1, 1, 0, b‥x+3`. -/
theorem diff3 (hk7 : 7 ≤ k) {n x : ℕ} (hn : k + 2 ≤ n) (hx2 : 2 ≤ x) (hx : x + 4 ≤ k)
    (a b : Fin n) (ha : a.val = x) (hb : b.val = x + 3) : (PP k n 2).Adj a b := by
  let g : ℕ → ℕ := fun t => if t + 2 ≤ x then x - t else if t + 1 = x then k + 1 else
    if t = x then k else if t = x + 1 then 1 else if t = x + 2 then 0 else k + x + 2 - t
  refine PP2_of_kpath (fun e => by rw [e] at ha; omega) (PP1_kpath (by omega) g ?_ ?_ ?_ a b ?_ ?_)
  · intro t ht; simp only [g]; split_ifs <;> omega
  · intro t ht; simp only [g]; split_ifs <;> omega
  · intro t₁ t₂ h₁ h₂ e; simp only [g] at e; split_ifs at e <;> omega
  · simp only [g]; split_ifs <;> omega
  · simp only [g]; split_ifs <;> omega

/-- The ordering of `0, …, N-1` of Lemma "an ordering": first the integers `≡ 0, 1 (mod 4)` upwards,
then those `≡ 2, 3 (mod 4)` downwards. -/
def ordI (N t : ℕ) : ℕ :=
  if t < (N + 1) / 2 then 2 * t - t % 2 else 2 * (N - 1 - t) + 2 - (N - 1 - t) % 2

theorem ordI_lt {N t : ℕ} (hN : N % 2 = 1) (_h3 : 3 ≤ N) (ht : t < N) : ordI N t < N := by
  unfold ordI; split_ifs <;> omega

theorem ordI_zero {N : ℕ} (h3 : 3 ≤ N) : ordI N 0 = 0 := by
  unfold ordI; split_ifs <;> omega

theorem ordI_last {N : ℕ} (hN : N % 2 = 1) (_h3 : 3 ≤ N) : ordI N (N - 1) = 2 := by
  unfold ordI; split_ifs <;> omega

/-- **Lemma "an ordering".** Consecutive entries differ by 1 or 3. -/
theorem ordI_step {N t : ℕ} (hN : N % 2 = 1) (h3 : 3 ≤ N) (ht : t + 1 < N) :
    ordI N (t + 1) = ordI N t + 1 ∨ ordI N t = ordI N (t + 1) + 1 ∨
      ordI N (t + 1) = ordI N t + 3 ∨ ordI N t = ordI N (t + 1) + 3 := by
  unfold ordI; split_ifs <;> omega

theorem ordI_inj {N t₁ t₂ : ℕ} (hN : N % 2 = 1) (h3 : 3 ≤ N) (h₁ : t₁ < N) (h₂ : t₂ < N)
    (e : ordI N t₁ = ordI N t₂) : t₁ = t₂ := by
  unfold ordI at e; split_ifs at e <;> omega

/-! ## Lemma "short paths" -/

/-- **(b)** `d` even, `k + 1 ≤ d ≤ 2k - 4`: the ends of `P_{d+1}` are adjacent in round 2 (case
`(S_{≥2})` of the round-2 lemma, `s = 2`). -/
theorem short_even (hk5 : 5 ≤ k) (hko : k % 2 = 1) {d : ℕ} (hd0 : k + 1 ≤ d) (hd1 : d + 4 ≤ 2 * k)
    (he : d % 2 = 0) : (PP k (d + 1) 2).Adj ⟨0, by omega⟩ ⟨d, by omega⟩ :=
  PP2_of_kpath (fun e => by have := congrArg Fin.val e; simp at this; omega)
    (path_up hk5 (s := 2) (p := (d - k - 1) / 2) (q := (3 * k - 5 - d) / 2) (by norm_num) (by omega)
      (by simp only; omega) (by simp only; omega))

/-- The pair `{b-2, d}` at odd difference `e = d - b + 2`, `5 ≤ e ≤ b - 1`, is an edge of
`P_{d+1}^2` (case `(S_1)` with room on the left, by reflection). -/
theorem short_S1 (hk7 : 7 ≤ k) (hko : k % 2 = 1) {d : ℕ} (hd0 : k + 2 ≤ d) (hd1 : d + 4 ≤ 2 * k)
    (ho : d % 2 = 1) : (PP k (d + 1) 2).Adj ⟨k - 3, by omega⟩ ⟨d, by omega⟩ := by
  apply PP_adj_of_rev
  have hr1 : Fin.rev (⟨d, by omega⟩ : Fin (d + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp [Fin.rev] <;> omega)
  have hr2 : Fin.rev (⟨k - 3, by omega⟩ : Fin (d + 1)) = ⟨d + 3 - k, by omega⟩ :=
    Fin.ext (by simp [Fin.rev] <;> omega)
  rw [hr1, hr2]
  exact PP2_of_kpath (fun e => by have := congrArg Fin.val e; simp at this; omega)
    (path_up (by omega) (s := 1) (p := (d + 2 - k) / 2) (q := (3 * k - 6 - d) / 2) le_rfl (by omega)
      (by simp only; omega) (by simp only; omega))

/-- **(c)** `d` odd, `k + 2 ≤ d ≤ 2k - 4` (so `k ≥ 7`): the ends of `P_{d+1}` are adjacent in round 3,
by `0, 1, b+1, b - i_1, …, b - i_N, d` with `N = b - 3`. -/
theorem short_odd (hk7 : 7 ≤ k) (hko : k % 2 = 1) {d : ℕ} (hd0 : k + 2 ≤ d) (hd1 : d + 4 ≤ 2 * k)
    (ho : d % 2 = 1) : (PP k (d + 1) 3).Adj ⟨0, by omega⟩ ⟨d, by omega⟩ := by
  have hN : (k - 4) % 2 = 1 := by omega
  have hN3 : 3 ≤ k - 4 := by omega
  let g : ℕ → ℕ := fun t => if t = 0 then 0 else if t = 1 then 1 else if t = 2 then k else
    if t < k - 1 then (k - 1) - ordI (k - 4) (t - 3) else d
  have g0 : g 0 = 0 := rfl
  have g1 : g 1 = 1 := rfl
  have g2 : g 2 = k := rfl
  have gm : ∀ t, 3 ≤ t → t < k - 1 → g t = (k - 1) - ordI (k - 4) (t - 3) := fun t h h' => by
    simp only [g, show t ≠ 0 by omega, show t ≠ 1 by omega, show t ≠ 2 by omega, h', ite_true,
      ite_false]
  have gl : g (k - 1) = d := by
    simp only [g, show k - 1 ≠ 0 by omega, show k - 1 ≠ 1 by omega, show k - 1 ≠ 2 by omega,
      lt_irrefl, ite_false]
  have hlt : ∀ t, t < k → g t < d + 1 := by
    intro t ht
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ (3 ≤ t ∧ t < k - 1) ∨ t = k - 1) with
      rfl | rfl | rfl | h | rfl
    · rw [g0]; omega
    · rw [g1]; omega
    · rw [g2]; omega
    · rw [gm t h.1 h.2]; omega
    · rw [gl]; omega
  have P12 : ∀ {a b : Fin (d + 1)}, (PP k (d + 1) 1).Adj a b → (PP k (d + 1) 2).Adj a b :=
    fun h => proc_mono k _ (by omega) h
  have hp : HasKPath (PP k (d + 1) 2) k ⟨0, by omega⟩ ⟨d, by omega⟩ := by
    refine hasKPath_of_vals g (by omega) hlt ?_ ?_ _ _ g0 gl
    · intro t ht
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ (3 ≤ t ∧ t + 2 < k) ∨ t + 2 = k) with
        rfl | rfl | rfl | h | h
      · apply P12; rw [PP1_adj (by omega)]; simp only [Nat.zero_add, g0, g1, true_or, or_true] <;> omega
      · apply P12; rw [PP1_adj (by omega)]; simp only [g1, g2, true_or, or_true] <;> omega
      · apply P12; rw [PP1_adj (by omega)]
        simp only [g2, gm 3 le_rfl (by omega), Nat.sub_self, ordI_zero hN3, true_or, or_true] <;> omega
      · simp only [gm t h.1 (by omega), gm (t + 1) (by omega) (by omega)]
        have hs := ordI_step (t := t - 3) hN hN3 (by omega)
        rw [show t - 3 + 1 = t + 1 - 3 by omega] at hs
        have l1 := ordI_lt (t := t - 3) hN hN3 (by omega)
        have l2 := ordI_lt (t := t + 1 - 3) hN hN3 (by omega)
        rcases hs with e | e | e | e
        · apply P12; rw [PP1_adj (by omega)]; simp only; omega
        · apply P12; rw [PP1_adj (by omega)]; simp only; omega
        · exact (diff3 hk7 (by omega) (x := (k - 1) - ordI (k - 4) (t + 1 - 3)) (by omega)
            (by omega) _ _ rfl (by simp only; omega)).symm
        · exact diff3 hk7 (by omega) (x := (k - 1) - ordI (k - 4) (t - 3)) (by omega)
            (by omega) _ _ rfl (by simp only; omega)
      · have e1 : g (t + 1) = d := by rw [show t + 1 = k - 1 by omega]; exact gl
        have e0 : g t = k - 3 := by
          rw [gm t (by omega) (by omega), show t - 3 = k - 4 - 1 by omega, ordI_last hN hN3]; omega
        convert short_S1 hk7 hko hd0 hd1 ho using 2
    · intro t₁ t₂ h₁ h₂ e
      rcases (by omega : t₁ = 0 ∨ t₁ = 1 ∨ t₁ = 2 ∨ (3 ≤ t₁ ∧ t₁ < k - 1) ∨ t₁ = k - 1) with
        rfl | rfl | rfl | a1 | rfl <;>
      rcases (by omega : t₂ = 0 ∨ t₂ = 1 ∨ t₂ = 2 ∨ (3 ≤ t₂ ∧ t₂ < k - 1) ∨ t₂ = k - 1) with
        rfl | rfl | rfl | a2 | rfl <;>
      (try simp only [g0, g1, g2, gl] at e) <;>
      first
        | rfl
        | omega
        | (rw [gm _ a2.1 a2.2] at e; have := ordI_lt (t := t₂ - 3) hN hN3 (by omega); omega)
        | (rw [gm _ a1.1 a1.2] at e; have := ordI_lt (t := t₁ - 3) hN hN3 (by omega); omega)
        | (rw [gm _ a1.1 a1.2, gm _ a2.1 a2.2] at e
           have l1 := ordI_lt (t := t₁ - 3) hN hN3 (by omega)
           have l2 := ordI_lt (t := t₂ - 3) hN hN3 (by omega)
           have := ordI_inj hN hN3 (t₁ := t₁ - 3) (t₂ := t₂ - 3) (by omega) (by omega) (by omega)
           omega)
  rw [show (3 : ℕ) = 2 + 1 from rfl, PP, proc_succ]
  exact Or.inr ⟨fun e => by have := congrArg Fin.val e; simp at this; omega, hp⟩

/-- **(a)** `d = k`: the ends of `P_{k+1}` are adjacent in round `h + 1` (Theorem "a cycle with a
vertex attached", case (B), applied to `P_{k+1}^1 ⊇ C_k + pendant`). -/
theorem short_k (hk5 : 5 ≤ k) (hko : k % 2 = 1) :
    (PP k (k + 1) ((k + 1) / 2)).Adj ⟨0, by omega⟩ ⟨k, by omega⟩ := by
  have hk : 0 < k := by omega
  let c : Fin k → Fin (k + 1) := Fin.castSucc
  have hc : Function.Injective c := Fin.castSucc_injective k
  have cval : ∀ x : ℤ, ((cyc hk c x).val : ℤ) = x % k := fun x => cv_val hk x
  -- the cycle 0, 1, …, k-1, 0 lies in P_{k+1}^1
  have hcyc : CycOf hk c (PP k (k + 1) 1) := by
    intro x
    rw [PP1_adj (by omega)]
    have e1 := cval x
    have e2 := cval (x + 1)
    have h0 := Int.emod_nonneg x (show (k : ℤ) ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos x (show (0 : ℤ) < k by omega)
    have h2 : (x + 1) % k = (x % k + 1) % k := by
      rw [Int.add_emod, Int.emod_eq_of_lt (a := 1) (by omega) (by omega)]
    rcases (by omega : x % k + 1 < k ∨ x % k + 1 = k) with h | h
    · rw [Int.emod_eq_of_lt (by omega) h] at h2; omega
    · rw [h, Int.emod_self] at h2; omega
  have hoff : Off c ⟨k, by omega⟩ := fun i e => by
    have := congrArg Fin.val e; simp [c] at this; omega
  have hlast : cyc hk c ((k : ℤ) - 1) = ⟨k - 1, by omega⟩ := by
    apply Fin.ext; have := cval ((k : ℤ) - 1)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
    show (cyc hk c ((k : ℤ) - 1)).val = k - 1
    omega
  have hland : Land hk (c := c) (H := PP k (k + 1) 1) ⟨k, by omega⟩ 1 ((k : ℤ) - 1) := by
    refine ⟨le_rfl, by omega, fun t => if t = 0 then ⟨k, by omega⟩ else cyc hk c ((k : ℤ) - 1), ?_,
      fun t ht => by simp only [show t = 0 by omega, ite_true]; exact hoff⟩
    exact { pos := by omega
            start := rfl
            stop := rfl
            adj := fun t ht => by
              simp only [show t = 0 by omega, ite_true, show (0 + 1 = 0) = False by simp, ite_false]
              rw [hlast]
              exact proc_mono k _ (Nat.zero_le 1) (pathGraph_adj.mpr (Or.inr (by simp only; omega)))
            inj := fun i j hi hj e => by
              rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
                rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
              · rfl
              · simp at e; exact absurd e.symm (hoff.ne hk _)
              · simp at e; exact absurd e (hoff.ne hk _)
              · rfl }
  have := caseB hk hc hcyc hk5 hko hoff hland 0
  have e0 : cyc hk c 0 = ⟨0, by omega⟩ := by
    apply Fin.ext; have := cval 0; rw [Int.zero_emod] at this
    show (cyc hk c 0).val = 0
    omega
  rw [e0, PP, proc_proc, show (k - 1) / 2 + 1 = (k + 1) / 2 by omega] at this
  exact this.symm

/-! ## Theorem "far pairs" -/

theorem r_ge_two {k m : ℕ} (hk5 : 5 ≤ k) (hm : k ≤ m) : 2 ≤ r m k := by
  by_contra h
  have h1 : r m k ≤ 1 := by omega
  rw [r_le_iff (by omega)] at h1
  have := sq_eq_F hk5
  have : (k - 1) * 1 ≤ (k - 1) * (k - 1) := Nat.mul_le_mul_left _ (by omega)
  simp only [pow_one] at h1
  nlinarith

/-- **Theorem "far pairs"**, in the form used: a pair joined by a path of `G` on `m ≥ k` vertices is an
edge of `G_R` for `R = max((k+1)/2, r(m,k))`. -/
theorem far_pairs (hk5 : 5 ≤ k) (hko : k % 2 = 1) {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} {x y : V}
    (hf : IsPathFn G m f x y) (hkm : k ≤ m) :
    (proc k G (max ((k + 1) / 2) (r m k))).Adj x y := by
  apply topath hf
  have mono : ∀ {i : ℕ}, i ≤ max ((k + 1) / 2) (r m k) →
      (PP k m i).Adj ⟨0, hf.pos⟩ ⟨m - 1, by have := hf.pos; omega⟩ →
      (PP k m (max ((k + 1) / 2) (r m k))).Adj ⟨0, hf.pos⟩ ⟨m - 1, by have := hf.pos; omega⟩ :=
    fun hi h => proc_mono k _ hi h
  rcases (by omega : m = k ∨ m = k + 1 ∨ (k + 2 ≤ m ∧ m + 3 ≤ 2 * k) ∨ 2 * k - 2 ≤ m) with
    h | h | h | h
  · subst h
    exact mono (by omega) ((PP1_adj (by omega)).mpr (by simp only; omega))
  · subst h
    exact mono (le_max_left _ _) (short_k hk5 hko)
  · obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one d with he | ho
    · exact mono (by omega) (short_even hk5 hko (by omega) (by omega) he)
    · exact mono (by omega) (short_odd (by omega) hko (by omega) (by omega) ho)
  · have h2 := r_ge_two hk5 hkm
    have htop : PP k m (r m k) = ⊤ := (PP_top_iff hk5 hko (by omega) h2).mpr ((r_le_iff (by omega)).mp le_rfl)
    refine mono (le_max_right _ _) ?_
    rw [htop]
    simp only [top_adj, ne_eq, Fin.mk.injEq]
    omega

end Cycbp
