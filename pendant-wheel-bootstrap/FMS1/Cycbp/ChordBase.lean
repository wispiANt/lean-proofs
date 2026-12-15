module

public import FMS1.Cycbp.Embed
import all FMS1.Cycbp.Embed

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Cycbp/ChordBase.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-
# The chord theorem (stage 4), part 0: coordinates, certificates from blocks, the graph J(k,j)

Paper: `research/ck_running_time_paper/app_chord.tex`. The vertices of a graph on `Fin k` are named by
integers read modulo `k`: `cv hk x = c_x`. A certificate in the appendix is a list of *blocks*, runs
of consecutive cycle vertices traversed up or down, joined by *jumps*; `step_adj_blocks` turns such a
list into an edge of the next round, given that (1) the blocks lie in one window of `k` consecutive
integers, are pairwise disjoint and have total length `k`, and (2) every jump is an edge.

Also here: `Jg k j` = J(k,j) (the cycle `c_0 ⋯ c_{k-1}` plus the chord `c_0 c_j`), its symmetry
`σ : c_x ↦ c_{j-x}` (`JJ_sig`), and monotonicity of the process in the graph (`proc_le_proc`).

Status: 0 `sorry`, 0 `axiom`.
-/

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

/-! ## Monotonicity in the graph, (Mono) -/

section Mono

variable {V : Type u}

theorem step_le_step {k : ℕ} {G H : SimpleGraph V} (h : G ≤ H) : step k G ≤ step k H := by
  intro x y hxy
  rcases hxy with hG | ⟨hne, hp⟩
  · exact Or.inl (h hG)
  · obtain ⟨f, hf⟩ := hp.exists_isPathFn
    exact Or.inr ⟨hne, (hf.mono h).hasKPath⟩

/-- **(Mono).** `G ≤ H` implies `G_i ≤ H_i` for every `i`. -/
theorem proc_le_proc {k : ℕ} {G H : SimpleGraph V} (h : G ≤ H) (i : ℕ) : proc k G i ≤ proc k H i := by
  induction i with
  | zero => exact h
  | succ i ih => rw [proc_succ, proc_succ]; exact step_le_step ih

theorem le_proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : G ≤ proc k G i :=
  proc_mono k G (Nat.zero_le i)

end Mono

/-! ## Integer coordinates on `Fin k` -/

section Coord

variable {k : ℕ}

/-- The cycle vertex `c_x`, `x` read modulo `k`. -/
def cv (hk : 0 < k) (x : ℤ) : Fin k :=
  ⟨(x % (k : ℤ)).toNat, by
    have h1 := Int.emod_nonneg x (show (k : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos x (show (0 : ℤ) < k by omega)
    omega⟩

theorem cv_val (hk : 0 < k) (x : ℤ) : ((cv hk x).val : ℤ) = x % k := by
  have h1 := Int.emod_nonneg x (show (k : ℤ) ≠ 0 by omega)
  simp only [cv]
  omega

theorem cv_eq_iff (hk : 0 < k) {x y : ℤ} : cv hk x = cv hk y ↔ x % k = y % k := by
  rw [Fin.ext_iff, ← cv_val hk x, ← cv_val hk y]
  omega

theorem cv_of_lt (hk : 0 < k) {x : ℤ} (h0 : 0 ≤ x) (h1 : x < k) : ((cv hk x).val : ℤ) = x := by
  rw [cv_val, Int.emod_eq_of_lt h0 h1]

theorem cv_add_k (hk : 0 < k) (x : ℤ) : cv hk (x + k) = cv hk x := by
  rw [cv_eq_iff, Int.add_emod_right]

/-- Two representatives `x = y + k` name the same vertex. -/
theorem cv_congr (hk : 0 < k) {x y : ℤ} (h : x = y + k) : cv hk x = cv hk y := by
  rw [h, cv_add_k]

/-- Inside one window of `k` consecutive integers, `cv` is injective. -/
theorem emod_inj (hk : 0 < k) {lo x y : ℤ} (hx0 : lo ≤ x) (hx1 : x < lo + k) (hy0 : lo ≤ y)
    (hy1 : y < lo + k) (h : x % k = y % k) : x = y := by
  have ex := Int.emod_add_mul_ediv x k
  have ey := Int.emod_add_mul_ediv y k
  rcases lt_trichotomy (x / k) (y / k) with hl | hl | hl
  · have : (k : ℤ) * (x / k + 1) ≤ k * (y / k) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [mul_add, mul_one] at this
    have h1 := Int.emod_nonneg x (show (k : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos y (show (0 : ℤ) < k by omega)
    omega
  · rw [hl] at ex
    omega
  · have : (k : ℤ) * (y / k + 1) ≤ k * (x / k) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [mul_add, mul_one] at this
    have h1 := Int.emod_nonneg y (show (k : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos x (show (0 : ℤ) < k by omega)
    omega

theorem cv_inj (hk : 0 < k) {lo x y : ℤ} (hx0 : lo ≤ x) (hx1 : x < lo + k) (hy0 : lo ≤ y)
    (hy1 : y < lo + k) (h : cv hk x = cv hk y) : x = y :=
  emod_inj hk hx0 hx1 hy0 hy1 ((cv_eq_iff hk).mp h)

/-- Every vertex has a representative in every window. -/
theorem exists_cv (hk : 0 < k) (u : Fin k) (lo : ℤ) : ∃ x, lo ≤ x ∧ x < lo + k ∧ cv hk x = u := by
  have h1 := Int.emod_nonneg ((u.val : ℤ) - lo) (show (k : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos ((u.val : ℤ) - lo) (show (0 : ℤ) < k by omega)
  refine ⟨lo + ((u.val : ℤ) - lo) % k, by omega, by omega, ?_⟩
  apply Fin.ext
  have : ((cv hk (lo + ((u.val : ℤ) - lo) % k)).val : ℤ) = u.val := by
    rw [cv_val, Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod,
      show lo + ((u.val : ℤ) - lo) = u.val by ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  exact_mod_cast this

end Coord

/-! ## Certificates from blocks -/

/-- A block: the run `s, s ± 1, …` of `len` cycle vertices, upwards if `up`. -/
structure Blk where
  s : ℤ
  up : Bool
  len : ℕ

namespace Blk

def val (b : Blk) (u : ℕ) : ℤ := if b.up then b.s + u else b.s - u
def last (b : Blk) : ℤ := b.val (b.len - 1)
def lo (b : Blk) : ℤ := if b.up then b.s else b.s - ((b.len : ℤ) - 1)
def hi (b : Blk) : ℤ := if b.up then b.s + ((b.len : ℤ) - 1) else b.s

theorem val_mem (b : Blk) {u : ℕ} (hu : u < b.len) : b.lo ≤ b.val u ∧ b.val u ≤ b.hi := by
  rcases b with ⟨s, up, len⟩
  dsimp only at hu
  cases up <;> simp only [lo, hi, val, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem val_inj (b : Blk) {u v : ℕ} (h : b.val u = b.val v) : u = v := by
  rcases b with ⟨s, up, len⟩
  cases up <;> simp only [val, Bool.false_eq_true, ite_false, ite_true] at h <;> omega

end Blk

/-- Disjoint blocks (as intervals). -/
def Disj (b b' : Blk) : Prop := b.hi < b'.lo ∨ b'.hi < b.lo

/-- The vertex at position `t` of the concatenated blocks. -/
def bval : List Blk → ℕ → ℤ
  | [], _ => 0
  | b :: bs, t => if t < b.len then b.val t else bval bs (t - b.len)

def btot : List Blk → ℕ
  | [] => 0
  | b :: bs => b.len + btot bs

/-- The last vertex of the last block. -/
def blast : List Blk → ℤ
  | [] => 0
  | [b] => b.last
  | _ :: b :: bs => blast (b :: bs)

theorem bval_mem : ∀ (bs : List Blk) (t : ℕ), t < btot bs → ∃ b ∈ bs, ∃ u < b.len, bval bs t = b.val u
  | [], t, h => by simp [btot] at h
  | b :: bs, t, h => by
    by_cases ht : t < b.len
    · exact ⟨b, by simp, t, ht, by simp [bval, ht]⟩
    · obtain ⟨b', hb', u, hu, e⟩ := bval_mem bs (t - b.len) (by simp only [btot] at h; omega)
      exact ⟨b', by simp [hb'], u, hu, by simp [bval, ht, e]⟩

theorem bval_inj : ∀ (bs : List Blk), bs.Pairwise Disj → ∀ t₁ t₂, t₁ < btot bs → t₂ < btot bs →
    bval bs t₁ = bval bs t₂ → t₁ = t₂
  | [], _, _, _, h, _, _ => by simp [btot] at h
  | b :: bs, hd, t₁, t₂, h₁, h₂, e => by
    rw [List.pairwise_cons] at hd
    simp only [btot] at h₁ h₂
    by_cases c₁ : t₁ < b.len <;> by_cases c₂ : t₂ < b.len
    · simp only [bval, c₁, c₂, ite_true] at e
      exact b.val_inj e
    · simp only [bval, c₁, c₂, ite_true, ite_false] at e
      obtain ⟨b', hb', u, hu, e'⟩ := bval_mem bs (t₂ - b.len) (by omega)
      have m1 := b.val_mem c₁
      have m2 := b'.val_mem hu
      have := hd.1 b' hb'
      unfold Disj at this
      omega
    · simp only [bval, c₁, c₂, ite_true, ite_false] at e
      obtain ⟨b', hb', u, hu, e'⟩ := bval_mem bs (t₁ - b.len) (by omega)
      have m1 := b.val_mem c₂
      have m2 := b'.val_mem hu
      have := hd.1 b' hb'
      unfold Disj at this
      omega
    · simp only [bval, c₁, c₂, ite_false] at e
      have := bval_inj bs hd.2 _ _ (by omega) (by omega) e
      omega

theorem bval_zero {b : Blk} (bs : List Blk) (h : 1 ≤ b.len) : bval (b :: bs) 0 = b.s := by
  simp [bval, show 0 < b.len by omega, Blk.val]

theorem bval_last : ∀ (bs : List Blk), (∀ b ∈ bs, 1 ≤ b.len) → bs ≠ [] →
    bval bs (btot bs - 1) = blast bs
  | [], _, h => absurd rfl h
  | [b], hl, _ => by
    have := hl b (by simp)
    simp [bval, btot, blast, Blk.last, show b.len - 1 < b.len by omega]
  | b :: b' :: bs, hl, _ => by
    have h1 := hl b (by simp)
    have h2 := hl b' (by simp)
    have ih := bval_last (b' :: bs) (fun c hc => hl c (List.mem_cons_of_mem _ hc)) (by simp)
    have ht : ¬ (btot (b :: b' :: bs) - 1 < b.len) := by simp only [btot]; omega
    -- port(v4.33.1): `ite_eq_right_of_eq_false _ _ (eq_false ht)` → `if_neg ht` (name absent in older core)
    rw [bval, if_neg ht, show btot (b :: b' :: bs) - 1 - b.len = btot (b' :: bs) - 1 by
      simp only [btot]; omega, ih]
    rfl

section Path

variable {k : ℕ} (hk : 0 < k) {G : SimpleGraph (Fin k)}

theorem bval_adj (hcyc : ∀ x, G.Adj (cv hk x) (cv hk (x + 1))) :
    ∀ bs : List Blk, (∀ b ∈ bs, 1 ≤ b.len) →
      bs.IsChain (fun b b' => G.Adj (cv hk b.last) (cv hk b'.s)) →
      ∀ t, t + 1 < btot bs → G.Adj (cv hk (bval bs t)) (cv hk (bval bs (t + 1)))
  | [], _, _, t, h => by simp [btot] at h
  | b :: bs, hl, hc, t, h => by
    simp only [btot] at h
    by_cases c1 : t + 1 < b.len
    · simp only [bval, c1, show t < b.len by omega, ite_true, Blk.val]
      rcases b with ⟨s, up, len⟩
      cases up
      · simp only [Bool.false_eq_true, ite_false]
        have := (hcyc (s - ((t + 1 : ℕ) : ℤ))).symm
        rwa [show s - ((t + 1 : ℕ) : ℤ) + 1 = s - (t : ℤ) by push_cast; ring] at this
      · simp only [ite_true]
        have := hcyc (s + (t : ℤ))
        rwa [show s + (t : ℤ) + 1 = s + ((t + 1 : ℕ) : ℤ) by push_cast; ring] at this
    by_cases c2 : t + 1 = b.len
    · cases bs with
      | nil => simp only [btot] at h; omega
      | cons b' bs =>
        have hb' := hl b' (by simp)
        rw [List.isChain_cons_cons] at hc
        have e1 : bval (b :: b' :: bs) t = b.last := by
          simp only [bval, show t < b.len by omega, ite_true, Blk.last]
          congr 1; omega
        have e2 : bval (b :: b' :: bs) (t + 1) = b'.s := by
          simp only [bval, show ¬ (t + 1 < b.len) by omega, ite_false, show t + 1 - b.len = 0 by omega]
          exact bval_zero bs hb'
        rw [e1, e2]
        exact hc.1
    · have ih := bval_adj hcyc bs (fun c hc' => hl c (List.mem_cons_of_mem _ hc')) hc.tail
        (t - b.len) (by omega)
      simp only [bval, show ¬ (t < b.len) by omega, show ¬ (t + 1 < b.len) by omega, ite_false]
      rwa [show t + 1 - b.len = t - b.len + 1 by omega]

/-- **Certificates from blocks.** A list of blocks inside one window of `k` consecutive integers,
pairwise disjoint, of total length `k`, whose jumps are edges, is a Hamiltonian path; so its two ends
are joined in the next round. -/
theorem step_adj_blocks (hk2 : 2 ≤ k) (hcyc : ∀ x, G.Adj (cv hk x) (cv hk (x + 1)))
    (b : Blk) (bs : List Blk) (lo : ℤ)
    (hlen : ∀ c ∈ b :: bs, 1 ≤ c.len) (htot : btot (b :: bs) = k)
    (hwin : ∀ c ∈ b :: bs, lo ≤ c.lo ∧ c.hi < lo + k)
    (hdisj : (b :: bs).Pairwise Disj)
    (hjump : (b :: bs).IsChain (fun c c' => G.Adj (cv hk c.last) (cv hk c'.s))) :
    (step k G).Adj (cv hk b.s) (cv hk (blast (b :: bs))) := by
  have range : ∀ t, t < k → lo ≤ bval (b :: bs) t ∧ bval (b :: bs) t < lo + k := by
    intro t ht
    obtain ⟨c, hc, u, hu, e⟩ := bval_mem (b :: bs) t (by omega)
    have := c.val_mem hu
    have := hwin c hc
    omega
  have hp : IsPathFn G k (fun t => cv hk (bval (b :: bs) t)) (cv hk (bval (b :: bs) 0))
      (cv hk (bval (b :: bs) (k - 1))) :=
    { pos := hk
      start := rfl
      stop := rfl
      adj := fun t ht => bval_adj hk hcyc _ hlen hjump t (by omega)
      inj := fun t₁ t₂ h₁ h₂ e => by
        have r1 := range t₁ h₁
        have r2 := range t₂ h₂
        exact bval_inj _ hdisj t₁ t₂ (by omega) (by omega)
          (cv_inj hk r1.1 r1.2 r2.1 r2.2 e) }
  have e0 := bval_zero bs (hlen b (by simp))
  have e1 := bval_last (b :: bs) hlen (by simp)
  rw [htot] at e1
  rw [e0, e1] at hp
  refine Or.inr ⟨fun e => ?_, hp.hasKPath⟩
  have := hp.inj 0 (k - 1) hk (by omega) (by rw [hp.start, hp.stop]; exact e)
  omega

end Path

/-! ## The graph J(k,j) -/

section J

variable {k : ℕ}

/-- `J(k,j)` on `Fin k`: the cycle `0, 1, …, k-1, 0` and the chord `0 j`. -/
def Jg (k j : ℕ) : SimpleGraph (Fin k) where
  Adj u v := u ≠ v ∧ (((v.val : ℤ) - u.val) % k = 1 ∨ ((u.val : ℤ) - v.val) % k = 1 ∨
    (u.val = 0 ∧ v.val = j) ∨ (u.val = j ∧ v.val = 0))
  symm := ⟨fun u v h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/-- `J_i`, the graph after `i` rounds on `J(k,j)`. -/
abbrev JJ (k j i : ℕ) : SimpleGraph (Fin k) := proc k (Jg k j) i

theorem cv_ne_succ (hk2 : 2 ≤ k) (x : ℤ) : cv (k := k) (by omega) x ≠ cv (k := k) (by omega) (x + 1) := by
  intro h
  have h' := (cv_eq_iff (by omega)).mp h
  have := Int.emod_emod_of_dvd x (dvd_refl (k : ℤ))
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, show x - (x + 1) = -1 by ring] at h'
  have h2 : (-1 : ℤ) % k = k - 1 := by
    rw [show (-1 : ℤ) = (k - 1) + k * (-1) by ring, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [h2] at h'
  omega

theorem Jg_cyc (hk2 : 2 ≤ k) (j : ℕ) (x : ℤ) :
    (Jg k j).Adj (cv (by omega) x) (cv (by omega) (x + 1)) := by
  refine ⟨cv_ne_succ hk2 x, Or.inl ?_⟩
  rw [cv_val, cv_val, ← Int.sub_emod, show x + 1 - x = 1 by ring]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem Jg_chord (hk2 : 2 ≤ k) {j : ℕ} (hj0 : 0 < j) (hjk : j < k) :
    (Jg k j).Adj (cv (by omega) 0) (cv (by omega) j) := by
  have hk : 0 < k := by omega
  have e0 : (cv hk 0).val = 0 := by have := cv_of_lt hk (x := 0) le_rfl (by omega); omega
  have ej : (cv hk j).val = j := by have := cv_of_lt hk (x := j) (by omega) (by omega); omega
  refine ⟨fun h => ?_, Or.inr (Or.inr (Or.inl ⟨e0, ej⟩))⟩
  rw [h] at e0
  omega

theorem JJ_cyc (hk2 : 2 ≤ k) (j i : ℕ) (x : ℤ) :
    (JJ k j i).Adj (cv (by omega) x) (cv (by omega) (x + 1)) :=
  le_proc k _ i (Jg_cyc hk2 j x)

theorem JJ_chord (hk2 : 2 ≤ k) {j : ℕ} (hj0 : 0 < j) (hjk : j < k) (i : ℕ) :
    (JJ k j i).Adj (cv (by omega) 0) (cv (by omega) j) :=
  le_proc k _ i (Jg_chord hk2 hj0 hjk)

/-- Cycle edges in any orientation and through the wrap, by representatives. -/
theorem JJ_cyc' (hk2 : 2 ≤ k) (j i : ℕ) {x y : ℤ}
    (h : y = x + 1 ∨ x = y + 1 ∨ y = x + 1 - k ∨ x = y + 1 - k) :
    (JJ k j i).Adj (cv (by omega) x) (cv (by omega) y) := by
  have hk : 0 < k := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact JJ_cyc hk2 j i x
  · exact (JJ_cyc hk2 j i y).symm
  · rw [← cv_add_k hk (x + 1 - k), show x + 1 - k + k = x + 1 by ring]
    exact JJ_cyc hk2 j i x
  · rw [← cv_add_k hk (y + 1 - k), show y + 1 - k + k = y + 1 by ring]
    exact (JJ_cyc hk2 j i y).symm

/-- The symmetry `σ : c_x ↦ c_{j-x}` of `J(k,j)`. -/
def sigF (hk : 0 < k) (j : ℕ) (u : Fin k) : Fin k := cv hk ((j : ℤ) - u.val)

theorem sigF_val (hk : 0 < k) (j : ℕ) (u : Fin k) :
    ((sigF hk j u).val : ℤ) = ((j : ℤ) - u.val) % k := cv_val hk _

theorem sigF_sigF (hk : 0 < k) (j : ℕ) (u : Fin k) : sigF hk j (sigF hk j u) = u := by
  apply Fin.ext
  have h : ((sigF hk j (sigF hk j u)).val : ℤ) = u.val := by
    rw [sigF_val, sigF_val, Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod,
      show (j : ℤ) - ((j : ℤ) - u.val) = u.val by ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  exact_mod_cast h

theorem sigF_inj (hk : 0 < k) (j : ℕ) : Function.Injective (sigF hk j) := by
  intro u v h
  rw [← sigF_sigF hk j u, ← sigF_sigF hk j v, h]

def sig (hk : 0 < k) (j : ℕ) : Fin k ↪ Fin k := ⟨sigF hk j, sigF_inj hk j⟩

theorem sigF_cv (hk : 0 < k) (j : ℕ) (x : ℤ) : sigF hk j (cv hk x) = cv hk ((j : ℤ) - x) := by
  unfold sigF
  rw [cv_eq_iff, Int.sub_emod, cv_val, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod]

theorem Jg_sig_adj (hk2 : 2 ≤ k) {j : ℕ} (hjk : j < k) (u v : Fin k) :
    (Jg k j).Adj (sigF (by omega) j u) (sigF (by omega) j v) ↔ (Jg k j).Adj u v := by
  have hk : 0 < k := by omega
  have hu := u.isLt
  have hv := v.isLt
  have key : ∀ w : Fin k, ((sigF hk j w).val = 0 ↔ w.val = j) ∧ ((sigF hk j w).val = j ↔ w.val = 0) := by
    intro w
    have hw := w.isLt
    have e := sigF_val hk j w
    constructor
    · constructor
      · intro h0
        rw [h0] at e
        have := emod_inj hk (lo := (j : ℤ) - k + 1) (x := (j : ℤ) - w.val) (y := 0)
          (by omega) (by omega) (by omega) (by omega) (by rw [← e]; simp)
        omega
      · intro h0
        rw [h0, sub_self, Int.zero_emod] at e
        omega
    · constructor
      · intro h0
        rw [h0] at e
        have := emod_inj hk (lo := (j : ℤ) - k + 1) (x := (j : ℤ) - w.val) (y := j)
          (by omega) (by omega) (by omega) (by omega)
          (by rw [← e, Int.emod_eq_of_lt (by omega) (by omega)])
        omega
      · intro h0
        rw [h0, Nat.cast_zero, sub_zero, Int.emod_eq_of_lt (by omega) (by omega)] at e
        omega
  have d1 : (((sigF hk j v).val : ℤ) - (sigF hk j u).val) % k = ((u.val : ℤ) - v.val) % k := by
    rw [sigF_val, sigF_val, ← Int.sub_emod]; ring_nf
  have d2 : (((sigF hk j u).val : ℤ) - (sigF hk j v).val) % k = ((v.val : ℤ) - u.val) % k := by
    rw [sigF_val, sigF_val, ← Int.sub_emod]; ring_nf
  simp only [Jg, ne_eq, (sigF_inj hk j).eq_iff, d1, d2, (key u).1, (key u).2, (key v).1, (key v).2]
  tauto

theorem Jg_map_sig (hk2 : 2 ≤ k) {j : ℕ} (hjk : j < k) :
    (Jg k j).map (sig (by omega) j) = Jg k j := by
  have hk : 0 < k := by omega
  ext u v
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨a, b, h, rfl, rfl⟩
    exact (Jg_sig_adj hk2 hjk a b).mpr h
  · intro h
    refine ⟨sigF hk j u, sigF hk j v, ?_, sigF_sigF hk j u, sigF_sigF hk j v⟩
    rw [← Jg_sig_adj hk2 hjk, sigF_sigF, sigF_sigF]
    exact h

/-- **By σ.** The image under `σ : c_x ↦ c_{j-x}` of an edge of `J_i` is an edge of `J_i`. -/
theorem JJ_sig (hk2 : 2 ≤ k) {j : ℕ} (hjk : j < k) (i : ℕ) {x y : ℤ}
    (h : (JJ k j i).Adj (cv (by omega) x) (cv (by omega) y)) :
    (JJ k j i).Adj (cv (by omega) ((j : ℤ) - x)) (cv (by omega) ((j : ℤ) - y)) := by
  have hk : 0 < k := by omega
  have e := proc_map (sig hk j) (Jg k j) k i
  rw [Jg_map_sig hk2 hjk] at e
  rw [← sigF_cv hk j x, ← sigF_cv hk j y]
  change (proc k (Jg k j) i).Adj _ _
  rw [e, SimpleGraph.map_adj]
  exact ⟨_, _, h, rfl, rfl⟩

/-- An edge of `J_i` for which a certificate exists in `J_i` is an edge of `J_{i+1}`. -/
theorem JJ_succ {j i : ℕ} {a b : Fin k} (h : (step k (JJ k j i)).Adj a b) : (JJ k j (i + 1)).Adj a b := by
  rw [JJ, proc_succ]; exact h

theorem JJ_mono {j i : ℕ} {a b : Fin k} (h : (JJ k j i).Adj a b) : (JJ k j (i + 1)).Adj a b :=
  proc_mono k _ (Nat.le_succ i) h

end J

/-! ## Using certificates on `J_i` -/

section Use

variable {k : ℕ}

/-- A certificate (list of blocks) in `J_i` for the pair `c_x c_y`, with `x`, `y` given up to `± k`. -/
theorem JJ_blocks (hk2 : 2 ≤ k) {j i : ℕ} (b : Blk) (bs : List Blk) (lo : ℤ) (x y : ℤ)
    (hlen : ∀ c ∈ b :: bs, 1 ≤ c.len) (htot : btot (b :: bs) = k)
    (hwin : ∀ c ∈ b :: bs, lo ≤ c.lo ∧ c.hi < lo + k)
    (hdisj : (b :: bs).Pairwise Disj)
    (hjump : (b :: bs).IsChain (fun c c' => (JJ k j i).Adj (cv (by omega) c.last) (cv (by omega) c'.s)))
    (hx : x = b.s ∨ x + k = b.s ∨ x = b.s + k)
    (hy : y = blast (b :: bs) ∨ y + k = blast (b :: bs) ∨ y = blast (b :: bs) + k) :
    (JJ k j (i + 1)).Adj (cv (by omega) x) (cv (by omega) y) := by
  have hk : 0 < k := by omega
  have h := step_adj_blocks hk hk2 (JJ_cyc hk2 j i) b bs lo hlen htot hwin hdisj hjump
  have ex : cv hk x = cv hk b.s := by
    rcases hx with e | e | e
    · rw [e]
    · exact (cv_congr hk e.symm).symm
    · exact cv_congr hk e
  have ey : cv hk y = cv hk (blast (b :: bs)) := by
    rcases hy with e | e | e
    · rw [e]
    · exact (cv_congr hk e.symm).symm
    · exact cv_congr hk e
  rw [ex, ey]
  exact JJ_succ h

/-- `JJ_sig` with the images named. -/
theorem JJ_sig' (hk2 : 2 ≤ k) {j : ℕ} (hjk : j < k) (i : ℕ) {x y x' y' : ℤ}
    (h : (JJ k j i).Adj (cv (by omega) x) (cv (by omega) y)) (ex : x' = j - x) (ey : y' = j - y) :
    (JJ k j i).Adj (cv (by omega) x') (cv (by omega) y') := by
  rw [ex, ey]; exact JJ_sig hk2 hjk i h

end Use

/-- Discharges the side conditions of `JJ_blocks` (lengths, total, window, disjointness, ends). -/
macro "blk_tac" : tactic => `(tactic| (simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, btot, Disj, Blk.lo, Blk.hi,
  Blk.last, Blk.val, blast, Bool.false_eq_true, ↓reduceIte, and_true, true_and, IsEmpty.forall_iff,
  implies_true, true_or, or_true] <;> omega))

/-- Splits the jump condition of `JJ_blocks` into one goal per jump. -/
macro "jumps" : tactic => `(tactic| (simp only [List.isChain_cons_cons, List.isChain_singleton,
  and_true, Blk.last, Blk.val, Bool.false_eq_true, ↓reduceIte]; try constructorm* _ ∧ _))

end Cycbp
