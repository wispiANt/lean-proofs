module

public import FixedProof.Compose.Local

@[expose] public section

/-! Exchange of one label between two rows with a smooth weight of all the scores. The labels at the positions `t i` are permuted, and the others are held fixed. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Comp
open Greedy Lev
variable {N M : ℕ} {ι : Type*} [Fintype ι]

/-- the positions `t i`: the class `X` lies in `P`, the class `Y` in `Q`, the rest in neither, and `κ` is constant on each class -/
structure Cls (p : ℝ) (t : Fin M ↪ Fin N) (X Y : Finset (Fin M)) (P Q : Finset (Fin N)) (κ : Fin N → ι → ℝ) (α β γ : ι → ℝ) (k : ι) : Prop where
  hp : 0 < p
  hM : 0 < M
  hd : Disjoint X Y
  hP : ∀ i, t i ∈ P ↔ i ∈ X
  hQ : ∀ i, t i ∈ Q ↔ i ∈ Y
  hα : ∀ i ∈ X, κ (t i) = α
  hβ : ∀ i ∈ Y, κ (t i) = β
  hγ : ∀ i, i ∉ X → i ∉ Y → κ (t i) = γ
  cX : p * M ≤ X.card
  cY : p * M ≤ Y.card
  cZ : (X.card : ℝ) + Y.card + p * M ≤ M
  n1 : ‖β - γ‖ ≤ 1
  k1 : (β - γ) k = 1
  k0 : (α - γ) k = 0

variable {p : ℝ} {t : Fin M ↪ Fin N} {X Y : Finset (Fin M)} {P Q : Finset (Fin N)} {κ : Fin N → ι → ℝ} {α β γ : ι → ℝ} {k : ι}
  {u v : Fin M} {H : (ι → ℝ) → ℝ} {C : ℝ} {d : Fin N → ℝ} {a : ℝ}

theorem rep_iff (hQ : ∀ i, t i ∈ Q ↔ i ∈ Y) (i : Fin M) : t i ∈ insert (t u) (Q.erase (t v)) ↔ i ∈ insert u (Y.erase v) := by
  simp only [mem_insert, mem_erase, hQ, t.injective.eq_iff, ne_eq]

theorem fil_rep : ((insert (t u) (Q.erase (t v))).filter fun q => q ∉ Set.range t) = Q.filter fun q => q ∉ Set.range t := by
  classical
  ext q
  simp only [mem_filter, mem_insert, mem_erase]
  constructor
  · rintro ⟨rfl | h, h'⟩
    · exact absurd ⟨u, rfl⟩ h'
    · exact ⟨h.2, h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨Or.inr ⟨fun e => h' ⟨v, e.symm⟩, h⟩, h'⟩

theorem sc_rep (c : Fin M → ℝ) (g : Equiv.Perm (Fin M)) (hu : u ∉ Y) (hv : v ∈ Y) :
    sc c (g • insert u (Y.erase v)) = sc c (g • Y) + (c (g u) - c (g v)) := by
  classical
  unfold sc
  rw [smul_eq, smul_eq, sum_image fun _ _ _ _ h => g.injective h, sum_image fun _ _ _ _ h => g.injective h,
    sum_insert (fun h => hu (mem_erase.mp h).2), ← add_sum_erase _ _ hv]
  ring

/-- the exchange -/
theorem core1 (h : Cls p t X Y P Q κ α β γ k) (hu : u ∈ X) (hv : v ∈ Y) (hH : Wt 3 H C) (x0 : ι → ℝ) (φ ψ : Finset (Fin N) → ℝ) :
    |avg N 0 fun π => φ (π • P) * ψ (π • Q) * H (xs x0 d κ π) -
        φ (π • P) * ψ (π • insert (t u) (Q.erase (t v))) * H (xs x0 d κ π + (d (π (t u)) - d (π (t v))) • (β - γ))| ≤
      1 / (p ^ 4 * M) * (C + C * Real.pi) * (√(avg N 0 fun π => φ (π • P) ^ 2) * √(avg N 0 fun π => ψ (π • Q) ^ 2)) := by
  classical
  have M0 : (0 : ℝ) < M := by exact_mod_cast h.hM
  have hp := h.hp
  have C0 := hH.C0
  have hu' : u ∉ Y := disjoint_left.mp h.hd hu
  refine cond t (F := fun π => φ (π • P) * ψ (π • Q) * H (xs x0 d κ π) -
        φ (π • P) * ψ (π • insert (t u) (Q.erase (t v))) * H (xs x0 d κ π + (d (π (t u)) - d (π (t v))) • (β - γ)))
    (A := fun π => φ (π • P)) (B := fun π => ψ (π • Q)) (by positivity) fun π => ?_
  set c : Fin M → ℝ := fun i => d (π (t i)) with hc
  set x1 := x0 + ∑ q with q ∉ Set.range t, d (π q) • κ q + (∑ i, d (π (t i))) • γ with hx1
  have hi : X ∩ insert u (Y.erase v) = {u} := by
    ext i; simp only [mem_inter, mem_insert, mem_erase, mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => h2.elim id fun h2 => absurd h2.2 (disjoint_left.mp h.hd h1), fun e => by subst e; exact ⟨hu, Or.inl rfl⟩⟩
  have hcard : (insert u (Y.erase v)).card = Y.card := by
    rw [card_insert_of_notMem fun h => hu' (mem_erase.mp h).2, card_erase_of_mem hv]
    have := card_pos.mpr ⟨v, hv⟩; omega
  have := exch1 (N := M) (c := c) hp h.hM hi h.hd hcard h.cX h.cY h.cZ (hH.ker (n := 1) x1 (α - γ) (β - γ) h.n1 h.k1 h.k0)
    (fun S => φ ((P.filter fun q => q ∉ Set.range t).image π ∪ S.image fun i => π (t i)))
    (fun S => ψ ((Q.filter fun q => q ∉ Set.range t).image π ∪ S.image fun i => π (t i)))
  rw [(int_bump _ _).2] at this
  have eP := fun g => lif_smul t g π h.hP
  have eQ := fun g => lif_smul t g π h.hQ
  have eR := fun g => lif_smul t g π (rep_iff (u := u) (v := v) h.hQ)
  simp only [fil_rep] at eR
  have ex := fun g => xs_lif t g π x0 d h.hd h.hα h.hβ h.hγ
  simp only [eP, eQ, eR, ex, Equiv.Perm.mul_apply, lif_app]
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
  congr 1; congr 1; funext g
  rw [sc_rep c g hu' hv]
  congr 3
  simp only [hx1, hc]
  module

/-- the label that is exchanged, as a factor -/
theorem core2 (h : Cls p t X Y P Q κ α β γ k) (hu : u ∈ X) (hv : v ∈ Y) (hH : Wt 2 H C) (ha : ∀ z, |d z| ≤ a) (x0 : ι → ℝ) (φ ψ : Finset (Fin N) → ℝ) :
    |avg N 0 fun π => φ (π • P) * ψ (π • insert (t u) (Q.erase (t v))) * d (π (t u)) * H (xs x0 d κ π + (d (π (t u)) - d (π (t v))) • (β - γ))| ≤
      2 * (C + C * Real.pi) * (√(avg N 0 fun π => φ (π • P) ^ 2) *
        √(avg N 0 fun π => (ψ (π • Q) * (2 * a / (p ^ 2 * √M) + 1 / (p * M) * |sc d (π • X.map t)|)) ^ 2)) := by
  classical
  have M0 : (0 : ℝ) < M := by exact_mod_cast h.hM
  have hp := h.hp
  have C0 := hH.C0
  have a0 : 0 ≤ a := (abs_nonneg _).trans (ha (t u))
  have hu' : u ∉ Y := disjoint_left.mp h.hd hu
  refine cond t (F := fun π => φ (π • P) * ψ (π • insert (t u) (Q.erase (t v))) * d (π (t u)) * H (xs x0 d κ π + (d (π (t u)) - d (π (t v))) • (β - γ)))
    (A := fun π => φ (π • P)) (B := fun π => ψ (π • Q) * (2 * a / (p ^ 2 * √M) + 1 / (p * M) * |sc d (π • X.map t)|)) (by positivity) fun π => ?_
  set c : Fin M → ℝ := fun i => d (π (t i)) with hc
  set x1 := x0 + ∑ q with q ∉ Set.range t, d (π q) • κ q + (∑ i, d (π (t i))) • γ with hx1
  have hi : X ∩ insert u (Y.erase v) = {u} := by
    ext i; simp only [mem_inter, mem_insert, mem_erase, mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => h2.elim id fun h2 => absurd h2.2 (disjoint_left.mp h.hd h1), fun e => by subst e; exact ⟨hu, Or.inl rfl⟩⟩
  have hcard : (insert u (Y.erase v)).card = Y.card := by
    rw [card_insert_of_notMem fun h => hu' (mem_erase.mp h).2, card_erase_of_mem hv]
    have := card_pos.mpr ⟨v, hv⟩; omega
  have := exch2 (N := M) (c := c) (a := a) hp h.hM hi h.hd hcard h.cX h.cY h.cZ (fun _ => ha _) (hH.ker (n := 0) x1 (α - γ) (β - γ) h.n1 h.k1 h.k0)
    (fun S => φ ((P.filter fun q => q ∉ Set.range t).image π ∪ S.image fun i => π (t i)))
    (fun S => ψ ((Q.filter fun q => q ∉ Set.range t).image π ∪ S.image fun i => π (t i)))
  rw [(int_bump _ _).2] at this
  have eP := fun g => lif_smul t g π h.hP
  have eQ := fun g => lif_smul t g π h.hQ
  have eR := fun g => lif_smul t g π (rep_iff (u := u) (v := v) h.hQ)
  have eX : ∀ g : Equiv.Perm (Fin M), sc d ((π * lif t g) • X.map t) = sc c (g • X) := fun g => by
    unfold sc
    rw [smul_eq, smul_eq, sum_image fun _ _ _ _ h => (π * lif t g).injective h, sum_image fun _ _ _ _ h => g.injective h, sum_map]
    exact sum_congr rfl fun i _ => by rw [Equiv.Perm.mul_apply, lif_app]
  simp only [fil_rep] at eR
  have ex := fun g => xs_lif t g π x0 d h.hd h.hα h.hβ h.hγ
  simp only [eP, eQ, eR, eX, ex, Equiv.Perm.mul_apply, lif_app]
  set F := fun g : Equiv.Perm (Fin M) => ψ ((Q.filter fun q => q ∉ Set.range t).image π ∪ (g • Y).image fun i => π (t i)) with hF
  set k1 := 2 * a / (p ^ 2 * √M) with hk1
  set k2 := 1 / (p * M) with hk2
  have k10 : 0 ≤ k1 := by positivity
  have k20 : 0 ≤ k2 := by positivity
  have b1 : k1 * √(avg M 0 fun g => F g ^ 2) ≤ √(avg M 0 fun g => (F g * (k1 + k2 * |sc c (g • X)|)) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (avg_nonneg fun _ _ => sq_nonneg _), ← avg_mul]
    refine avg_mono fun g _ => ?_
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ k10 (le_add_of_nonneg_right (by positivity)) 2) (sq_nonneg _)
  have b2 : k2 * √(avg M 0 fun g => F g ^ 2 * sc c (g • X) ^ 2) ≤ √(avg M 0 fun g => (F g * (k1 + k2 * |sc c (g • X)|)) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (avg_nonneg fun _ _ => by positivity), ← avg_mul]
    refine avg_mono fun g _ => ?_
    rw [mul_pow, mul_left_comm, ← sq_abs (sc c _), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left k10) 2) (sq_nonneg _)
  refine le_trans (le_of_eq ?_) (this.trans ?_)
  · congr 1; congr 1; funext g
    rw [sc_rep c g hu' hv]
    congr 2
    simp only [hx1, hc]
    module
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add b1 b2) (Real.sqrt_nonneg _)) (by positivity)).trans (le_of_eq ?_)
    ring

end Last.Comp
