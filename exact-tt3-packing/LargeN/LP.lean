module

public import LargeN.FracDefs

@[expose] public section

/-!
# The linear program behind Section 3 (`LPStmt`)
-/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

/-- Finite Farkas lemma on a box, by separation of a compact and a closed convex set. -/
lemma lp_farkas {ι κ : Type} [Fintype ι] [Fintype κ] (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (b : κ → ℝ)
    (c : ι → ℝ) (hno : ¬ ∃ x ∈ Set.Icc 0 c, ∀ k, L x k ≤ b k) :
    ∃ l : κ → ℝ, (∀ k, 0 ≤ l k) ∧ ∀ x ∈ Set.Icc 0 c, 0 < ∑ k, l k * (L x k - b k) := by
  have hd : Disjoint (L '' Set.Icc 0 c) (Set.Iic b) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ h
    exact hno ⟨x, hx, fun k => h k⟩
  obtain ⟨f, u, v, h1, h2, h3⟩ := geometric_hahn_banach_compact_closed
    ((convex_Icc (0 : ι → ℝ) c).linear_image L)
    (isCompact_Icc.image L.continuous_of_finiteDimensional) (convex_Iic b) isClosed_Iic hd
  have ev : ∀ w : κ → ℝ, f w = ∑ k, w k * f (Pi.single k 1) := fun w => by
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp [map_sum]
  refine ⟨fun k => -f (Pi.single k 1), fun k => ?_, fun x hx => ?_⟩
  · by_contra hk
    have hk : 0 < f (Pi.single k 1) := by linarith
    have hb := h3 b (Set.mem_Iic.2 le_rfl)
    set t := (f b - v) / f (Pi.single k 1) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hk.le
    have := h3 (b - t • Pi.single k 1) (Set.mem_Iic.2 (sub_le_self _
      (smul_nonneg ht0 (Pi.single_nonneg.2 zero_le_one))))
    rw [map_sub, map_smul, smul_eq_mul, ht, div_mul_cancel₀ _ hk.ne'] at this
    linarith
  · have a1 := h1 _ ⟨x, hx, rfl⟩
    have a2 := h3 b (Set.mem_Iic.2 le_rfl)
    have : ∑ k, -f (Pi.single k 1) * (L x k - b k) = f b - f (L x) := by
      rw [ev b, ev (L x), ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    simp only [this]; linarith

variable {V : Type} [Fintype V]

lemma lp_load_symm (x : Finset V → ℝ) (u v : V) : load x u v = load x v u := by
  simp only [load, and_comm]

lemma lp_load_add (x y : Finset V → ℝ) (u v : V) :
    load (x + y) u v = load x u v + load y u v := by simp [load, sum_add_distrib]

lemma lp_load_smul (r : ℝ) (x : Finset V → ℝ) (u v : V) :
    load (r • x) u v = r * load x u v := by simp [load, mul_sum]

/-- Load and star conditions as one linear map. -/
def lpMap (G : V → V → Prop) : (Finset V → ℝ) →ₗ[ℝ] (V × V ⊕ V → ℝ) where
  toFun x := Sum.elim (fun p => if G p.1 p.2 then load x p.1 p.2 else 0)
    (fun v => -∑ u with G v u, load x v u)
  map_add' x y := by
    ext (p | v)
    · simp only [Sum.elim_inl, Pi.add_apply, lp_load_add]; split_ifs <;> simp
    · simp only [Sum.elim_inr, Pi.add_apply, lp_load_add, sum_add_distrib]; ring
  map_smul' r x := by
    ext (p | v)
    · simp [lp_load_smul]
    · simp [lp_load_smul, mul_sum]

/-- Sums over ordered pairs of `G` are invariant under the swap. -/
lemma lp_swap {G : V → V → Prop} (hG : ∀ x y, G x y → G y x) (F : V → V → ℝ) :
    ∑ p ∈ Gp G, F p.1 p.2 = ∑ p ∈ Gp G, F p.2 p.1 :=
  sum_nbij' Prod.swap Prod.swap (by simpa [Gp] using fun a b => hG a b)
    (by simpa [Gp] using fun a b => hG a b) (by simp) (by simp) (by simp)

/-- A symmetric sum over arcs is half the sum over ordered pairs. -/
lemma lp_arcs {adj G : V → V → Prop} (h : IsTour adj) (hG : ∀ x y, G x y → G y x)
    (hi : ∀ x, ¬ G x x) (F : V → V → ℝ) (hF : ∀ x y, F x y = F y x) :
    ∑ p ∈ Gp G, F p.1 p.2 = 2 * ∑ p ∈ arcsG adj G, F p.1 p.2 := by
  rw [← sum_filter_add_sum_filter_not (Gp G) (fun p => adj p.1 p.2), two_mul]
  congr 1
  · exact sum_congr (by ext p; simp [Gp, arcsG, and_comm]) fun _ _ => rfl
  · refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (by simp) (by simp) fun p _ => hF _ _
    · rintro ⟨x, y⟩ hp
      simp only [Gp, arcsG, mem_filter, mem_univ, true_and, Prod.swap] at hp ⊢
      exact ⟨h.of_not (fun e => hi y (e ▸ hp.1)) hp.2, hG _ _ hp.1⟩
    · rintro ⟨x, y⟩ hp
      simp only [Gp, arcsG, mem_filter, mem_univ, true_and, Prod.swap] at hp ⊢
      exact ⟨hG _ _ hp.2, h.asymm hp.1⟩

/-- Exchange of summation: pairs against triples. -/
lemma lp_exch {adj G : V → V → Prop} (hi : ∀ x, ¬ G x x) (z : V → V → ℝ) (x : Finset V → ℝ)
    (hx : ∀ T, x T ≠ 0 → T ∈ trG adj G) :
    ∑ p ∈ Gp G, z p.1 p.2 * load x p.1 p.2 = 2 * ∑ T ∈ trG adj G, x T * zT z T := by
  have e : ∀ p : V × V, z p.1 p.2 * load x p.1 p.2 =
      ∑ T ∈ trG adj G, if p.1 ∈ T ∧ p.2 ∈ T then x T * z p.1 p.2 else 0 := fun p => by
    rw [load, mul_sum, sum_filter]
    refine (sum_subset (subset_univ _) fun T _ hT => ?_).symm.trans
      (sum_congr rfl fun T _ => by simp only [mul_comm])
    rw [not_imp_comm.1 (hx T) hT]; simp
  rw [sum_congr rfl fun p _ => e p, sum_comm, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have : (Gp G).filter (fun p => p.1 ∈ T ∧ p.2 ∈ T) = T.offDiag := by
    ext ⟨u, v⟩
    simp only [Gp, mem_filter, mem_univ, true_and, mem_offDiag]
    constructor
    · rintro ⟨g, a, b⟩; exact ⟨a, b, fun e => hi v (e ▸ g)⟩
    · rintro ⟨a, b, n⟩; exact ⟨(mem_filter.1 hT).2.2 u a v b n, a, b⟩
  rw [← sum_filter, this, ← mul_sum, zT]; ring

/-- Sum over vertices and their stars. -/
lemma lp_star (G : V → V → Prop) (F : V → V → ℝ) :
    ∑ v, ∑ u with G v u, F v u = ∑ p ∈ Gp G, F p.1 p.2 := by
  simp only [Gp, sum_filter]
  rw [Fintype.sum_prod_type]

/-- 3.1, reduction. -/
theorem lp : LPStmt := by
  intro V _ adj G K B h hG hi hK hB hyp
  set c : Finset V → ℝ := fun T => if T ∈ trG adj G then 3 / K else 0 with hc
  have hK' : 0 < 3 / K := by positivity
  set b : V × V ⊕ V → ℝ := Sum.elim (fun _ => 1) (fun v => B - ∑ u with G v u, (1 : ℝ)) with hb
  by_cases hex : ∃ x ∈ Set.Icc 0 c, ∀ k, lpMap G x k ≤ b k
  · obtain ⟨x, ⟨h0, h1⟩, hx⟩ := hex
    refine ⟨x, fun T => ⟨h0 T, (h1 T).trans ?_⟩, fun T hT => ?_, fun u v g => ?_, fun v => ?_⟩
    · simp only [hc]; split_ifs <;> linarith
    · by_contra hn
      have := h1 T; simp only [hc, if_neg hn] at this
      exact hT (le_antisymm this (h0 T))
    · simpa [lpMap, hb, g] using hx (Sum.inl (u, v))
    · have := hx (Sum.inr v)
      simp only [lpMap, hb, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr] at this
      rw [sum_sub_distrib]; linarith
  exfalso
  obtain ⟨l, hl, hpos⟩ := lp_farkas _ b c hex
  set a : V → ℝ := fun v => l (Sum.inr v) with ha
  set y : V → V → ℝ := fun u v => l (Sum.inl (u, v)) with hy
  set z : V → V → ℝ := fun u v => a u + a v - (y u v + y v u) with hz
  have hzs : ∀ u v, z u v = z v u := fun u v => by simp only [hz]; ring
  have key := hyp a z (fun v => hl _) hzs fun u v _ => by
    have := hl (Sum.inl (u, v)); have := hl (Sum.inl (v, u)); simp only [hz, hy]; linarith
  set x : Finset V → ℝ := fun T => if T ∈ trG adj G ∧ 0 < zT z T then 3 / K else 0 with hx
  have hxt : ∀ T, x T ≠ 0 → T ∈ trG adj G := fun T hT => by
    by_contra hn; exact hT (if_neg fun q => hn q.1)
  have hp := hpos x ⟨fun T => by simp only [hx, Pi.zero_apply]; split_ifs <;> linarith,
    fun T => by
      simp only [hx, hc]; split_ifs with p q
      · exact le_rfl
      · exact absurd p.1 q
      · exact hK'.le
      · exact le_rfl⟩
  have e1 : ∑ T ∈ trG adj G, x T * zT z T = 3 / K * ∑ T ∈ trG adj G, max 0 (zT z T) := by
    rw [mul_sum]; refine sum_congr rfl fun T hT => ?_
    by_cases q : 0 < zT z T
    · simp [hx, hT, q, max_eq_right q.le]
    · simp [hx, q, max_eq_left (not_lt.1 q)]
  have e2 := lp_exch hi z x hxt
  have e3 := lp_arcs h hG hi z hzs
  -- the pair part
  have p1 : ∑ p : V × V, l (Sum.inl p) * (lpMap G x (Sum.inl p) - b (Sum.inl p)) ≤
      ∑ p ∈ Gp G, y p.1 p.2 * (load x p.1 p.2 - 1) := by
    rw [Gp, sum_filter]
    refine sum_le_sum fun p _ => ?_
    have := hl (Sum.inl p)
    by_cases g : G p.1 p.2
    · simp [lpMap, hb, g, hy]
    · simp [lpMap, hb, g, this]
  -- the star part
  have p2 : ∑ v : V, l (Sum.inr v) * (lpMap G x (Sum.inr v) - b (Sum.inr v)) =
      ∑ p ∈ Gp G, a p.1 * (1 - load x p.1 p.2) - B * ∑ v, a v := by
    rw [← lp_star G (fun u v => a u * (1 - load x u v)), mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    simp only [lpMap, hb, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr]
    rw [← mul_sum, sum_sub_distrib]; ring
  rw [Fintype.sum_sum_type, p2] at hp
  have s1 := lp_swap hG fun u v => a u * (1 - load x u v)
  have s2 := lp_swap hG fun u v => y u v * (load x u v - 1)
  have t : ∑ p ∈ Gp G, z p.1 p.2 - ∑ p ∈ Gp G, z p.1 p.2 * load x p.1 p.2 =
      ∑ p ∈ Gp G, a p.1 * (1 - load x p.1 p.2) + ∑ p ∈ Gp G, a p.2 * (1 - load x p.2 p.1) +
      (∑ p ∈ Gp G, y p.1 p.2 * (load x p.1 p.2 - 1) +
        ∑ p ∈ Gp G, y p.2 p.1 * (load x p.2 p.1 - 1)) := by
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [lp_load_symm x p.2 p.1]; simp only [hz]; ring
  linarith

end LargeN
