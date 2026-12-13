module

public import Alspach.DeanV

@[expose] public section

/-!
# V Theorem 88 for circulants

`c5r`: for `n` even, `1 ≤ a, b`, `a ≠ b`, `2a, 2b < n` and `⟨{a, b, n/2}⟩_n` connected
(`gcd(a, b, n/2) = 1`), the 5-regular circulant `⟨{a, b, n/2}⟩_n` decomposes into two Hamilton
cycles and a perfect matching `F` (`IsPM F`, `F ⊆ ⟨{a, b, n/2}⟩_n`).

Proof as in V. If `⟨{a, b}⟩_n` is connected, `Alspach.bfm` and `F = ⟨{n/2}⟩_n`. Otherwise
`gcd(a, b, n) = 2`, `m = n/2` is odd and `⟨{a, b}⟩_n` is two copies of `⟨{a/2, b/2}⟩_m`: the even
vertices `f 0 c = 2c` and the odd vertices `f 1 c = 2c + m`; the `n/2`-edges are the rungs
`{f 0 c, f 1 c}`. Take `bfm`'s `{H₁, H₂}` on `⟨{a/2, b/2}⟩_m`, an edge `xy` of `H₁` and an edge
`x'y'` of `H₂` avoiding `x, y` (`avoid_edge`, needs `m ≥ 5`). Each `Hᵢ` becomes one ladder cycle:
its even copy forward, its odd copy backward, joined by the rungs at `x, y` (resp. `x', y'`). The
new matching is the image of the rungs under the vertex permutation
`τ = (f₀y f₁x)(f₀y' f₁x')`, so it is perfect for free (`IsPM.image`). Disjointness comes from
counting (`nodup_of_cover`): the two cycles and the matching cover the graph with `5m` edges.
-/

namespace Alspach
namespace C5R

open Finset DeanX2

section PM
variable {V : Type*} [DecidableEq V]

/-- `F` is a perfect matching of `K_V`: no loops, every vertex lies in exactly one edge. -/
def IsPM (F : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ F, ¬ e.IsDiag) ∧ ∀ v : V, ∃! e, e ∈ F ∧ v ∈ e

theorem IsPM.image {F : Finset (Sym2 V)} (hF : IsPM F) (τ : V ≃ V) :
    IsPM (F.image (Sym2.map τ)) := by
  refine ⟨fun e he => ?_, fun v => ?_⟩
  · obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    exact (Sym2.isDiag_map τ.injective).not.2 (hF.1 e' he')
  · obtain ⟨e, ⟨he, hv⟩, huniq⟩ := hF.2 (τ.symm v)
    refine ⟨Sym2.map τ e, ⟨Finset.mem_image_of_mem _ he, Sym2.mem_map.2 ⟨_, hv, by simp⟩⟩, ?_⟩
    rintro e' ⟨he', hv'⟩
    obtain ⟨e'', he'', rfl⟩ := Finset.mem_image.1 he'
    obtain ⟨w, hw, hwv⟩ := Sym2.mem_map.1 hv'
    have hw' : w = τ.symm v := by rw [← hwv, Equiv.symm_apply_apply]
    rw [hw'] at hw
    rw [huniq e'' ⟨he'', hw⟩]

/-- In a cycle with at least 5 vertices, some edge avoids two given vertices. -/
theorem avoid_edge {g : List V} (hg : g.Nodup) (h5 : 5 ≤ g.length) (p q : V) :
    ∃ e ∈ cycleEdges g, p ∉ e ∧ q ∉ e := by
  by_contra hcon
  push Not at hcon
  have one : ∀ v, ((Finset.range g.length).filter (fun i => g[i]? = some v)).card ≤ 1 := by
    intro v
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    exact (List.getElem?_inj hi.1 hg).1 (hi.2.trans hj.2.symm)
  have one' : ∀ v, ((Finset.range g.length).filter
      (fun i => g[(i + 1) % g.length]? = some v)).card ≤ 1 := by
    intro v
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have hc := (List.getElem?_inj (Nat.mod_lt (i + 1) (show g.length > 0 by omega)) hg).1
      (hi.2.trans hj.2.symm)
    exact succ_mod_inj hi.1 hj.1 hc
  have hA : ∀ i (hi : i < g.length) v, v = g[i] →
      i ∈ (Finset.range g.length).filter (fun i => g[i]? = some v) := by
    intro i hi v h
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, by rw [List.getElem?_eq_getElem hi, h]⟩
  have hB : ∀ i (hi : i < g.length) v, v = g[(i + 1) % g.length]'(Nat.mod_lt _ (by omega)) →
      i ∈ (Finset.range g.length).filter (fun i => g[(i + 1) % g.length]? = some v) := by
    intro i hi v h
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hi,
      by rw [List.getElem?_eq_getElem (Nat.mod_lt (i + 1) (show g.length > 0 by omega)), h]⟩
  have hsub : Finset.range g.length ⊆
      (((Finset.range g.length).filter (fun i => g[i]? = some p) ∪
        (Finset.range g.length).filter (fun i => g[i]? = some q)) ∪
      ((Finset.range g.length).filter (fun i => g[(i + 1) % g.length]? = some p) ∪
        (Finset.range g.length).filter (fun i => g[(i + 1) % g.length]? = some q))) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have he : s(g[i], g[(i + 1) % g.length]'(Nat.mod_lt _ (by omega))) ∈ cycleEdges g :=
      mem_cycleEdges.2 ⟨i, hi', rfl⟩
    by_cases hp : p ∈ s(g[i], g[(i + 1) % g.length]'(Nat.mod_lt _ (by omega)))
    · rcases Sym2.mem_iff.1 hp with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hA i hi' p h))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hB i hi' p h))
    · have hq := hcon _ he hp
      rcases Sym2.mem_iff.1 hq with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hA i hi' q h))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (hB i hi' q h))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  have u1 := Finset.card_union_le
    ((Finset.range g.length).filter (fun i => g[i]? = some p) ∪
        (Finset.range g.length).filter (fun i => g[i]? = some q))
    ((Finset.range g.length).filter (fun i => g[(i + 1) % g.length]? = some p) ∪
        (Finset.range g.length).filter (fun i => g[(i + 1) % g.length]? = some q))
  have u2 := Finset.card_union_le
    ((Finset.range g.length).filter (fun i => g[i]? = some p))
    ((Finset.range g.length).filter (fun i => g[i]? = some q))
  have u3 := Finset.card_union_le
    ((Finset.range g.length).filter (fun i => g[(i + 1) % g.length]? = some p))
    ((Finset.range g.length).filter (fun i => g[(i + 1) % g.length]? = some q))
  have := one p
  have := one q
  have := one' p
  have := one' q
  omega

end PM

section Half
variable {m : ℕ} [NeZero m]

theorem m_add_m : ((m : ℕ) : ZMod (m * 2)) + (m : ZMod (m * 2)) = 0 := by
  rw [← Nat.cast_add, show m + m = m * 2 by ring, ZMod.natCast_self]

theorem m_ne_zero : ((m : ℕ) : ZMod (m * 2)) ≠ 0 := by
  intro h
  have hm : m ≠ 0 := NeZero.ne m
  have := eq_of_natCast_eq (n := m * 2) (s := m) (t := 0) (by omega) (by omega)
    (by rw [h, Nat.cast_zero])
  omega

/-- The `n/2`-edges of `K_{2m}` form a perfect matching. -/
theorem isPM_half : IsPM (circulant (m * 2) {m}) := by
  refine ⟨fun e he => (mem_circulant.1 he).1, fun v =>
    ⟨s(v, v + (m : ZMod (m * 2))), ⟨?_, Sym2.mem_mk_left _ _⟩, ?_⟩⟩
  · rw [mk_mem_circulant]
    refine ⟨fun h => m_ne_zero (m := m) ?_, m, Finset.mem_singleton_self _, Or.inl rfl⟩
    linear_combination -h
  · rintro e ⟨he, hv⟩
    obtain ⟨-, x, s, hs, rfl⟩ := mem_circulant.1 he
    rw [Finset.mem_singleton] at hs
    rw [hs] at hv ⊢
    rcases Sym2.mem_iff.1 hv with h | h
    · rw [h]
    · rw [h, add_assoc, m_add_m, add_zero, Sym2.eq_swap]

/-- Vertex `c` of the even copy (`r = 0`) or of the odd copy (`r = 1`) of `ZMod m`. -/
def f (r : ℕ) (c : ZMod m) : ZMod (m * 2) := pt2 m 0 c + ((r * m : ℕ) : ZMod (m * 2))

theorem f_add (r : ℕ) (c : ZMod m) (s : ℕ) :
    f r (c + (s : ZMod m)) = f r c + ((s * 2 : ℕ) : ZMod (m * 2)) := by
  unfold f
  rw [pt2_add]
  ring

theorem f_inj (r : ℕ) : Function.Injective (f (m := m) r) := by
  intro c d h
  unfold f at h
  exact pt2_inj (m := m) (r := 0) (by norm_num) (add_right_cancel h)

theorem f1_eq (c : ZMod m) : f 1 c = f 0 c + (m : ZMod (m * 2)) := by
  unfold f
  simp

theorem f0_eq (c : ZMod m) : f 0 c = f 1 c + (m : ZMod (m * 2)) := by
  rw [f1_eq, add_assoc, m_add_m, add_zero]

variable (hm : m % 2 = 1)
include hm

theorem f0_ne_f1 (c d : ZMod m) : f 0 c ≠ f 1 d := by
  intro h
  unfold f pt2 at h
  have hc := ZMod.val_lt c
  have hd := ZMod.val_lt d
  rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.mod_eq_of_lt (by omega : 2 * c.val + 0 + 0 * m < m * 2)] at h
  rcases Nat.lt_or_ge (2 * d.val + 0 + 1 * m) (m * 2) with h2 | h2
  · rw [Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_sub_mod h2,
      Nat.mod_eq_of_lt (show 2 * d.val + 0 + 1 * m - m * 2 < m * 2 by omega)] at h
    omega

theorem split (z : ZMod (m * 2)) : ∃ c, z = f 0 c ∨ z = f 1 c := by
  have hz := ZMod.val_lt z
  rcases Nat.mod_two_eq_zero_or_one z.val with h | h
  · refine ⟨((z.val / 2 : ℕ) : ZMod m), Or.inl ?_⟩
    unfold f pt2
    rw [ZMod.val_natCast, Nat.add_zero, two_mod, zero_mul, Nat.cast_zero, add_zero,
      show 2 * (z.val / 2) = z.val by omega, ZMod.natCast_zmod_val]
  · refine ⟨(((z.val + m) / 2 : ℕ) : ZMod m), Or.inr ?_⟩
    unfold f pt2
    rw [ZMod.val_natCast, Nat.add_zero, two_mod, one_mul,
      show 2 * ((z.val + m) / 2) = z.val + m by omega, Nat.cast_add, ZMod.natCast_zmod_val,
      add_assoc, m_add_m, add_zero]

theorem rung_mem (c : ZMod m) : s(f 0 c, f 1 c) ∈ circulant (m * 2) {m} := by
  rw [mk_mem_circulant]
  exact ⟨f0_ne_f1 hm c c, m, Finset.mem_singleton_self _, Or.inl (f1_eq c)⟩

theorem half_cases {e : Sym2 (ZMod (m * 2))} (he : e ∈ circulant (m * 2) {m}) :
    ∃ c, e = s(f 0 c, f 1 c) := by
  obtain ⟨-, z, s, hs, rfl⟩ := mem_circulant.1 he
  rw [Finset.mem_singleton] at hs
  rw [hs]
  obtain ⟨c, hc | hc⟩ := split hm z
  · exact ⟨c, by rw [hc, f1_eq]⟩
  · exact ⟨c, by rw [hc, ← f0_eq, Sym2.eq_swap]⟩

omit hm in
theorem lift_mem2 {S : Finset ℕ} (r : ℕ) {e : Sym2 (ZMod m)} (he : e ∈ circulant m S) :
    Sym2.map (f r) e ∈ circulant (m * 2) (S.image (· * 2)) := by
  obtain ⟨hd, y, s, hs, rfl⟩ := mem_circulant.1 he
  rw [mem_circulant]
  refine ⟨(Sym2.isDiag_map (f_inj r)).not.2 hd, f r y, s * 2, Finset.mem_image_of_mem _ hs, ?_⟩
  rw [Sym2.map_mk, f_add]

theorem lift_cases {S : Finset ℕ} {e : Sym2 (ZMod (m * 2))}
    (he : e ∈ circulant (m * 2) (S.image (· * 2))) :
    ∃ r, (r = 0 ∨ r = 1) ∧ ∃ e' ∈ circulant m S, e = Sym2.map (f r) e' := by
  obtain ⟨hd, z, t, ht, rfl⟩ := mem_circulant.1 he
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨c, hc⟩ := split hm z
  have key : ∀ r, z = f r c → ∃ e' ∈ circulant m S,
      s(z, z + ((s * 2 : ℕ) : ZMod (m * 2))) = Sym2.map (f r) e' := by
    intro r hz
    have heq : s(z, z + ((s * 2 : ℕ) : ZMod (m * 2))) = Sym2.map (f r) s(c, c + (s : ZMod m)) := by
      rw [Sym2.map_mk, f_add, hz]
    refine ⟨s(c, c + (s : ZMod m)), mem_circulant.2 ⟨?_, c, s, hs, rfl⟩, heq⟩
    intro h0
    rw [heq] at hd
    exact hd ((Sym2.isDiag_map (f_inj r)).2 h0)
  rcases hc with hc | hc
  · exact ⟨0, Or.inl rfl, key 0 hc⟩
  · exact ⟨1, Or.inr rfl, key 1 hc⟩

theorem ladder_nodup' {h : List (ZMod m)} (hh : h.Nodup) :
    (h.map (f 0) ++ (h.map (f 1)).reverse).Nodup := by
  refine (hh.map (f_inj 0)).append (List.nodup_reverse.2 (hh.map (f_inj 1))) ?_
  intro a h1 h2
  rw [List.mem_reverse, List.mem_map] at h2
  rw [List.mem_map] at h1
  obtain ⟨c, -, rfl⟩ := h1
  obtain ⟨d, -, hd⟩ := h2
  exact f0_ne_f1 hm c d hd.symm

/-- The disconnected case: two copies of `⟨{a, b}⟩_m` (`m` odd), joined by two ladder switches. -/
theorem core {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) (ha2 : 2 * a < m)
    (hb2 : 2 * b < m) {H1 H2 : List (ZMod m)} (hH : IsDecomp (circulant m {a, b}) [H1, H2])
    (l1 : H1.length = m) (l2 : H2.length = m) :
    ∃ F : Finset (Sym2 (ZMod (m * 2))), ∃ G1 G2 : List (ZMod (m * 2)),
      F ⊆ circulant (m * 2) {a * 2, b * 2, m} ∧ IsPM F ∧
      IsDecomp (circulant (m * 2) {a * 2, b * 2, m} \ F) [G1, G2] ∧
      G1.length = m * 2 ∧ G2.length = m * 2 := by
  have m5 : 5 ≤ m := by omega
  have n1 : H1.Nodup := (hH.isCycle H1 (by simp)).1
  have n2 : H2.Nodup := (hH.isCycle H2 (by simp)).1
  have hsub0 : ∀ e, e ∈ cycleEdges H1 ∨ e ∈ cycleEdges H2 → e ∈ circulant m {a, b} := by
    intro e he
    apply hH.subset e
    rw [mem_edgesOf]
    rcases he with he | he
    · exact ⟨H1, by simp, he⟩
    · exact ⟨H2, by simp, he⟩
  have hcov0 : ∀ e ∈ circulant m {a, b}, e ∈ cycleEdges H1 ∨ e ∈ cycleEdges H2 := by
    intro e he
    obtain ⟨c, hc, hec⟩ := mem_edgesOf.1 (hH.cover e he)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · exact Or.inl hec
    · exact Or.inr hec
  -- the two chords
  obtain ⟨c1, hc1⟩ : ∃ c, c ∈ cycleEdges H1 := ⟨_, mem_cycleEdges.2 ⟨0, by omega, rfl⟩⟩
  obtain ⟨x, y, u, hn1, hl1, he1, hc1'⟩ := rotate_chord n1 (by omega) hc1
  obtain ⟨c2, hc2, hx2, hy2⟩ := avoid_edge n2 (by omega) x y
  obtain ⟨x', y', u', hn2, hl2, he2, hc2'⟩ := rotate_chord n2 (by omega) hc2
  rw [hc2'] at hx2 hy2
  have hyxC : s(y, x) ∈ circulant m {a, b} := hsub0 _ (Or.inl (by rw [← hc1']; exact hc1))
  have hyxC' : s(y', x') ∈ circulant m {a, b} := hsub0 _ (Or.inr (by rw [← hc2']; exact hc2))
  have hxy : x ≠ y := by
    intro h
    have := (List.nodup_cons.1 hn1).1
    rw [h] at this
    simp at this
  have hxy' : x' ≠ y' := by
    intro h
    have := (List.nodup_cons.1 hn2).1
    rw [h] at this
    simp at this
  have d1 : x ≠ y' := fun h => hx2 (Sym2.mem_iff.2 (Or.inl h))
  have d2 : x ≠ x' := fun h => hx2 (Sym2.mem_iff.2 (Or.inr h))
  have d3 : y ≠ y' := fun h => hy2 (Sym2.mem_iff.2 (Or.inl h))
  have d4 : y ≠ x' := fun h => hy2 (Sym2.mem_iff.2 (Or.inr h))
  -- injectivity and parity as simp facts
  have i0 : ∀ c d : ZMod m, f 0 c = f 0 d ↔ c = d := fun c d => (f_inj 0).eq_iff
  have i1 : ∀ c d : ZMod m, f 1 c = f 1 d ↔ c = d := fun c d => (f_inj 1).eq_iff
  have p01 : ∀ c d : ZMod m, f 0 c = f 1 d ↔ False :=
    fun c d => iff_false_intro (f0_ne_f1 hm c d)
  have p10 : ∀ c d : ZMod m, f 1 c = f 0 d ↔ False :=
    fun c d => iff_false_intro (fun h => f0_ne_f1 hm d c h.symm)
  -- the permutation
  obtain ⟨τ, hτ⟩ : ∃ τ : ZMod (m * 2) ≃ ZMod (m * 2),
      τ = (Equiv.swap (f 0 y') (f 1 x')).trans (Equiv.swap (f 0 y) (f 1 x)) := ⟨_, rfl⟩
  have tx0 : τ (f 0 x) = f 0 x := by
    rw [hτ]; simp [Equiv.swap_apply_def, i0, i1, p01, p10, hxy, d1, d2, d3, d4]
  have tx1 : τ (f 1 x) = f 0 y := by
    rw [hτ]; simp [Equiv.swap_apply_def, i0, i1, p01, p10, hxy, d1, d2, d3, d4]
  have ty0 : τ (f 0 y) = f 1 x := by
    rw [hτ]; simp [Equiv.swap_apply_def, i0, i1, p01, p10, hxy, d1, d2, d3, d4]
  have ty1 : τ (f 1 y) = f 1 y := by
    rw [hτ]; simp [Equiv.swap_apply_def, i0, i1, p01, p10, hxy, hxy.symm, d1, d2, d3, d4]
  have tx0' : τ (f 0 x') = f 0 x' := by
    rw [hτ]; simp [Equiv.swap_apply_def, i0, i1, p01, p10, hxy', d1.symm, d2.symm, d3.symm,
      d4.symm]
  have tx1' : τ (f 1 x') = f 0 y' := by
    rw [hτ]; simp [Equiv.swap_apply_def, i0, i1, p01, p10, hxy', d1, d2, d3, d4, d1.symm,
      d2.symm, d3.symm, d4.symm]
  have ty0' : τ (f 0 y') = f 1 x' := by
    rw [hτ]; simp [Equiv.swap_apply_def, i0, i1, p01, p10, hxy', d1, d2, d3, d4, d1.symm,
      d2.symm, d3.symm, d4.symm]
  have ty1' : τ (f 1 y') = f 1 y' := by
    rw [hτ]; simp [Equiv.swap_apply_def, i0, i1, p01, p10, hxy', hxy'.symm, d1.symm, d2.symm,
      d3.symm, d4.symm]
  have tfix : ∀ c, c ≠ x → c ≠ y → c ≠ x' → c ≠ y' →
      τ (f 0 c) = f 0 c ∧ τ (f 1 c) = f 1 c := by
    intro c cx cy cx' cy'
    rw [hτ]
    constructor <;> simp [Equiv.swap_apply_def, i0, i1, p01, p10, cx, cy, cx', cy']
  -- edge sets
  have himg : ({a, b} : Finset ℕ).image (· * 2) = {a * 2, b * 2} := by simp
  have liftC : ∀ r, ∀ e ∈ circulant m {a, b},
      Sym2.map (f r) e ∈ circulant (m * 2) {a * 2, b * 2} := by
    intro r e he
    have := lift_mem2 (S := {a, b}) r he
    rwa [himg] at this
  have hE : circulant (m * 2) {a * 2, b * 2, m} =
      circulant (m * 2) {a * 2, b * 2} ∪ circulant (m * 2) {m} := by
    rw [← circulant_union]
    congr 1
    ext t
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    tauto
  have hdisj : Disjoint (circulant (m * 2) {a * 2, b * 2}) (circulant (m * 2) {m}) := by
    apply disjoint_circulant
    · rw [Finset.disjoint_left]
      intro t ht ht'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht ht'
      omega
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      omega
    · intro t ht
      simp only [Finset.mem_singleton] at ht
      omega
  have peL1 : ∀ e ∈ pe (x :: (u ++ [y])), e ∈ circulant m {a, b} :=
    fun e he => hsub0 e (Or.inl ((he1 e).1 ((mem_cycleEdges_split x y u).2 (Or.inl he))))
  have peL2 : ∀ e ∈ pe (x' :: (u' ++ [y'])), e ∈ circulant m {a, b} :=
    fun e he => hsub0 e (Or.inr ((he2 e).1 ((mem_cycleEdges_split x' y' u').2 (Or.inl he))))
  -- the cycles and the matching
  obtain ⟨G1, hG1⟩ : ∃ G : List (ZMod (m * 2)),
      G = (x :: (u ++ [y])).map (f 0) ++ ((x :: (u ++ [y])).map (f 1)).reverse := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G : List (ZMod (m * 2)),
      G = (x' :: (u' ++ [y'])).map (f 0) ++ ((x' :: (u' ++ [y'])).map (f 1)).reverse :=
    ⟨_, rfl⟩
  have mG1 : ∀ e, e ∈ cycleEdges G1 ↔
      (∃ a ∈ pe (x :: (u ++ [y])), Sym2.map (f 0) a = e) ∨ e = s(f 0 y, f 1 y) ∨
      (∃ a ∈ pe (x :: (u ++ [y])), Sym2.map (f 1) a = e) ∨ e = s(f 1 x, f 0 x) := by
    intro e; rw [hG1]; exact mem_cycleEdges_ladder _ _ x y u
  have mG2 : ∀ e, e ∈ cycleEdges G2 ↔
      (∃ a ∈ pe (x' :: (u' ++ [y'])), Sym2.map (f 0) a = e) ∨ e = s(f 0 y', f 1 y') ∨
      (∃ a ∈ pe (x' :: (u' ++ [y'])), Sym2.map (f 1) a = e) ∨ e = s(f 1 x', f 0 x') := by
    intro e; rw [hG2]; exact mem_cycleEdges_ladder _ _ x' y' u'
  have lenG1 : G1.length = m * 2 := by
    rw [hG1]; simp only [List.length_append, List.length_map, List.length_reverse]
    rw [hl1, l1]; ring
  have lenG2 : G2.length = m * 2 := by
    rw [hG2]; simp only [List.length_append, List.length_map, List.length_reverse]
    rw [hl2, l2]; ring
  obtain ⟨F, hFdef⟩ : ∃ F : Finset (Sym2 (ZMod (m * 2))),
      F = (circulant (m * 2) {m}).image (Sym2.map τ) := ⟨_, rfl⟩
  have inF : ∀ c, Sym2.map τ s(f 0 c, f 1 c) ∈ F :=
    fun c => by rw [hFdef]; exact Finset.mem_image_of_mem _ (rung_mem hm c)
  -- every edge of the matching is an edge of the graph
  have hFsub : ∀ e ∈ F, e ∈ circulant (m * 2) {a * 2, b * 2, m} := by
    intro e he
    rw [hFdef] at he
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨c, rfl⟩ := half_cases hm hh
    rw [Sym2.map_mk, hE]
    by_cases cx : c = x
    · rw [cx, tx0, tx1]
      refine Finset.mem_union_left _ ?_
      have := liftC 0 _ hyxC
      rwa [Sym2.map_mk, Sym2.eq_swap] at this
    by_cases cy : c = y
    · rw [cy, ty0, ty1]
      refine Finset.mem_union_left _ ?_
      have := liftC 1 _ hyxC
      rwa [Sym2.map_mk, Sym2.eq_swap] at this
    by_cases cx' : c = x'
    · rw [cx', tx0', tx1']
      refine Finset.mem_union_left _ ?_
      have := liftC 0 _ hyxC'
      rwa [Sym2.map_mk, Sym2.eq_swap] at this
    by_cases cy' : c = y'
    · rw [cy', ty0', ty1']
      refine Finset.mem_union_left _ ?_
      have := liftC 1 _ hyxC'
      rwa [Sym2.map_mk, Sym2.eq_swap] at this
    obtain ⟨t0, t1⟩ := tfix c cx cy cx' cy'
    rw [t0, t1]
    exact Finset.mem_union_right _ (rung_mem hm c)
  -- every edge of the cycles is an edge of the graph
  have hGsub : ∀ e ∈ edgesOf [G1, G2], e ∈ circulant (m * 2) {a * 2, b * 2, m} := by
    intro e he
    rw [hE]
    obtain ⟨c, hc, hec⟩ := mem_edgesOf.1 he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · rcases (mG1 e).1 hec with ⟨a', ha', rfl⟩ | rfl | ⟨a', ha', rfl⟩ | rfl
      · exact Finset.mem_union_left _ (liftC 0 _ (peL1 a' ha'))
      · exact Finset.mem_union_right _ (rung_mem hm y)
      · exact Finset.mem_union_left _ (liftC 1 _ (peL1 a' ha'))
      · rw [Sym2.eq_swap]; exact Finset.mem_union_right _ (rung_mem hm x)
    · rcases (mG2 e).1 hec with ⟨a', ha', rfl⟩ | rfl | ⟨a', ha', rfl⟩ | rfl
      · exact Finset.mem_union_left _ (liftC 0 _ (peL2 a' ha'))
      · exact Finset.mem_union_right _ (rung_mem hm y')
      · exact Finset.mem_union_left _ (liftC 1 _ (peL2 a' ha'))
      · rw [Sym2.eq_swap]; exact Finset.mem_union_right _ (rung_mem hm x')
  have inG1 : ∀ e, e ∈ cycleEdges G1 → e ∈ edgesOf [G1, G2] :=
    fun e he => mem_edgesOf.2 ⟨G1, by simp, he⟩
  have inG2 : ∀ e, e ∈ cycleEdges G2 → e ∈ edgesOf [G1, G2] :=
    fun e he => mem_edgesOf.2 ⟨G2, by simp, he⟩
  -- the cycles and the matching cover the graph
  have hcov : ∀ e ∈ circulant (m * 2) {a * 2, b * 2, m}, e ∈ edgesOf [G1, G2] ∨ e ∈ F := by
    intro e he
    rw [hE, Finset.mem_union] at he
    rcases he with he | he
    · rw [← himg] at he
      obtain ⟨r, hr, e0, he0, rfl⟩ := lift_cases hm he
      rcases hcov0 e0 he0 with h | h
      · rcases (mem_cycleEdges_split x y u).1 ((he1 e0).2 h) with hp | rfl
        · left; apply inG1
          rcases hr with rfl | rfl
          · exact (mG1 _).2 (Or.inl ⟨e0, hp, rfl⟩)
          · exact (mG1 _).2 (Or.inr (Or.inr (Or.inl ⟨e0, hp, rfl⟩)))
        · right
          rw [Sym2.map_mk]
          rcases hr with rfl | rfl
          · have := inF x
            rwa [Sym2.map_mk, tx0, tx1, Sym2.eq_swap] at this
          · have := inF y
            rwa [Sym2.map_mk, ty0, ty1, Sym2.eq_swap] at this
      · rcases (mem_cycleEdges_split x' y' u').1 ((he2 e0).2 h) with hp | rfl
        · left; apply inG2
          rcases hr with rfl | rfl
          · exact (mG2 _).2 (Or.inl ⟨e0, hp, rfl⟩)
          · exact (mG2 _).2 (Or.inr (Or.inr (Or.inl ⟨e0, hp, rfl⟩)))
        · right
          rw [Sym2.map_mk]
          rcases hr with rfl | rfl
          · have := inF x'
            rwa [Sym2.map_mk, tx0', tx1', Sym2.eq_swap] at this
          · have := inF y'
            rwa [Sym2.map_mk, ty0', ty1', Sym2.eq_swap] at this
    · obtain ⟨c, rfl⟩ := half_cases hm he
      by_cases cx : c = x
      · left; apply inG1; rw [cx]
        exact (mG1 _).2 (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
      by_cases cy : c = y
      · left; apply inG1; rw [cy]
        exact (mG1 _).2 (Or.inr (Or.inl rfl))
      by_cases cx' : c = x'
      · left; apply inG2; rw [cx']
        exact (mG2 _).2 (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
      by_cases cy' : c = y'
      · left; apply inG2; rw [cy']
        exact (mG2 _).2 (Or.inr (Or.inl rfl))
      right
      have := inF c
      obtain ⟨t0, t1⟩ := tfix c cx cy cx' cy'
      rwa [Sym2.map_mk, t0, t1] at this
  -- counting
  have hcardE : (circulant (m * 2) {a * 2, b * 2, m}).card =
      (m * 2) * 2 + (circulant (m * 2) {m}).card := by
    rw [hE, Finset.card_union_of_disjoint hdisj, card_circulant]
    · rw [Finset.card_pair (show a * 2 ≠ b * 2 by omega)]
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      omega
  have hcardF : F.card ≤ (circulant (m * 2) {m}).card := by
    rw [hFdef]; exact Finset.card_image_le
  have hnd : (edgesOf [G1, G2] ++ F.toList).Nodup := by
    apply nodup_of_cover (E := circulant (m * 2) {a * 2, b * 2, m})
    · intro e he
      rcases List.mem_append.1 he with h | h
      · exact hGsub e h
      · exact hFsub e (Finset.mem_toList.1 h)
    · intro e he
      rcases hcov e he with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (Finset.mem_toList.2 h)
    · rw [List.length_append, length_edgesOf, Finset.length_toList, hcardE]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lenG1, lenG2]
      omega
  have hdj := List.disjoint_of_nodup_append hnd
  refine ⟨F, G1, G2, hFsub, by rw [hFdef]; exact isPM_half.image τ, ⟨⟨?_, hnd.of_append_left, ?_⟩, ?_⟩, lenG1, lenG2⟩
  · intro c hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · refine ⟨?_, by omega⟩
      rw [hG1]; exact ladder_nodup' hm hn1
    · refine ⟨?_, by omega⟩
      rw [hG2]; exact ladder_nodup' hm hn2
  · intro e he
    exact Finset.mem_sdiff.2 ⟨hGsub e he, fun hF => hdj he (Finset.mem_toList.2 hF)⟩
  · intro e he
    rw [Finset.mem_sdiff] at he
    rcases hcov e he.1 with h | h
    · exact h
    · exact absurd h he.2

end Half

/-- **V Theorem 88 for circulants.** For `n` even, `1 ≤ a, b`, `a ≠ b`, `2a, 2b < n`
and `gcd(a, b, n/2) = 1` (`⟨{a, b, n/2}⟩_n` connected), `⟨{a, b, n/2}⟩_n` is two Hamilton cycles
and a perfect matching. -/
theorem c5r {n a b : ℕ} [NeZero n] (hn : n % 2 = 0) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b)
    (ha2 : 2 * a < n) (hb2 : 2 * b < n) (hconn : Nat.gcd (Nat.gcd a b) (n / 2) = 1) :
    ∃ F : Finset (Sym2 (ZMod n)), ∃ H1 H2 : List (ZMod n),
      F ⊆ circulant n {a, b, n / 2} ∧ IsPM F ∧
      IsDecomp (circulant n {a, b, n / 2} \ F) [H1, H2] ∧ H1.length = n ∧ H2.length = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m * 2 := ⟨n / 2, by omega⟩
  rw [show m * 2 / 2 = m by omega] at hconn ⊢
  haveI : NeZero m := ⟨by omega⟩
  have hE : circulant (m * 2) {a, b, m} = circulant (m * 2) {a, b} ∪ circulant (m * 2) {m} := by
    rw [← circulant_union]
    congr 1
    ext t
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    tauto
  by_cases hg : Nat.gcd (Nat.gcd a b) (m * 2) = 1
  · obtain ⟨H1, H2, hH, l1, l2⟩ := bfm (n := m * 2) ha hb hab ha2 hb2 hg
    have hdisj : Disjoint (circulant (m * 2) {a, b}) (circulant (m * 2) {m}) := by
      apply disjoint_circulant
      · rw [Finset.disjoint_left]
        intro t ht ht'
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht ht'
        omega
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        omega
      · intro t ht
        simp only [Finset.mem_singleton] at ht
        omega
    have hsd : circulant (m * 2) {a, b, m} \ circulant (m * 2) {m} = circulant (m * 2) {a, b} := by
      rw [hE]
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd h h'
      · intro h
        exact ⟨Or.inl h, Finset.disjoint_left.1 hdisj h⟩
    refine ⟨circulant (m * 2) {m}, H1, H2, ?_, isPM_half, ?_, l1, l2⟩
    · rw [hE]; exact Finset.subset_union_right
    · rw [hsd]; exact hH
  · -- `gcd(a, b, 2m) = 2`: `a, b` even, `m` odd
    have hcop : Nat.Coprime (Nat.gcd (Nat.gcd a b) (m * 2)) m :=
      Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) hconn
    have h2 : Nat.gcd (Nat.gcd a b) (m * 2) ∣ 2 :=
      Nat.Coprime.dvd_of_dvd_mul_left hcop (Nat.gcd_dvd_right _ _)
    have hg2 : Nat.gcd (Nat.gcd a b) (m * 2) = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).1 h2 with h | h
      · exact absurd h hg
      · exact h
    have hga : 2 ∣ a := by
      have := (Nat.gcd_dvd_left (Nat.gcd a b) (m * 2)).trans (Nat.gcd_dvd_left a b)
      rwa [hg2] at this
    have hgb : 2 ∣ b := by
      have := (Nat.gcd_dvd_left (Nat.gcd a b) (m * 2)).trans (Nat.gcd_dvd_right a b)
      rwa [hg2] at this
    have hm : m % 2 = 1 := by
      by_contra hc
      have h2m : 2 ∣ m := by omega
      have := Nat.dvd_gcd (Nat.dvd_gcd hga hgb) h2m
      rw [hconn] at this
      omega
    obtain ⟨a', rfl⟩ := hga
    obtain ⟨b', rfl⟩ := hgb
    have hconn' : Nat.gcd (Nat.gcd a' b') m = 1 := by
      have h1 : Nat.gcd (Nat.gcd a' b') m ∣ Nat.gcd (Nat.gcd (2 * a') (2 * b')) m :=
        Nat.dvd_gcd (Nat.dvd_gcd
          ((Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans (dvd_mul_left a' 2)))
          ((Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left b' 2))))
          (Nat.gcd_dvd_right _ _)
      rw [hconn] at h1
      exact Nat.dvd_one.1 h1
    obtain ⟨H1, H2, hH, l1, l2⟩ :=
      bfm (n := m) (a := a') (b := b') (by omega) (by omega) (by omega) (by omega) (by omega)
        hconn'
    rw [show 2 * a' = a' * 2 by ring, show 2 * b' = b' * 2 by ring]
    exact core hm (by omega) (by omega) (by omega) (by omega) (by omega) hH l1 l2

end C5R
end Alspach
