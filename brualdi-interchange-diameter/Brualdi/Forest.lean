module

public import Brualdi.Rectangles

@[expose] public section

namespace BipartiteFeedback

open Finset

variable {C : Type} [Fintype C] [DecidableEq C]

omit [DecidableEq C] in
/-- A nonempty support would have a row with just one nonzero entry. -/
theorem forest_zero (G : C → C → Prop)
    (forest : ∀ t : Finset C, t.Nonempty →
      ∃ x ∈ t, ∀ y ∈ t, ∀ z ∈ t, G x y → G x z → y = z)
    (K : C → C → ℤ) (sym : ∀ x y, K x y = K y x)
    (supp : ∀ x y, K x y ≠ 0 → G x y) (row : ∀ x, ∑ y, K x y = 0) :
    ∀ x y, K x y = 0 := by
  classical
  let t := univ.filter fun x => ∃ y, K x y ≠ 0
  have active {x y : C} (h : K x y ≠ 0) : x ∈ t :=
    mem_filter.mpr ⟨mem_univ x, y, h⟩
  have neighbor {x y : C} (h : K x y ≠ 0) : y ∈ t :=
    active (x := y) (y := x) (by rwa [sym y x])
  intro a b
  by_contra hab
  obtain ⟨x, hx, leaf⟩ := forest t ⟨a, active hab⟩
  obtain ⟨y, hxy⟩ := (mem_filter.mp hx).2
  have single : ∑ z, K x z = K x y := by
    apply sum_eq_single_of_mem y (mem_univ y)
    intro z _ hzy
    by_contra hxz
    exact hzy (leaf z (neighbor hxz) y (neighbor hxy) (supp x z hxz) (supp x y hxy))
  exact hxy (single.symm.trans (row x))

omit [Fintype C] in
/-- Among three or more vertices, a leaf misses another vertex. -/
theorem forest_pair (G : C → C → Prop)
    (forest : ∀ t : Finset C, t.Nonempty →
      ∃ x ∈ t, ∀ y ∈ t, ∀ z ∈ t, G x y → G x z → y = z)
    (t : Finset C) (ht : 3 ≤ t.card) :
    ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬ G x y := by
  obtain ⟨x, hx, leaf⟩ := forest t (card_pos.mp (by omega))
  have hrest : 1 < (t.erase x).card := by
    rw [card_erase_of_mem hx]
    omega
  obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp hrest
  obtain ⟨hyx, hyt⟩ := mem_erase.mp hy
  obtain ⟨hzx, hzt⟩ := mem_erase.mp hz
  by_cases hxy : G x y
  · exact ⟨x, hx, z, hzt, hzx.symm, fun hxz => hyz (leaf y hyt z hzt hxy hxz)⟩
  · exact ⟨x, hx, y, hyt, hyx.symm, hxy⟩

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]

/-- Vanishing of all square-free sign moments implies vanishing of the total
weight at each individual sign profile. -/
theorem moments_profiles (s : R → ℤ) (B : R → C → ℤ)
    (sign : ∀ i x, B i x = 1 ∨ B i x = -1)
    (hz : ∀ t : Finset C, ∑ i, s i * (∏ x ∈ t, B i x) = 0)
    (p : C → ℤ) : ∑ i ∈ univ.filter (fun i => B i = p), s i = 0 := by
  let rows := fun u : Finset C => univ.filter (fun i => ∀ y ∈ u, B i y = p y)
  have vanish (u : Finset C) : ∀ t : Finset C,
      ∑ i ∈ rows u, s i * (∏ y ∈ t, B i y) = 0 := by
    induction u using Finset.induction_on with
    | empty => simpa [rows] using hz
    | @insert x u _ ih =>
      intro t
      let w := fun i => s i * (∏ y ∈ t, B i y)
      have h₀ : ∑ i ∈ rows u, w i = 0 := ih t
      have h₁ : ∑ i ∈ rows u, w i * B i x = 0 := by
        by_cases hx : x ∈ t
        · refine Eq.trans ?_ (ih (t.erase x))
          apply sum_congr rfl
          intro i _
          unfold w
          rw [← prod_erase_mul t (B i) hx]
          rcases sign i x with h | h <;> simp [h]
        · refine Eq.trans ?_ (ih (insert x t))
          apply sum_congr rfl
          intro i _
          unfold w
          rw [prod_insert hx]
          ring
      have e : rows (insert x u) = (rows u).filter (fun i => B i x = p x) := by
        ext i
        simp [rows, and_comm]
      rw [e]
      change ∑ i ∈ (rows u).filter (fun i => B i x = p x), w i = 0
      by_cases hp : p x = 1 ∨ p x = -1
      · suffices 2 * (∑ i ∈ (rows u).filter (fun i => B i x = p x), w i) = 0 by omega
        rw [sum_filter, Finset.mul_sum]
        calc
          _ = ∑ i ∈ rows u, (w i + p x * (w i * B i x)) := by
            apply sum_congr rfl
            intro i _
            rcases hp with h | h <;> rcases sign i x with k | k <;> simp [h, k] <;> ring
          _ = 0 := by rw [sum_add_distrib, ← Finset.mul_sum, h₀, h₁, mul_zero, add_zero]
      · apply sum_eq_zero
        intro i hi
        have e' : B i x = p x := (mem_filter.mp hi).2
        exact (hp (e' ▸ sign i x)).elim
  have all_rows : rows univ = univ.filter (fun i => B i = p) := by
    ext i
    simp [rows, funext_iff]
  rw [← all_rows]
  simpa using vanish univ ∅

/-- Both signs occur in all four combinations on these two columns. -/
def crosses (B : R → C → ℤ) (x y : C) : Prop :=
  ∀ u v : ℤ, (u = 1 ∨ u = -1) → (v = 1 ∨ v = -1) →
    ∃ i, B i x = u ∧ B i y = v

omit [Fintype C] [DecidableEq C] in
private lemma missing_moment (B : R → C → ℤ)
    (sign : ∀ i x, B i x = 1 ∨ B i x = -1) (x y : C) (h : ¬ crosses B x y)
    (w : R → ℤ) (hw : ∑ i, w i = 0)
    (hx : ∑ i, w i * B i x = 0) (hy : ∑ i, w i * B i y = 0) :
    ∑ i, w i * B i x * B i y = 0 := by
  unfold crosses at h
  push Not at h
  obtain ⟨u,v,hu,hv,miss⟩ := h
  have eq (i : R) : w i * B i x * B i y =
      -v * (w i * B i x) - u * (w i * B i y) - (u*v) * w i := by
    have z : B i x = -u ∨ B i y = -v := by
      have := miss i
      have := sign i x
      have := sign i y
      omega
    rcases z with z | z <;> rw [z] <;> ring
  simp_rw [eq]
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hx, hy, hw]
  ring

private lemma forest_moments (s : R → ℤ) (B : R → C → ℤ)
    (sign : ∀ i x, B i x = 1 ∨ B i x = -1)
    (total : ∑ i, s i = 0) (line : ∀ i, ∑ x, B i x = 0)
    (single : ∀ x, ∑ i, s i * B i x = 0)
    (forest : ∀ t : Finset C, t.Nonempty → ∃ x ∈ t, ∀ y ∈ t, ∀ z ∈ t,
      crosses B x y → crosses B x z → y = z)
    (t : Finset C) : ∑ i, s i * (∏ x ∈ t, B i x) = 0 := by
  let K := fun x y => ∑ i, s i * B i x * B i y
  have sym (x y : C) : K x y = K y x := by
    unfold K
    exact sum_congr rfl fun i _ => by ring
  have supp (x y : C) (hne : K x y ≠ 0) : crosses B x y := by
    by_contra h
    exact hne (missing_moment B sign x y h s total (single x) (single y))
  have row (x : C) : ∑ y, K x y = 0 := by
    unfold K
    rw [sum_comm]
    simp_rw [← mul_sum, line, mul_zero, sum_const_zero]
  have pair := forest_zero _ forest K sym supp row
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases ht : 3 ≤ t.card
    · obtain ⟨x,hx,y,hy,ne,h⟩ := forest_pair _ forest t ht
      have hy' := mem_erase.mpr ⟨ne.symm,hy⟩
      have hx' := mem_erase.mpr ⟨ne,hx⟩
      let u := (t.erase x).erase y
      let w := fun i => s i * (∏ z ∈ u, B i z)
      have hw : ∑ i, w i = 0 :=
        ih u (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx))
      have ex (i : R) : w i * B i x = s i * (∏ z ∈ t.erase y, B i z) := by
        unfold w u
        rw [erase_right_comm, mul_assoc, prod_erase_mul _ _ hx']
      have ey (i : R) : w i * B i y = s i * (∏ z ∈ t.erase x, B i z) := by
        unfold w u
        rw [mul_assoc, prod_erase_mul _ _ hy']
      have wx : ∑ i, w i * B i x = 0 := by
        simp_rw [ex]
        exact ih _ (erase_ssubset hy)
      have wy : ∑ i, w i * B i y = 0 := by
        simp_rw [ey]
        exact ih _ (erase_ssubset hx)
      have eq (i : R) : w i * B i x * B i y = s i * (∏ z ∈ t, B i z) := by
        rw [ex, mul_assoc, prod_erase_mul _ _ hy]
      simpa only [eq] using missing_moment B sign x y h w hw wx wy
    have hc : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 := by omega
    rcases hc with hc | hc | hc
    · simp [card_eq_zero.mp hc, total]
    · obtain ⟨x,rfl⟩ := card_eq_one.mp hc
      simpa using single x
    · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
      simpa [K,hxy,mul_assoc] using pair x y

/-- If the graph of pairs crossing relative to column a is a forest, every
normalized profile is balanced and there is an exact rectangle partition. -/
theorem forest_decomposition {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (A : R → C → ℤ)
    (sign : ∀ i x, A i x = 1 ∨ A i x = -1)
    (row : ∀ i, ∑ x, A i x = 0) (col : ∀ x, ∑ i, A i x = 0)
    (a : C)
    (forest : ∀ t : Finset C, t.Nonempty → ∃ x ∈ t, ∀ y ∈ t, ∀ z ∈ t,
      crosses (fun i j => A i a * A i j) x y →
      crosses (fun i j => A i a * A i j) x z → y = z) :
    (∀ p : C → ℤ, ∑ i ∈ univ.filter (fun i => (fun x => A i a * A i x) = p), A i a = 0) ∧
    A ∈ AddSubmonoid.closure (alternatingRects A) := by
  let s := fun i => A i a
  let B := fun i x => A i a * A i x
  have sb (i : R) (x : C) : B i x = 1 ∨ B i x = -1 := by
    unfold B
    rcases sign i a with h | h <;> rcases sign i x with k | k <;> simp [h,k]
  have line (i : R) : ∑ x, B i x = 0 := by
    simp [B, ← mul_sum, row]
  have single (x : C) : ∑ i, s i * B i x = 0 := by
    refine Eq.trans ?_ (col x)
    apply sum_congr rfl
    intro i _
    rcases sign i a with h | h <;> simp [s,B,h]
  have h := moments_profiles s B sb (forest_moments s B sb (col a) line single forest)
  exact ⟨h, profile_partition A sign row a h⟩

end BipartiteFeedback
