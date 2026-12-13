module

public import SarvateZhang.Cyclic
public import SarvateZhang.ConsLocal
public import SarvateZhang.Skolem

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

open scoped BigOperators

/-!
For even `s ≥ 6` and every `n ≡ 5 (mod 6)` from the base `n0(s) = s+1, s+3, s+5`
(`s ≡ 4, 2, 0 mod 6`) on, this construction gives a local fill with no new pairs. Its index is
`2` for `s ≡ 4 (mod 6)` and `6` otherwise; the residue-four construction also covers `s = 4`.
The fills are assembled by `SarvateZhang.emptyLayer_fin`.

Old blocks on `ZMod n`, `n = n0 + 6j`, `T = (n-1)/2` classes:
* `s ≡ 4`: two copies of the Skolem difference triples of order `j`;
* `s ≡ 2`: four copies of order `j` and two of order `j+1`;
* `s ≡ 0`: four copies of order `j+1` and two of order `j`.
Every class has weight at most `k`; the missing weight (`k s / 2` class copies in all) goes
through the new points, `k/2` copies per new point. The generic difference family requires
`4*j+5 ≤ (n−1)/2`, which can fail (for example at `s=6, n=17`). Skolem difference triples fit
inside `[1,3r+1]`, so the construction covers every stated order without transfer.
-/

private theorem isTripleSystem_finsetSum' {I V : Type*} (S : Finset I) (B : I → Blocks V)
    (hB : ∀ i ∈ S, IsTripleSystem (B i)) : IsTripleSystem (∑ i ∈ S, B i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [IsTripleSystem]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hB i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hB j (Finset.mem_insert_of_mem hj))

section SkolemClasses

/-- `a` gives `r` Skolem difference triples `(d, r + a d, r + a d + d)` with distinct entries in
`[1, 3r+1]` (the conclusion of `skolem_difference_triples`). -/
def IsSkolemTriples (r : ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ d i, 1 ≤ d → d ≤ r → i < 3 → 1 ≤ skolemTri r a d i ∧ skolemTri r a d i ≤ 3 * r + 1) ∧
  (∀ d e i j, 1 ≤ d → d ≤ r → 1 ≤ e → e ≤ r → i < 3 → j < 3 →
    skolemTri r a d i = skolemTri r a e j → d = e ∧ i = j)

theorem exists_skolemTriples (r : ℕ) : ∃ a, IsSkolemTriples r a := by
  obtain ⟨a, -, h2, h3⟩ := skolem_difference_triples r
  exact ⟨a, h2, h3⟩

/-- The `3r` classes used by the Skolem triples. -/
def skolemClasses (r : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  ((Finset.Icc 1 r) ×ˢ Finset.range 3).image fun p => skolemTri r a p.1 p.2

theorem skolemTri_injOn {r : ℕ} {a : ℕ → ℕ} (ha : IsSkolemTriples r a) :
    Set.InjOn (fun p : ℕ × ℕ => skolemTri r a p.1 p.2)
      ((Finset.Icc 1 r) ×ˢ Finset.range 3 : Finset (ℕ × ℕ)) := by
  intro p hp q hq h
  have hp' := Finset.mem_product.1 (Finset.mem_coe.1 hp)
  have hq' := Finset.mem_product.1 (Finset.mem_coe.1 hq)
  have hp1 := Finset.mem_Icc.1 hp'.1
  have hq1 := Finset.mem_Icc.1 hq'.1
  obtain ⟨h1, h2⟩ := ha.2 p.1 q.1 p.2 q.2 hp1.1 hp1.2 hq1.1 hq1.2
    (Finset.mem_range.1 hp'.2) (Finset.mem_range.1 hq'.2) h
  exact Prod.ext h1 h2

theorem card_skolemClasses {r : ℕ} {a : ℕ → ℕ} (ha : IsSkolemTriples r a) :
    (skolemClasses r a).card = 3 * r := by
  rw [skolemClasses, Finset.card_image_of_injOn (skolemTri_injOn ha), Finset.card_product,
    Nat.card_Icc, Finset.card_range]
  omega

theorem skolemClasses_subset {r T : ℕ} {a : ℕ → ℕ} (ha : IsSkolemTriples r a)
    (hr : 3 * r + 1 ≤ T) : skolemClasses r a ⊆ Finset.Icc 1 T := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
  have hp' := Finset.mem_product.1 hp
  have hp1 := Finset.mem_Icc.1 hp'.1
  have hb := ha.1 p.1 p.2 hp1.1 hp1.2 (Finset.mem_range.1 hp'.2)
  rw [Finset.mem_Icc]
  omega

variable {n : ℕ} [NeZero n]

/-- The developments of `0, d, d + (r + a d)` over `ZMod n`, `1 ≤ d ≤ r`. -/
def skolemBlocks (n r : ℕ) [NeZero n] (a : ℕ → ℕ) : Blocks (ZMod n) :=
  ∑ d ∈ Finset.Icc 1 r, devTriple (d : ZMod n) ((r + a d : ℕ) : ZMod n)

private theorem skolem_facts {r : ℕ} {a : ℕ → ℕ} (ha : IsSkolemTriples r a)
    (hr : 3 * r + 1 < n) {d : ℕ} (hd : d ∈ Finset.Icc 1 r) :
    (d : ZMod n) ≠ 0 ∧ ((r + a d : ℕ) : ZMod n) ≠ 0 ∧
      (d : ZMod n) + ((r + a d : ℕ) : ZMod n) = ((r + a d + d : ℕ) : ZMod n) ∧
      ((r + a d + d : ℕ) : ZMod n) ≠ 0 := by
  have hd' := Finset.mem_Icc.1 hd
  have b0 := ha.1 d 0 hd'.1 hd'.2 (by norm_num)
  have b1 := ha.1 d 1 hd'.1 hd'.2 (by norm_num)
  have b2 := ha.1 d 2 hd'.1 hd'.2 (by norm_num)
  rw [skolemTri_zero] at b0
  rw [skolemTri_one] at b1
  rw [skolemTri_two] at b2
  refine ⟨zmod_natCast_ne_zero (by omega) (by omega), zmod_natCast_ne_zero (by omega) (by omega),
    by push_cast; ring, zmod_natCast_ne_zero (by omega) (by omega)⟩

theorem isTripleSystem_skolemBlocks {r : ℕ} {a : ℕ → ℕ} (ha : IsSkolemTriples r a)
    (hr : 3 * r + 1 < n) : IsTripleSystem (skolemBlocks n r a) := by
  apply isTripleSystem_finsetSum'
  intro d hd
  obtain ⟨h0, h1, h2, h3⟩ := skolem_facts (n := n) ha hr hd
  exact isTripleSystem_devTriple h0 h1 (by rw [h2]; exact h3)

/-- The Skolem developments cover each class in `skolemClasses r a` exactly once. -/
theorem pairMultiplicity_skolemBlocks {r : ℕ} {a : ℕ → ℕ} (ha : IsSkolemTriples r a)
    (hr : 3 * r + 1 < n) {x y : ZMod n} (hxy : x ≠ y) :
    pairMultiplicity (skolemBlocks n r a) x y =
      ∑ e ∈ skolemClasses r a, diffCount (e : ZMod n) x y := by
  rw [skolemBlocks, pairMultiplicity_sum, skolemClasses, Finset.sum_image (skolemTri_injOn ha),
    Finset.sum_product]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨h0, h1, h2, h3⟩ := skolem_facts (n := n) ha hr hd
  rw [pairMultiplicity_devTriple h0 h1 (by rw [h2]; exact h3) hxy, h2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, skolemTri_zero,
    skolemTri_one, skolemTri_two]

theorem skolemBlocks_classes {r : ℕ} {a : ℕ → ℕ} (ha : IsSkolemTriples r a)
    (hr : 3 * r + 1 ≤ (n-1)/2) {x y : ZMod n} (hxy : x ≠ y) :
    pairMultiplicity (skolemBlocks n r a) x y = ∑ d ∈ Finset.Icc 1 ((n-1)/2),
      (if d ∈ skolemClasses r a then 1 else 0) * diffCount (d : ZMod n) x y := by
  rw [pairMultiplicity_skolemBlocks ha (by omega) hxy]
  exact sum_indicator_classes _ _ (skolemClasses_subset ha hr) _

end SkolemClasses

section Copies

/-- Any class deficits `g` summing to `s * h` can be sent through the new points `Fin s`,
`h` copies per new point: copy `(u, t)` goes through `u` and carries class `c (u, t)`. -/
theorem exists_copyAssign (T s h : ℕ) (g : ℕ → ℕ) (hsum : ∑ d ∈ Finset.Icc 1 T, g d = s * h) :
    ∃ c : Fin s × Fin h → ℕ, (∀ i, c i ∈ Finset.Icc 1 T) ∧
      ∀ d ∈ Finset.Icc 1 T, (Finset.univ.filter fun i => c i = d).card = g d := by
  classical
  let S : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 T) ×ˢ Finset.range (s * h + 1)).filter fun p => p.2 < g p.1
  have hle : ∀ d ∈ Finset.Icc 1 T, g d ≤ s * h := fun d hd =>
    hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hd
  have hfib : ∀ d ∈ Finset.Icc 1 T, (S.filter fun p => p.1 = d).card = g d := by
    intro d hd
    rw [← Finset.card_range (g d)]
    refine Finset.card_nbij' (fun p => p.2) (fun t => (d, t)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, S] at hp
      simp only [Finset.mem_coe, Finset.mem_range]
      rw [← hp.2]
      exact hp.1.2
    · intro t ht
      have ht' : t < g d := Finset.mem_range.1 (Finset.mem_coe.1 ht)
      have := hle d hd
      simp only [Finset.mem_coe, Finset.mem_filter, S, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨hd, by omega⟩, ht'⟩, trivial⟩
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, S] at hp
      exact Prod.ext hp.2.symm rfl
    · intro t _
      rfl
  have hS : S.card = s * h := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.Icc 1 T)
      (fun p hp => (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1),
      Finset.sum_congr rfl hfib]
    exact hsum
  let e : Fin s × Fin h ≃ S := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, hS])
  refine ⟨fun i => (e i).val.1, fun i => (Finset.mem_product.1 (Finset.mem_filter.1 (e i).2).1).1,
    fun d hd => ?_⟩
  rw [← hfib d hd]
  refine Finset.card_bij' (fun i _ => (e i).val)
    (fun p hp => e.symm ⟨p, (Finset.mem_filter.1 hp).1⟩) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.2 ⟨(e i).2, (Finset.mem_filter.1 hi).2⟩
  · intro p hp
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simp only [Equiv.apply_symm_apply]
    exact (Finset.mem_filter.1 hp).2
  · intro i _
    simp
  · intro p _
    simp

theorem card_fst_fiber (s h : ℕ) (u : Fin s) :
    (Finset.univ.filter fun i : Fin s × Fin h => i.1 = u).card = h := by
  suffices H : (Finset.univ.filter fun i : Fin s × Fin h => i.1 = u).card =
      (Finset.univ : Finset (Fin h)).card by
    rw [H, Finset.card_univ, Fintype.card_fin]
  refine Finset.card_nbij' (fun i => i.2) (fun t => (u, t)) ?_ ?_ ?_ ?_
  · intro i _
    simp
  · intro t _
    simp
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Prod.ext hi.symm rfl
  · intro t _
    rfl

end Copies

section Assembly

/-- Class weight of `c₁` copies of the Skolem classes `E₁` and `c₂` copies of `E₂`. -/
def pairWeight (c₁ c₂ : ℕ) (E₁ E₂ : Finset ℕ) (d : ℕ) : ℕ :=
  c₁ * (if d ∈ E₁ then 1 else 0) + c₂ * (if d ∈ E₂ then 1 else 0)

private theorem sum_indicator_card {T : ℕ} {E : Finset ℕ} (hE : E ⊆ Finset.Icc 1 T) :
    ∑ d ∈ Finset.Icc 1 T, (if d ∈ E then 1 else 0) = E.card := by
  rw [Finset.card_eq_sum_ones, sum_indicator_classes E _ hE]
  simp only [mul_one]

/-- Empty layer from two Skolem families: `c₁` copies of order `r₁` and `c₂` of order `r₂`
on `ZMod n` (n odd), with `c₁ + c₂ ≤ 2h`, and the class count matching `s` new points with `h`
copies each. -/
theorem emptyLayer_skolemPair {n s h c₁ c₂ r₁ r₂ : ℕ} (hn : n % 2 = 1)
    (hr₁ : 3 * r₁ + 1 ≤ (n-1)/2) (hr₂ : 3 * r₂ + 1 ≤ (n-1)/2) (hc : c₁ + c₂ ≤ 2 * h)
    (hcount : 3 * (c₁ * r₁ + c₂ * r₂) + s * h = 2 * h * ((n-1)/2)) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill (2 * h) (fun _ _ => 0) B := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨a₁, ha₁⟩ := exists_skolemTriples r₁
  obtain ⟨a₂, ha₂⟩ := exists_skolemTriples r₂
  have hs₁ := skolemClasses_subset ha₁ hr₁
  have hs₂ := skolemClasses_subset ha₂ hr₂
  have hf : ∀ d, pairWeight c₁ c₂ (skolemClasses r₁ a₁) (skolemClasses r₂ a₂) d ≤ 2 * h := by
    intro d
    unfold pairWeight
    split_ifs <;> omega
  have hsumf : ∑ d ∈ Finset.Icc 1 ((n-1)/2),
      pairWeight c₁ c₂ (skolemClasses r₁ a₁) (skolemClasses r₂ a₂) d =
        c₁ * (3 * r₁) + c₂ * (3 * r₂) := by
    unfold pairWeight
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_indicator_card hs₁,
      sum_indicator_card hs₂, card_skolemClasses ha₁, card_skolemClasses ha₂]
  have hsumg : ∑ d ∈ Finset.Icc 1 ((n-1)/2),
      (2 * h - pairWeight c₁ c₂ (skolemClasses r₁ a₁) (skolemClasses r₂ a₂) d) = s * h := by
    have h1 : ∑ d ∈ Finset.Icc 1 ((n-1)/2),
        ((2 * h - pairWeight c₁ c₂ (skolemClasses r₁ a₁) (skolemClasses r₂ a₂) d) +
          pairWeight c₁ c₂ (skolemClasses r₁ a₁) (skolemClasses r₂ a₂) d) =
        ∑ d ∈ Finset.Icc 1 ((n-1)/2), 2 * h :=
      Finset.sum_congr rfl fun d _ => Nat.sub_add_cancel (hf d)
    rw [Finset.sum_add_distrib, hsumf, Finset.sum_const, Nat.card_Icc, smul_eq_mul] at h1
    have h2 : c₁ * (3 * r₁) + c₂ * (3 * r₂) = 3 * (c₁ * r₁ + c₂ * r₂) := by ring
    have h3 : ((n-1)/2 + 1 - 1) * (2 * h) = 2 * h * ((n-1)/2) := by
      rw [Nat.add_sub_cancel, Nat.mul_comm]
    rw [h2, h3, ← hcount, Nat.add_comm (3 * _) (s * h)] at h1
    exact Nat.add_right_cancel h1
  obtain ⟨cc, hcmem, hcfib⟩ := exists_copyAssign ((n-1)/2) s h _ hsumg
  obtain ⟨B, hB, hBc⟩ := emptyLayer_fin (k := 2 * h) hn
    ((isTripleSystem_skolemBlocks ha₁ (by omega)).nsmul c₁ |>.add
      ((isTripleSystem_skolemBlocks ha₂ (by omega)).nsmul c₂))
    (pairWeight c₁ c₂ (skolemClasses r₁ a₁) (skolemClasses r₂ a₂))
    (fun x y hxy => by
      rw [pairMultiplicity_add, pairMultiplicity_nsmul, pairMultiplicity_nsmul,
        skolemBlocks_classes ha₁ hr₁ hxy, skolemBlocks_classes ha₂ hr₂ hxy, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold pairWeight
      ring)
    (Prod.fst : Fin s × Fin h → Fin s) cc hcmem
    (fun d hd => by
      rw [hcfib d hd]
      have := hf d
      omega)
    (fun u => by rw [card_fst_fiber])
  exact ⟨B, hB, fun x y hxy => by rw [hBc x y hxy]; cases x <;> cases y <;> rfl⟩

end Assembly

section Residues

/-- `s ≡ 4 (mod 6)`: index two, every `n ≡ 5 (mod 6)` with `n ≥ s + 1`
(generalises `SarvateZhang.noNewFour`, which is `s = 4`). -/
theorem emptyLayer_four {n s : ℕ} (hs : s % 6 = 4) (hn : n % 6 = 5) (hn0 : s + 1 ≤ n) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill 2 (fun _ _ => 0) B :=
  emptyLayer_skolemPair (h := 1) (c₁ := 2) (c₂ := 0) (r₁ := (n - s - 1)/6) (r₂ := 0)
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- `s ≡ 2 (mod 6)`, `s ≥ 8`: index six, every `n ≡ 5 (mod 6)` with `n ≥ s + 3`. -/
theorem emptyLayer_two {n s : ℕ} (hs : s % 6 = 2) (hs8 : 8 ≤ s) (hn : n % 6 = 5)
    (hn0 : s + 3 ≤ n) : ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill 6 (fun _ _ => 0) B :=
  emptyLayer_skolemPair (h := 3) (c₁ := 4) (c₂ := 2) (r₁ := (n - s - 3)/6)
    (r₂ := (n - s - 3)/6 + 1) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- `s ≡ 0 (mod 6)`, `s ≥ 6`: index six, every `n ≡ 5 (mod 6)` with `n ≥ s + 5`. -/
theorem emptyLayer_zero {n s : ℕ} (hs : s % 6 = 0) (hs6 : 6 ≤ s) (hn : n % 6 = 5)
    (hn0 : s + 5 ≤ n) : ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill 6 (fun _ _ => 0) B :=
  emptyLayer_skolemPair (h := 3) (c₁ := 4) (c₂ := 2) (r₁ := (n - s - 5)/6 + 1)
    (r₂ := (n - s - 5)/6) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The base `n₀(s)`: `s+1`, `s+3`, or `s+5` for `s ≡ 4, 2, 0 (mod 6)`, respectively. -/
def emptyBase (s : ℕ) : ℕ := if s % 6 = 4 then s + 1 else if s % 6 = 2 then s + 3 else s + 5

/-- The empty-layer index: `2` for `s ≡ 4 (mod 6)`, `6` otherwise. -/
def emptyIndex (s : ℕ) : ℕ := if s % 6 = 4 then 2 else 6

/-- For even `s≥6` and `n≡5 (mod 6)` at or above the base order, construct a local fill with no
new pairs, of index `k = 2` (`s ≡ 4`) or `6` (`s ≡ 0, 2`). The residue-four construction also
covers `s=4`. -/
theorem emptyLayer {n s : ℕ} (hs : s % 2 = 0) (hs6 : 6 ≤ s) (hn : n % 6 = 5)
    (hn0 : emptyBase s ≤ n) :
    ∃ B : Blocks (Fin n ⊕ Fin s), IsLocalFill (emptyIndex s) (fun _ _ => 0) B := by
  unfold emptyBase at hn0
  unfold emptyIndex
  by_cases h4 : s % 6 = 4
  · rw [if_pos h4] at hn0 ⊢
    exact emptyLayer_four h4 hn hn0
  · rw [if_neg h4] at hn0 ⊢
    by_cases h2 : s % 6 = 2
    · rw [if_pos h2] at hn0
      exact emptyLayer_two h2 (by omega) hn hn0
    · rw [if_neg h2] at hn0
      exact emptyLayer_zero (by omega) hs6 hn hn0

end Residues

end SarvateZhang

#print axioms SarvateZhang.exists_skolemTriples
#print axioms SarvateZhang.pairMultiplicity_skolemBlocks
#print axioms SarvateZhang.skolemBlocks_classes
#print axioms SarvateZhang.exists_copyAssign
#print axioms SarvateZhang.emptyLayer_skolemPair
#print axioms SarvateZhang.emptyLayer_four
#print axioms SarvateZhang.emptyLayer_two
#print axioms SarvateZhang.emptyLayer_zero
#print axioms SarvateZhang.emptyLayer
