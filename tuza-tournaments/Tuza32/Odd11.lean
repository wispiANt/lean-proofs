module

public import Tuza32.Margin10

@[expose] public section

/-!
# Tuza 32: Lemma Z, balanced branch, `n ≡ 11 (mod 12)`, `n ≥ 59`

Paper: Lemma Z (tuza32-w5-opus-redesign/RESULT.md; read tuza32-w6-sol-read/REVIEW.md), its balanced branch
from `n = 59` (tuza32-w11-opus-lower/RESULT.md §5; read tuza32-w12-sol-read/REVIEW.md), lean21/REPORT.md item 2.

`n = 12t + 23 = 2μ + 1`, `μ = 6t + 11`, `t ≥ 3`. Let `x` be a regular vertex (score `μ`). For a vertex `z ≠ x`
(reverse `T` so that `z → x`), `T - z` has order `12t + 22 ≡ 10 (mod 12)` and `x` has score `μ` there: `x` is a most
balanced vertex of `T - z` with `a = μ` odd, `κ = 2`. Run lean20's Lemma D (class 10, `κ = 2` states, certificate
`cert_pos_e1_k2`) on `T - z`, and add the triangles `{z, r, r'}` for the `2d = 6t + 6` dipole leave edges `{r, r'}`.
Their edges are used nowhere else. With `Z = ∅` every dipole leave edge has one label on each side, so each such
block is a uniform triple `{z, o, i}` (`o ∈ O`, `i ∈ I \ {z}`), transitive with probability `1 - c_z/(μ(μ-1))`,
where `c_z` counts the cyclic triples `{z, o, i}`. Averaging over `z ≠ x`: `∑ c_z ≤ 2c ≤ 2U`,
`U = C(n,3) - t_min(n) = (2μ+1)μ(μ+1)/6`. So some `z` has `6 c_z ≤ (2μ+1)(μ+1)`, and then the `6t+6` blocks add at
least `(μ+1)/2 = g(n) - g(n-1)` (this needs `μ³ - 29μ² + 47μ + 5 ≥ 0`, true for `μ ≥ 29`). The star leave edges are not
used (the paper's `S = μ - 5/2`; here `S = μ - 5` suffices for `t ≥ 3`).

Main result: `bal11`: for `t ≥ 3`, a design `FSpec (12t+22) B`, and a tournament on `12t+23` vertices with a vertex of
score `6t+11`, there is a packing of `g(12t+23) = 18t² + 66t + 61` transitive triangles.
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32.Odd11

open Tuza32 Tuza32.Spec Tuza32.Margin Tuza32.Designs Tuza32.Margin.C10

/-! ## 1. Deleting a vertex, and transferring type fractions -/

section Restrict

variable {M : ℕ}

/-- `T - z`, relabelled by `Fin M` through `z.succAbove`. -/
def resA (adj : Fin (M + 1) → Fin (M + 1) → Prop) (z : Fin (M + 1)) : Fin M → Fin M → Prop :=
  fun u v => adj (z.succAbove u) (z.succAbove v)

lemma resA_tour {adj : Fin (M + 1) → Fin (M + 1) → Prop} (z : Fin (M + 1)) (hT : IsTournament adj) :
    IsTournament (resA adj z) :=
  ⟨fun _ => hT.irrefl _, fun _ _ huv => hT.tour _ _ (fun h => huv (Fin.succAbove_right_injective h))⟩

/-- The embedding `z.succAbove`. -/
def eV (z : Fin (M + 1)) : Fin M ↪ Fin (M + 1) := ⟨z.succAbove, Fin.succAbove_right_injective⟩

lemma eV_apply (z : Fin (M + 1)) (u : Fin M) : eV z u = z.succAbove u := rfl

/-- The embedding `Fin.castSucc` (labels). -/
def cs (M : ℕ) : Fin M ↪ Fin (M + 1) := ⟨Fin.castSucc, Fin.castSucc_injective M⟩

lemma cs_val (u : Fin M) : (cs M u).val = u.val := rfl

end Restrict

/-- Transitive 3-sets are preserved by an embedding of the vertex set. -/
lemma map_mem_transSets {k n : ℕ} {adj : Fin n → Fin n → Prop} (f : Fin k ↪ Fin n) (U : Finset (Fin k)) :
    U.map f ∈ transSets adj ↔ U ∈ transSets (fun u v => adj (f u) (f v)) := by
  constructor
  · intro h
    obtain ⟨⟨a, b, c⟩, ht, he⟩ := mem_image.1 h
    have ht' := (mem_filter.1 ht).2
    have ha : a ∈ U.map f := by rw [← he]; simp [verts]
    have hb : b ∈ U.map f := by rw [← he]; simp [verts]
    have hc : c ∈ U.map f := by rw [← he]; simp [verts]
    obtain ⟨i, -, rfl⟩ := mem_map.1 ha
    obtain ⟨j, -, rfl⟩ := mem_map.1 hb
    obtain ⟨l, -, rfl⟩ := mem_map.1 hc
    refine mem_image.2 ⟨(i, j, l), mem_filter.2 ⟨mem_univ _, ht'⟩, ?_⟩
    apply map_injective f
    rw [map_verts]
    exact he
  · intro h
    obtain ⟨⟨a, b, c⟩, ht, rfl⟩ := mem_image.1 h
    rw [map_verts]
    exact mem_image.2 ⟨(f a, f b, f c), mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2⟩, rfl⟩

section Transfer

variable {M : ℕ}

/-- Filter counts of an embedded set under an extended class map. -/
lemma card_filter_map_some {α : Type*} [DecidableEq α] (e : Fin M ↪ Fin (M + 1)) (g : Fin (M + 1) → Option α)
    (f : Fin M → α) (hg : ∀ u, g (e u) = some (f u)) (S' : Finset (Fin M)) (k : Option α) :
    ((S'.map e).filter fun v => g v = k).card = (S'.filter fun u => some (f u) = k).card := by
  rw [filter_map, card_map]
  congr 1
  apply filter_congr
  intro u _
  simp [hg]

/-- Class sizes of an extended class map. -/
lemma card_univ_some {α : Type*} [DecidableEq α] (e : Fin M ↪ Fin (M + 1)) (w : Fin (M + 1)) (g : Fin (M + 1) → Option α)
    (f : Fin M → α) (hg : ∀ u, g (e u) = some (f u)) (hgw : g w = none)
    (hsurj : ∀ v, v ≠ w → ∃ u, e u = v) (k : α) :
    (univ.filter fun v => g v = some k).card = (univ.filter fun u => f u = k).card := by
  have : (univ.filter fun v => g v = some k) = (univ.filter fun u => f u = k).map e := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hv
      have hvw : v ≠ w := by rintro rfl; rw [hgw] at hv; exact absurd hv (by simp)
      obtain ⟨u, rfl⟩ := hsurj v hvw
      exact ⟨u, by rw [hg] at hv; exact Option.some_inj.1 hv, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      rw [hg, hu]
  rw [this, card_map]

lemma card_univ_none {α : Type*} [DecidableEq α] (e : Fin M ↪ Fin (M + 1)) (w : Fin (M + 1)) (g : Fin (M + 1) → Option α)
    (f : Fin M → α) (hg : ∀ u, g (e u) = some (f u)) (hgw : g w = none)
    (hsurj : ∀ v, v ≠ w → ∃ u, e u = v) :
    (univ.filter fun v => g v = none).card = 1 := by
  rw [card_eq_one]
  refine ⟨w, ?_⟩
  ext v
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro hv
    by_contra hvw
    obtain ⟨u, rfl⟩ := hsurj v hvw
    rw [hg] at hv
    exact absurd hv (by simp)
  · rintro rfl; exact hgw

/-- **Type fractions of blocks avoiding `z` are those of `T - z`.** -/
lemma typeFrac_res {adj : Fin (M + 1) → Fin (M + 1) → Prop} (z : Fin (M + 1))
    (eL : Fin M ↪ Fin (M + 1)) (colR labR : Fin M → Fin 3) (col4 lab4 : Fin (M + 1) → Option (Fin 3))
    (hc : ∀ u, col4 (z.succAbove u) = some (colR u)) (hcz : col4 z = none)
    (hl : ∀ u, lab4 (eL u) = some (labR u)) (b : Finset (Fin M)) :
    typeFrac adj col4 lab4 (b.map eL) = typeFrac (resA adj z) colR labR b := by
  have hc' : ∀ u, col4 (eV z u) = some (colR u) := hc
  have hlab := card_filter_map_some eL lab4 labR hl b
  have hcol := card_filter_map_some (eV z) col4 colR hc'
  have hTS : typeSets col4 lab4 (b.map eL) =
      (typeSets colR labR b).map ⟨fun S' => S'.map (eV z), map_injective (eV z)⟩ := by
    ext S
    constructor
    · intro hS
      have h : ∀ k, (S.filter fun v => col4 v = k).card = ((b.map eL).filter fun v => lab4 v = k).card :=
        (mem_filter.1 hS).2
      have hz : z ∉ S := by
        intro hzS
        have h0 := h none
        rw [hlab] at h0
        have e0 : (b.filter fun u => some (labR u) = none).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; intro u _; simp
        rw [e0, card_eq_zero, filter_eq_empty_iff] at h0
        exact h0 hzS hcz
      have hSS : (univ.filter fun u => eV z u ∈ S).map (eV z) = S := by
        ext v
        simp only [mem_map, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hv
          have hvz : v ≠ z := fun h => hz (h ▸ hv)
          obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hvz
          exact ⟨u, by rw [eV_apply, hu]; exact hv, by rw [eV_apply, hu]⟩
      refine mem_map.2 ⟨univ.filter fun u => eV z u ∈ S, mem_filter.2 ⟨mem_univ _, fun k => ?_⟩, hSS⟩
      have hk := h (some k)
      rw [hlab, ← hSS, hcol] at hk
      simpa only [Option.some.injEq] using hk
    · intro hS
      obtain ⟨S', hS', hSe⟩ := mem_map.1 hS
      rw [Function.Embedding.coeFn_mk] at hSe
      subst hSe
      have h' : ∀ k, (S'.filter fun u => colR u = k).card = (b.filter fun u => labR u = k).card :=
        (mem_filter.1 hS').2
      refine mem_filter.2 ⟨mem_univ _, fun k => ?_⟩
      rw [hcol, hlab]
      cases k with
      | none => simp
      | some k => simpa only [Option.some.injEq] using h' k
  have h1 : ((typeSets col4 lab4 (b.map eL)).filter (· ∈ transSets adj)).card =
      ((typeSets colR labR b).filter (· ∈ transSets (resA adj z))).card := by
    rw [hTS, filter_map, card_map]
    congr 1
    apply filter_congr
    intro S' _
    exact map_mem_transSets (eV z) S'
  have h2 : (typeSets col4 lab4 (b.map eL)).card = (typeSets colR labR b).card := by
    rw [hTS, card_map]
  unfold typeFrac
  rw [h1, h2]

end Transfer

/-! ## 2. Classes in `T` with `z` apart -/

section Col4

variable {n : ℕ}

/-- Class of a vertex relative to `x`, with `z` in a class of its own (`none`). -/
def col4 (adj : Fin n → Fin n → Prop) (x z : Fin n) (v : Fin n) : Option (Fin 3) :=
  if v = z then none else some (col adj x v)

lemma col4_none {adj : Fin n → Fin n → Prop} {x z v : Fin n} : col4 adj x z v = none ↔ v = z := by
  unfold col4; split_ifs with h <;> simp [h]

lemma col4_some {adj : Fin n → Fin n → Prop} {x z v : Fin n} {k : Fin 3} :
    col4 adj x z v = some k ↔ v ≠ z ∧ col adj x v = k := by
  unfold col4; split_ifs with h <;> simp [h]

lemma col_res {M : ℕ} {adj : Fin (M + 1) → Fin (M + 1) → Prop} {z x : Fin (M + 1)} {x' : Fin M}
    (hx : z.succAbove x' = x) (u : Fin M) : col (resA adj z) x' u = col adj x (z.succAbove u) := by
  subst hx
  unfold col resA
  simp only [Fin.succAbove_right_inj]

lemma col4_res {M : ℕ} {adj : Fin (M + 1) → Fin (M + 1) → Prop} {z x : Fin (M + 1)} {x' : Fin M}
    (hx : z.succAbove x' = x) (u : Fin M) :
    col4 adj x z (z.succAbove u) = some (col (resA adj z) x' u) := by
  unfold col4
  rw [if_neg (Fin.succAbove_ne z u), col_res hx]

/-- A 3-set through `z`, avoiding `x`, with one other vertex in `O` and one in `I`. -/
def qual (adj : Fin n → Fin n → Prop) (x z : Fin n) (S : Finset (Fin n)) : Prop :=
  z ∈ S ∧ x ∉ S ∧ (∃ a ∈ S, a ≠ z ∧ adj x a) ∧ (∃ b ∈ S, b ≠ z ∧ adj b x)

/-- `c_z`: the cyclic triples `{z, o, i}`. -/
def zcyc (adj : Fin n → Fin n → Prop) (x z : Fin n) : Finset (Finset (Fin n)) :=
  (cycSets adj).filter (qual adj x z)

lemma zcyc_rev {adj : Fin n → Fin n → Prop} (x z : Fin n) : zcyc (rev adj) x z = zcyc adj x z := by
  unfold zcyc
  rw [cycSets_rev]
  apply filter_congr
  intro S _
  unfold qual rev
  constructor
  · rintro ⟨h1, h2, ⟨a, ha, haz, ha'⟩, ⟨b, hb, hbz, hb'⟩⟩
    exact ⟨h1, h2, ⟨b, hb, hbz, hb'⟩, ⟨a, ha, haz, ha'⟩⟩
  · rintro ⟨h1, h2, ⟨a, ha, haz, ha'⟩, ⟨b, hb, hbz, hb'⟩⟩
    exact ⟨h1, h2, ⟨b, hb, hbz, hb'⟩, ⟨a, ha, haz, ha'⟩⟩

/-- At most two vertices `z` of a 3-set qualify. -/
lemma qual_le_two {adj : Fin n → Fin n → Prop} (hT : IsTournament adj) (x : Fin n) {S : Finset (Fin n)}
    (hS : S.card = 3) : (univ.filter fun z => qual adj x z S).card ≤ 2 := by
  by_contra hcon
  push_neg at hcon
  have hsub : (univ.filter fun z => qual adj x z S) ⊆ S := by
    intro z hz; exact (mem_filter.1 hz).2.1
  have heq : (univ.filter fun z => qual adj x z S) = S :=
    eq_of_subset_of_card_le hsub (by omega)
  have hall : ∀ z ∈ S, qual adj x z S := by
    intro z hz; rw [← heq] at hz; exact (mem_filter.1 hz).2
  obtain ⟨z, hz⟩ : S.Nonempty := card_pos.1 (by omega)
  obtain ⟨-, hxS, ⟨a, ha, haz, hxa⟩, ⟨b, hb, hbz, hbx⟩⟩ := hall z hz
  have hab : a ≠ b := by rintro rfl; exact hT.asymm hxa hbx
  have hS3 := eq_three_of hS hz ha hb (Ne.symm haz) (Ne.symm hbz) hab
  have hxz : x ≠ z := by rintro rfl; exact hxS hz
  by_cases hxz' : adj x z
  · obtain ⟨-, -, -, ⟨b', hb', hb'b, hb'x⟩⟩ := hall b hb
    rw [hS3] at hb'
    simp only [mem_insert, mem_singleton] at hb'
    rcases hb' with rfl | rfl | rfl
    · exact hT.asymm hxz' hb'x
    · exact hT.asymm hxa hb'x
    · exact hb'b rfl
  · have hzx : adj z x := (hT.tour z x (Ne.symm hxz)).2 hxz'
    obtain ⟨-, -, ⟨a', ha', ha'a, hxa'⟩, -⟩ := hall a ha
    rw [hS3] at ha'
    simp only [mem_insert, mem_singleton] at ha'
    rcases ha' with rfl | rfl | rfl
    · exact hT.asymm hzx hxa'
    · exact ha'a rfl
    · exact hT.asymm hbx hxa'

/-- `∑_z c_z ≤ 2c`. -/
theorem sum_zcyc {adj : Fin n → Fin n → Prop} (hT : IsTournament adj) (x : Fin n) :
    ∑ z, (zcyc adj x z).card ≤ 2 * (cycSets adj).card := by
  unfold zcyc
  simp only [card_filter]
  rw [sum_comm]
  calc ∑ S ∈ cycSets adj, ∑ z, (if qual adj x z S then 1 else 0)
      ≤ ∑ _S ∈ cycSets adj, 2 := by
        refine sum_le_sum fun S hS => ?_
        rw [← card_filter]
        exact qual_le_two hT x (mem_powersetCard.1 (mem_filter.1 hS).1).2
    _ = 2 * (cycSets adj).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- The 3-sets `{z, o, i}`: profile `(none, some 0, some 1, some 2) = (1, 0, 1, 1)` under `col4`. -/
def TZ (adj : Fin n → Fin n → Prop) (x z : Fin n) : Finset (Finset (Fin n)) :=
  univ.filter fun S => (S.filter fun v => col4 adj x z v = none).card = 1 ∧
    (S.filter fun v => col4 adj x z v = some 0).card = 0 ∧
    (S.filter fun v => col4 adj x z v = some 1).card = 1 ∧
    (S.filter fun v => col4 adj x z v = some 2).card = 1

/-- The transitive fraction of the type `{z, o, i}`. -/
def zfrac (adj : Fin n → Fin n → Prop) (x z : Fin n) : ℚ :=
  (((TZ adj x z).filter (· ∈ transSets adj)).card : ℚ) / (TZ adj x z).card

lemma typeFrac_Z {adj : Fin n → Fin n → Prop} (x z : Fin n) (L : Fin n → Option (Fin 3)) (B' : Finset (Fin n))
    (h0 : (B'.filter fun v => L v = none).card = 1) (h1 : (B'.filter fun v => L v = some 0).card = 0)
    (h2 : (B'.filter fun v => L v = some 1).card = 1) (h3 : (B'.filter fun v => L v = some 2).card = 1) :
    typeFrac adj (col4 adj x z) L B' = zfrac adj x z := by
  have : typeSets (col4 adj x z) L B' = TZ adj x z := by
    ext S
    constructor
    · intro hS
      have h : ∀ k, (S.filter fun v => col4 adj x z v = k).card = (B'.filter fun v => L v = k).card :=
        (mem_filter.1 hS).2
      exact mem_filter.2 ⟨mem_univ _, (h none).trans h0, (h (some 0)).trans h1, (h (some 1)).trans h2,
        (h (some 2)).trans h3⟩
    · intro hS
      obtain ⟨g0, g1, g2, g3⟩ := (mem_filter.1 hS).2
      refine mem_filter.2 ⟨mem_univ _, fun k => ?_⟩
      rcases k with _ | k
      · exact g0.trans h0.symm
      · fin_cases k
        · exact g1.trans h1.symm
        · exact g2.trans h2.symm
        · exact g3.trans h3.symm
  unfold typeFrac zfrac
  rw [this]

/-- Every non-transitive member of `TZ` is counted by `c_z`. -/
lemma TZ_cyc {adj : Fin n → Fin n → Prop} (hT : IsTournament adj) (x z : Fin n) (hxz : x ≠ z) :
    (TZ adj x z).filter (· ∉ transSets adj) ⊆ zcyc adj x z := by
  intro S hS
  obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
  obtain ⟨g0, g1, g2, g3⟩ := (mem_filter.1 hS1).2
  have hcard : S.card = 3 := by
    rw [card_eq_sum_card_fiberwise (f := col4 adj x z) (t := univ) (fun _ _ => mem_univ _),
      Fintype.sum_option, Fin.sum_univ_three]
    omega
  refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hcard⟩, hS2⟩, ?_⟩
  obtain ⟨w, hw⟩ := card_eq_one.1 g0
  have hwS : w ∈ S.filter fun v => col4 adj x z v = none := by rw [hw]; exact mem_singleton_self w
  obtain ⟨a, ha⟩ := card_eq_one.1 g2
  have haS : a ∈ S.filter fun v => col4 adj x z v = some 1 := by rw [ha]; exact mem_singleton_self a
  obtain ⟨b, hb⟩ := card_eq_one.1 g3
  have hbS : b ∈ S.filter fun v => col4 adj x z v = some 2 := by rw [hb]; exact mem_singleton_self b
  have hwz : w = z := col4_none.1 (mem_filter.1 hwS).2
  obtain ⟨haz, hac⟩ := col4_some.1 (mem_filter.1 haS).2
  obtain ⟨hbz, hbc⟩ := col4_some.1 (mem_filter.1 hbS).2
  refine ⟨hwz ▸ (mem_filter.1 hwS).1, ?_, ⟨a, (mem_filter.1 haS).1, haz, (col_eq_one hT).1 hac⟩,
    ⟨b, (mem_filter.1 hbS).1, hbz, (col_eq_two hT).1 hbc⟩⟩
  intro hxS
  have : x ∈ S.filter fun v => col4 adj x z v = some 0 :=
    mem_filter.2 ⟨hxS, col4_some.2 ⟨hxz, col_eq_zero.2 rfl⟩⟩
  rw [card_eq_zero.1 g1] at this
  simp at this

end Col4

/-! ## 3. The `z`-blocks -/

/-- The two leave edges of dipole `j`: `{11+4j, 12+4j}` (`s = false`) and `{10+4j, 13+4j}` (`s = true`). -/
def ra (j : ℕ) : Bool → ℕ
  | true => 10 + 4 * j
  | false => 11 + 4 * j
def rb (j : ℕ) : Bool → ℕ
  | true => 13 + 4 * j
  | false => 12 + 4 * j

lemma ra_lt_rb (j : ℕ) (s : Bool) : ra j s < rb j s := by cases s <;> simp only [ra, rb] <;> omega

variable {t : ℕ}

lemma rb_lt (j : Fin (3 * t + 3)) (s : Bool) : rb j s < 12 * t + 22 := by
  have := j.isLt; cases s <;> simp only [rb] <;> omega

lemma ra_ge (j : ℕ) (s : Bool) : 10 ≤ ra j s := by cases s <;> simp only [ra] <;> omega

/-- The block `{z, r, r'}` on labels (`z`'s label is the last one). -/
def ZB (t : ℕ) (j : Fin (3 * t + 3)) (s : Bool) : Finset (Fin (12 * t + 22 + 1)) :=
  {⟨12 * t + 22, by omega⟩, ⟨ra j s, by have := rb_lt j s; have := ra_lt_rb j s; omega⟩,
    ⟨rb j s, by have := rb_lt j s; omega⟩}

lemma mem_ZB {j : Fin (3 * t + 3)} {s : Bool} {v : Fin (12 * t + 22 + 1)} :
    v ∈ ZB t j s ↔ v.val = 12 * t + 22 ∨ v.val = ra j s ∨ v.val = rb j s := by
  simp only [ZB, mem_insert, mem_singleton, Fin.ext_iff, Fin.val_mk]

/-- A leave edge of a dipole is a leave edge of the layout. -/
lemma leave_rab (j : Fin (3 * t + 3)) (s : Bool) : leaveR (12 * t + 22) (ra j s) (rb j s) := by
  unfold leaveR
  right; right
  simp only [dipBase, nSpec_n]
  cases s
  · simp only [ra, rb]; exact ⟨by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · simp only [ra, rb]; exact ⟨by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩

lemma inter_mapZ (A : Finset (Fin (12 * t + 22))) (j : Fin (3 * t + 3)) (s : Bool)
    (hA : ∀ u ∈ A, ∀ w ∈ A, u.val = ra j s → w.val = rb j s → False) :
    ((A.map (cs _)) ∩ ZB t j s).card ≤ 1 := by
  rw [card_le_one]
  intro p hp q hq
  rw [mem_inter, mem_map, mem_ZB] at hp hq
  obtain ⟨⟨u, hu, rfl⟩, hp2⟩ := hp
  obtain ⟨⟨w, hw, rfl⟩, hq2⟩ := hq
  rw [cs_val] at hp2 hq2
  have hu' := u.isLt
  have hw' := w.isLt
  have hr := ra_lt_rb j s
  apply Fin.ext
  rw [cs_val, cs_val]
  rcases hp2 with h1 | h1 | h1 <;> rcases hq2 with h2 | h2 | h2 <;>
    first | omega | exact (hA u hu w hw h1 h2).elim | exact (hA w hw u hu h2 h1).elim

lemma inter_DZ {B : Finset (Finset (Fin (12 * t + 22)))} (hB : FSpec (12 * t + 22) B)
    {b : Finset (Fin (12 * t + 22))} (hb : b ∈ B) (j : Fin (3 * t + 3)) (s : Bool) :
    ((b.map (cs _)) ∩ ZB t j s).card ≤ 1 := by
  apply inter_mapZ
  intro u hu w hw h1 h2
  have hr := ra_lt_rb j s
  have hne : u ≠ w := by rintro rfl; omega
  have hR := (tri_of hB hb).2 u hu w hw hne
  rw [h1, h2, min_eq_left hr.le, max_eq_right hr.le] at hR
  exact hR.2.2.2.2 (leave_rab j s)

lemma inter_XZ (i : Fin (6 * t + 10)) (j : Fin (3 * t + 3)) (s : Bool) :
    (((Xb t i).map (cs _)) ∩ ZB t j s).card ≤ 1 := by
  apply inter_mapZ
  intro u hu w hw h1 h2
  rw [mem_Xb] at hu hw
  cases s <;> simp only [ra, rb] at h1 h2 <;> omega

lemma inter_ZZ (j j' : Fin (3 * t + 3)) (s s' : Bool) (hne : (j, s) ≠ (j', s')) :
    (ZB t j s ∩ ZB t j' s').card ≤ 1 := by
  have key : ∀ v : Fin (12 * t + 22 + 1), v ∈ ZB t j s → v ∈ ZB t j' s' → v.val = 12 * t + 22 := by
    intro v h1 h2
    rw [mem_ZB] at h1 h2
    by_cases hs : s = s'
    · subst hs
      have hj : j.val ≠ j'.val := fun h => hne (Prod.ext (Fin.ext h) rfl)
      cases s <;> simp only [ra, rb] at h1 h2 <;> omega
    · cases s <;> cases s' <;> simp only [ra, rb] at h1 h2 <;> first | exact absurd rfl hs | omega
  rw [card_le_one]
  intro p hp q hq
  rw [mem_inter] at hp hq
  exact Fin.ext ((key p hp.1 hp.2).trans (key q hq.1 hq.2).symm)

/-- With `Z = ∅`, the two labels of a dipole leave edge lie on opposite sides. -/
lemma side_ra (SO : Finset ℕ) (o : Fin (3 * t + 3) → Bool) (j : ℕ) (s : Bool) :
    side true SO (∅ : Finset (Fin (3 * t + 3))) o (ra j s) = (oN o j == false) := by
  have e : inZ (∅ : Finset (Fin (3 * t + 3))) j = false := by unfold inZ; split_ifs <;> simp
  cases s
  · show side true SO ∅ o (11 + 4 * j) = _
    rw [show 11 + 4 * j = 10 + 4 * j + 1 by ring, side_dip _ _ _ _ _ _ (by norm_num), e]
    simp
  · show side true SO ∅ o (10 + 4 * j) = _
    rw [show 10 + 4 * j = 10 + 4 * j + 0 by ring, side_dip _ _ _ _ _ _ (by norm_num), e]
    simp

lemma side_rb (SO : Finset ℕ) (o : Fin (3 * t + 3) → Bool) (j : ℕ) (s : Bool) :
    side true SO (∅ : Finset (Fin (3 * t + 3))) o (rb j s) = (oN o j == true) := by
  have e : inZ (∅ : Finset (Fin (3 * t + 3))) j = false := by unfold inZ; split_ifs <;> simp
  cases s
  · show side true SO ∅ o (12 + 4 * j) = _
    rw [show 12 + 4 * j = 10 + 4 * j + 2 by ring, side_dip _ _ _ _ _ _ (by norm_num), e]
    simp
  · show side true SO ∅ o (13 + 4 * j) = _
    rw [show 13 + 4 * j = 10 + 4 * j + 3 by ring, side_dip _ _ _ _ _ _ (by norm_num), e]
    simp

/-! ## 4. The `z` bound: `6t + 6` blocks add at least `3t + 6` -/

theorem zfrac_bound {adj : Fin (12 * t + 22 + 1) → Fin (12 * t + 22 + 1) → Prop} (hT : IsTournament adj)
    (x z : Fin (12 * t + 22 + 1)) (x' : Fin (12 * t + 22)) (hx' : z.succAbove x' = x) (hxz : x ≠ z)
    (hdegR : outdeg (resA adj z) x' = 6 * t + 11)
    (hcz : 6 * (zcyc adj x z).card ≤ (12 * t + 23) * (6 * t + 12)) (ht3 : 3 ≤ t) :
    (3 * t + 6 : ℚ) ≤ (6 * t + 6) * zfrac adj x z := by
  set adjR := resA adj z
  have hTR : IsTournament adjR := resA_tour z hT
  -- |TZ| ≥ μ(μ-1), from the 2-sets of `T - z` with one vertex on each side.
  have hTS : (TS adjR x' 1 1).card = (6 * t + 11) * (6 * t + 10) := by
    rw [card_TS, card_Oset x' hTR, hdegR]
    have h := card_O_add_I (adj := adjR) x'
    rw [card_Oset x' hTR, hdegR] at h
    rw [Nat.choose_one_right, Nat.choose_one_right]
    congr 1; omega
  have hmaps : Set.MapsTo (fun S' : Finset (Fin (12 * t + 22)) => insert z (S'.map (eV z)))
      (TS adjR x' 1 1 : Set (Finset (Fin (12 * t + 22)))) (TZ adj x z : Set (Finset (Fin (12 * t + 22 + 1)))) := by
    intro S' hS'
    rw [mem_coe] at hS' ⊢
    obtain ⟨g0, g1, g2⟩ := (mem_filter.1 hS').2
    have hzn : z ∉ S'.map (eV z) := by
      intro h; obtain ⟨u, -, hu⟩ := mem_map.1 h; exact Fin.succAbove_ne z u hu
    have hc' : ∀ u, col4 adj x z (eV z u) = some (col adjR x' u) := fun u => col4_res hx' u
    have hk : ∀ k : Option (Fin 3), ((insert z (S'.map (eV z))).filter fun v => col4 adj x z v = k).card =
        (if k = none then 1 else 0) + (S'.filter fun u => some (col adjR x' u) = k).card := by
      intro k
      rw [filter_insert]
      have hz4 : col4 adj x z z = none := col4_none.2 rfl
      rw [hz4]
      split_ifs with h1 h2 h2
      · subst h1
        rw [card_insert_of_notMem (fun h => hzn (mem_filter.1 h).1),
          card_filter_map_some (eV z) _ _ hc']
        omega
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rw [card_filter_map_some (eV z) _ _ hc']; omega
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_, ?_, ?_⟩
    · rw [hk]; simp
    · rw [hk]; simp only [reduceCtorEq, if_false, zero_add, Option.some.injEq]; exact g0
    · rw [hk]; simp only [reduceCtorEq, if_false, zero_add, Option.some.injEq]; exact g1
    · rw [hk]; simp only [reduceCtorEq, if_false, zero_add, Option.some.injEq]; exact g2
  have hinj : Set.InjOn (fun S' : Finset (Fin (12 * t + 22)) => insert z (S'.map (eV z)))
      (TS adjR x' 1 1 : Set (Finset (Fin (12 * t + 22)))) := by
    intro S1 _ S2 _ h
    have hzn : ∀ S' : Finset (Fin (12 * t + 22)), z ∉ S'.map (eV z) := by
      intro S' h; obtain ⟨u, -, hu⟩ := mem_map.1 h; exact Fin.succAbove_ne z u hu
    have h' := congrArg (fun S => S.erase z) h
    simp only [erase_insert (hzn S1), erase_insert (hzn S2)] at h'
    exact map_injective (eV z) h'
  have hTZ : (6 * t + 11) * (6 * t + 10) ≤ (TZ adj x z).card := by
    rw [← hTS]; exact card_le_card_of_injOn _ hmaps hinj
  -- non-transitive members of TZ are counted by c_z
  have hcyc : ((TZ adj x z).filter (· ∉ transSets adj)).card ≤ (zcyc adj x z).card :=
    card_le_card (TZ_cyc hT x z hxz)
  have hsplit := card_filter_add_card_filter_not (s := TZ adj x z) (fun S => S ∈ transSets adj)
  unfold zfrac
  set T0 := (TZ adj x z).card with hT0
  set T1 := ((TZ adj x z).filter (· ∈ transSets adj)).card
  set T2 := ((TZ adj x z).filter (· ∉ transSets adj)).card
  set c := (zcyc adj x z).card
  have hTq : ((6 * t + 11) * (6 * t + 10) : ℚ) ≤ T0 := by exact_mod_cast hTZ
  have hpos : (0 : ℚ) < T0 := by
    have : (0 : ℚ) < (6 * t + 11) * (6 * t + 10) := by positivity
    linarith
  have hsq : (T1 : ℚ) + T2 = T0 := by exact_mod_cast hsplit
  have hcq : (T2 : ℚ) ≤ c := by exact_mod_cast hcyc
  have hczq : 6 * (c : ℚ) ≤ (12 * t + 23) * (6 * t + 12) := by exact_mod_cast hcz
  have ht : (3 : ℚ) ≤ t := by exact_mod_cast ht3
  rw [mul_div_assoc', le_div_iff₀ hpos]
  have hT1 : (T1 : ℚ) = T0 - T2 := by linarith
  rw [hT1]
  have hs : (0 : ℚ) ≤ t - 3 := by linarith
  have hpoly : (6 * t + 6) * ((12 * t + 23) * (6 * t + 12)) ≤ 18 * t * ((6 * t + 11) * (6 * t + 10) : ℚ) := by
    nlinarith [mul_nonneg hs hs, mul_nonneg (mul_nonneg hs hs) hs]
  have h1 : 3 * (t : ℚ) * ((6 * t + 11) * (6 * t + 10)) ≤ 3 * t * T0 :=
    mul_le_mul_of_nonneg_left hTq (by positivity)
  have h2 : (6 * t + 6) * (T2 : ℚ) ≤ (6 * t + 6) * c := mul_le_mul_of_nonneg_left hcq (by positivity)
  have h3 : (6 * t + 6) * (6 * (c : ℚ)) ≤ (6 * t + 6) * ((12 * t + 23) * (6 * t + 12)) :=
    mul_le_mul_of_nonneg_left hczq (by positivity)
  nlinarith

/-! ## 5. Lemma D on `T - z` at `κ = 2` (lean20 `core10`, the LP step) -/

set_option maxHeartbeats 1000000 in
/-- For an anchor of score `6t + 11` in a tournament on `12t + 22` vertices, the `κ = 2` weights of
lean20 give `g(n-1) - 1 < m + ∑ W_i f_i`. -/
theorem lp11 {adj : Fin (12 * t + 22) → Fin (12 * t + 22) → Prop} (hT : IsTournament adj)
    (x : Fin (12 * t + 22)) (hdeg : outdeg adj x = 6 * t + 11) :
    gg (t : ℚ) - 1 < mm (t : ℚ) + ∑ i ∈ range 4, Wk2 (t : ℚ) i * ff adj x i := by
  set a := outdeg adj x with ha_def
  have ht0 : (0 : ℚ) ≤ t := Nat.cast_nonneg _
  have c2 : (univ.filter fun v => col adj x v = 2).card + a + 1 = 12 * t + 22 := by
    have h1 := card_O_add_I (adj := adj) x
    have h2 := card_Oset (adj := adj) x hT
    simp only [Oset, Iset] at h1 h2
    omega
  set b := (univ.filter fun v => col adj x v = 2).card with hb_def
  have ha_q : (a : ℚ) = aa (t : ℚ) 2 true := by
    rw [hdeg]; simp only [aa]; push_cast; ring
  have hb_q : (b : ℚ) = bb (t : ℚ) 2 true := by
    have e : (b : ℚ) + a + 1 = 12 * (t : ℚ) + 22 := by exact_mod_cast c2
    have : (b : ℚ) = 12 * (t : ℚ) + 21 - a := by linarith
    rw [this, ha_q]; simp only [aa, bb]; ring
  have ha3 : (3 : ℚ) ≤ a := by exact_mod_cast (show 3 ≤ a by omega)
  have hb3 : (3 : ℚ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
  have hOa : (Oset adj x).card = a := card_Oset (adj := adj) x hT
  have hIb : (Iset adj x).card = b := rfl
  have hNq : ∀ i ∈ range 4, ((TS adj x i (3 - i)).card : ℚ) = NN (t : ℚ) 2 true i := by
    intro i hi
    rw [card_TS (adj := adj) x i (3 - i), hOa, hIb]
    push_cast
    rw [mem_range] at hi
    interval_cases i
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, show 3 - 0 = 3 from rfl,
        cast_choose_three, hb_q]
      rfl
    · simp only [Nat.choose_one_right, show 3 - 1 = 2 from rfl, Nat.cast_choose_two, ha_q, hb_q]
      show _ = aa (t : ℚ) 2 true * bb (t : ℚ) 2 true * (bb (t : ℚ) 2 true - 1) / 2
      ring
    · simp only [Nat.choose_one_right, show 3 - 2 = 1 from rfl, Nat.cast_choose_two, ha_q, hb_q]
      show _ = aa (t : ℚ) 2 true * (aa (t : ℚ) 2 true - 1) * bb (t : ℚ) 2 true / 2
      ring
    · simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, show 3 - 3 = 0 from rfl,
        cast_choose_three, ha_q]
      rfl
  have hNpos : ∀ i ∈ range 4, (0 : ℚ) < NN (t : ℚ) 2 true i := by
    intro i hi
    rw [← hNq i hi, card_TS (adj := adj) x i (3 - i), hOa, hIb]
    rw [mem_range] at hi
    have : 0 < a.choose i * b.choose (3 - i) :=
      Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    exact_mod_cast this
  have hff : ∀ i ∈ range 4, ff adj x i = (tr adj x i : ℚ) / NN (t : ℚ) 2 true i := by
    intro i hi; unfold ff tr; rw [hNq i hi]
  have htrle : ∀ i, (tr adj x i : ℚ) ≤ (TS adj x i (3 - i)).card := fun i => by
    unfold tr; exact_mod_cast card_filter_le _ _
  have hlo : ∀ i ∈ range 4, 1 - UU (t : ℚ) 2 true i ≤ ff adj x i := by
    intro i hi
    rw [hff i hi]
    apply lo_div (hNpos i hi)
    have hA := ha3
    have hBb := hb3
    rw [mem_range] at hi
    interval_cases i
    · have h1 : tMin b ≤ (tr adj x 0 : ℚ) := by
        have := tMin_le_inside hT (Iset adj x)
        unfold tr; rw [show 3 - 0 = 3 from rfl, TS_zero hT x]; exact this
      have h2 := tMin_ge b
      have e : (1 - UU (t : ℚ) 2 true 0) * NN (t : ℚ) 2 true 0 = (b : ℚ) * (b - 1) * (b - 3) / 8 := by
        show (1 - (bb (t : ℚ) 2 true + 1) / (4 * (bb (t : ℚ) 2 true - 2))) *
          (bb (t : ℚ) 2 true * (bb (t : ℚ) 2 true - 1) * (bb (t : ℚ) 2 true - 2) / 6) = _
        rw [← hb_q]
        have : (b : ℚ) - 2 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
    · have h1 := cyc12 hT x
      have hN1 : ((TS adj x 1 2).card : ℚ) = NN (t : ℚ) 2 true 1 := hNq 1 (by simp)
      rw [hOa, hIb, hN1] at h1
      have e : (1 - UU (t : ℚ) 2 true 1) * NN (t : ℚ) 2 true 1 =
          NN (t : ℚ) 2 true 1 - (a : ℚ) * (b : ℚ) ^ 2 / 4 := by
        show (1 - bb (t : ℚ) 2 true / (2 * (bb (t : ℚ) 2 true - 1))) *
          (aa (t : ℚ) 2 true * bb (t : ℚ) 2 true * (bb (t : ℚ) 2 true - 1) / 2) =
          aa (t : ℚ) 2 true * bb (t : ℚ) 2 true * (bb (t : ℚ) 2 true - 1) / 2 - _
        rw [← ha_q, ← hb_q]
        have : (b : ℚ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
    · have h1 := cyc21 hT x
      have hN2 : ((TS adj x 2 1).card : ℚ) = NN (t : ℚ) 2 true 2 := hNq 2 (by simp)
      rw [hOa, hIb, hN2] at h1
      have e : (1 - UU (t : ℚ) 2 true 2) * NN (t : ℚ) 2 true 2 =
          NN (t : ℚ) 2 true 2 - (b : ℚ) * (a : ℚ) ^ 2 / 4 := by
        show (1 - aa (t : ℚ) 2 true / (2 * (aa (t : ℚ) 2 true - 1))) *
          (aa (t : ℚ) 2 true * (aa (t : ℚ) 2 true - 1) * bb (t : ℚ) 2 true / 2) =
          aa (t : ℚ) 2 true * (aa (t : ℚ) 2 true - 1) * bb (t : ℚ) 2 true / 2 - _
        rw [← ha_q, ← hb_q]
        have : (a : ℚ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
    · have h1 : tMin a ≤ (tr adj x 3 : ℚ) := by
        have := tMin_le_inside hT (Oset adj x)
        rw [hOa] at this
        unfold tr; rw [show 3 - 3 = 0 from rfl, TS_three hT x]; exact this
      have h2 := tMin_ge a
      have e : (1 - UU (t : ℚ) 2 true 3) * NN (t : ℚ) 2 true 3 = (a : ℚ) * (a - 1) * (a - 3) / 8 := by
        show (1 - (aa (t : ℚ) 2 true + 1) / (4 * (aa (t : ℚ) 2 true - 2))) *
          (aa (t : ℚ) 2 true * (aa (t : ℚ) 2 true - 1) * (aa (t : ℚ) 2 true - 2) / 6) = _
        rw [← ha_q]
        have : (a : ℚ) - 2 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
  have hhi : ∀ i ∈ range 4, ff adj x i ≤ 1 := by
    intro i hi
    rw [hff i hi, div_le_one (hNpos i hi), ← hNq i hi]
    exact htrle i
  have hL : LL (t : ℚ) 2 true ≤ ∑ i ∈ range 4, NN (t : ℚ) 2 true i * ff adj x i := by
    have e1 : ∑ i ∈ range 4, NN (t : ℚ) 2 true i * ff adj x i = ∑ i ∈ range 4, (tr adj x i : ℚ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [hff i hi]; field_simp [(hNpos i hi).ne']
    rw [e1, ← Nat.cast_sum, ← sum_tr hT x]
    have hv : ∀ v, v ≠ x → (6 * t + 10) + 1 + (a - (6 * t + 11)) ≤ outdeg adj v ∨
        outdeg adj v + (a - (6 * t + 11)) ≤ 6 * t + 10 := by
      intro v _; omega
    have := trans_avoid_ge hT x (6 * t + 10) (a - (6 * t + 11)) (by ring) hv
    refine le_trans (le_of_eq ?_) this
    have hδ : ((a - (6 * t + 11) : ℕ) : ℚ) = (a : ℚ) - 6 * (t : ℚ) - 11 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hδ, ha_q]
    simp only [LL, mm]
    push_cast; ring
  have hsumW' : ∑ i ∈ range 4, Wk2 (t : ℚ) i = rho (t : ℚ) * ∑ i ∈ range 4, NN (t : ℚ) 2 true i := by
    rw [sumW_k2 _ ht0, sumNN, rho, div_mul_cancel₀ _ (Ntot_pos _ ht0).ne']
  have hLP := lp_bound (ff adj x) (NN (t : ℚ) 2 true) (Wk2 (t : ℚ)) (UU (t : ℚ) 2 true) (rho (t : ℚ))
    (LL (t : ℚ) 2 true) hlo hhi (rho_nonneg _ ht0) hL hsumW'
  have hcert : 0 < base (t : ℚ) 2 true - ∑ i ∈ range 4,
      (if 0 < Wk2 (t : ℚ) i - rho (t : ℚ) * NN (t : ℚ) 2 true i then
        (Wk2 (t : ℚ) i - rho (t : ℚ) * NN (t : ℚ) 2 true i) * UU (t : ℚ) 2 true i else 0) := by
    rw [exprB_eq]; exact cert_pos_e1_k2 _ ht0 _ _ _ _
  unfold base at hcert
  linarith

/-! ## 6. One deleted vertex `z → x` -/

/-- The `κ = 2` star states of lean20 (`a` odd). -/
def S4 : Finset (Finset ℕ) := {{0, 1}, {0, 2}, {1, 3}, {2, 3}}

lemma gN_odd11 (t : ℕ) : gN (12 * t + 22 + 1) = 18 * t ^ 2 + 66 * t + 61 := by
  unfold gN
  have h1 : (12 * t + 22 + 1 - 1) ^ 2 = 4 * (36 * t ^ 2 + 132 * t + 121) := by
    rw [show 12 * t + 22 + 1 - 1 = 12 * t + 22 by omega]; ring
  rw [h1]
  generalize t ^ 2 = T
  omega

set_option maxHeartbeats 4000000 in
/-- **Lemma Z, balanced branch, for one `z`**: `x` has score `6t + 11`, `z → x`, and `6 c_z ≤ (2μ+1)(μ+1)`. -/
theorem core11 {B : Finset (Finset (Fin (12 * t + 22)))} (hB : FSpec (12 * t + 22) B)
    {adj : Fin (12 * t + 22 + 1) → Fin (12 * t + 22 + 1) → Prop}
    (hT : IsTournament adj) (x z : Fin (12 * t + 22 + 1)) (hzx : adj z x)
    (hdeg : outdeg adj x = 6 * t + 11)
    (hcz : 6 * (zcyc adj x z).card ≤ (12 * t + 23) * (6 * t + 12)) (ht3 : 3 ≤ t) :
    ∃ P, IsPacking adj P ∧ 18 * t ^ 2 + 66 * t + 61 ≤ P.card := by
  have hxz : x ≠ z := by rintro rfl; exact hT.irrefl _ hzx
  obtain ⟨x', hx'⟩ := Fin.exists_succAbove_eq hxz
  set adjR := resA adj z with hadjR
  have hTR : IsTournament adjR := resA_tour z hT
  -- the anchor's score in `T - z`
  have hdegR : outdeg adjR x' = 6 * t + 11 := by
    rw [← hdeg]
    unfold outdeg
    rw [← card_map (eV z)]
    congr 1
    ext w
    simp only [mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩
      show adj x (z.succAbove u)
      rw [← hx']; exact hu
    · intro hw
      have hwz : w ≠ z := by rintro rfl; exact hT.asymm hw hzx
      obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hwz
      exact ⟨u, by show adj (z.succAbove x') (z.succAbove u); rw [hx']; exact hw, rfl⟩
  have hLPW := lp11 hTR x' hdegR
  have hzf := zfrac_bound hT x z x' hx' hxz hdegR hcz ht3
  have ht0 : (0 : ℚ) ≤ t := Nat.cast_nonneg _
  have hcast3 : ((3 * t + 3 : ℕ) : ℚ) = 3 * (t : ℚ) + 3 := by push_cast; ring
  have hn : 12 * t + 22 = 4 * (3 * t + 3) + 10 := by omega
  set a := outdeg adjR x' with ha_def
  have c0 : (univ.filter fun v => col adjR x' v = 0).card = 1 := by
    rw [card_eq_one]; exact ⟨x', by ext v; simp [col_eq_zero]⟩
  have c1 : (univ.filter fun v => col adjR x' v = 1).card = a := card_Oset (adj := adjR) x' hTR
  have hSS : ∀ SO ∈ S4, SO ⊆ range 4 ∧ SO.card = 2 := by
    intro SO hSO
    simp only [S4, mem_insert, mem_singleton] at hSO
    rcases hSO with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  let val : Finset ℕ × (Finset (Fin (3 * t + 3)) × (Fin (3 * t + 3) → Bool)) → ℚ := fun p =>
    ∑ b ∈ B, ff adjR x' ((b.filter fun v => lab true p.1 p.2.1 p.2.2 v = 1).card)
  have hcz4 : col4 adj x z z = none := col4_none.2 rfl
  have hc4 : ∀ u, col4 adj x z (z.succAbove u) = some (col adjR x' u) := fun u => col4_res hx' u
  /- One state: Theorem A on `T`, averaged over relabelings respecting `z`, `x`, `O`, `I`. -/
  have hpack : ∀ p ∈ S4 ×ˢ St (3 * t + 3) 0, ∃ P, IsPacking adj P ∧
      ⌈((6 * t + 10 : ℕ) : ℚ) + val p + (((3 * t + 3) * 2 : ℕ) : ℚ) * zfrac adj x z⌉ ≤ (P.card : ℤ) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    have hZ0 : p.2.1 = ∅ := card_eq_zero.1 (mem_powersetCard.1 (mem_product.1 hp2).1).2
    obtain ⟨hSO4, hSOc⟩ := hSS p.1 hp1
    let labF : Fin (12 * t + 22) → Fin 3 := lab true p.1 p.2.1 p.2.2
    let lab4F : Fin (12 * t + 22 + 1) → Option (Fin 3) := fun v =>
      if v.val = 12 * t + 22 then none else some (lab true p.1 p.2.1 p.2.2 v)
    have hl4 : ∀ u, lab4F (cs _ u) = some (labF u) := by
      intro u
      have hu := u.isLt
      simp only [lab4F, cs_val, show u.val ≠ 12 * t + 22 by omega, if_false]
      rfl
    have hl4z : lab4F (Fin.last _) = none := by simp [lab4F]
    have hsurjL : ∀ v : Fin (12 * t + 22 + 1), v ≠ Fin.last _ → ∃ u, cs _ u = v := by
      intro v hv
      have hv' : v.val ≠ 12 * t + 22 := fun h => hv (Fin.ext (by simp [h]))
      exact ⟨⟨v.val, by omega⟩, Fin.ext rfl⟩
    have hsurjV : ∀ v : Fin (12 * t + 22 + 1), v ≠ z → ∃ u, eV z u = v := by
      intro v hv; obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hv; exact ⟨u, hu⟩
    have hlab0 : ∀ v : Fin (12 * t + 22), labF v = 0 ↔ v.val = 0 := by
      intro v; simp only [labF, lab]; split_ifs with h1 h2 <;> simp [h1]
    -- class sizes in `T - z`
    have hcnt : ∀ k, (univ.filter fun v => labF v = k).card = (univ.filter fun v => col adjR x' v = k).card := by
      have h0 : (univ.filter fun v : Fin (12 * t + 22) => labF v = 0).card = 1 := by
        rw [card_eq_one]; exact ⟨⟨0, by omega⟩, by
          ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton, hlab0, Fin.ext_iff, Fin.val_mk]⟩
      have h1 : (univ.filter fun v : Fin (12 * t + 22) => labF v = 1).card = a := by
        rw [card_lab hn true p.1 hSO4 p.2.1 p.2.2, hZ0, card_empty, hSOc, hdegR]
        simp only [Bool.toNat_true]; omega
      have htot := card_split3 labF (univ : Finset (Fin (12 * t + 22)))
      rw [card_univ, Fintype.card_fin] at htot
      have c2 : (univ.filter fun v => col adjR x' v = 2).card + a + 1 = 12 * t + 22 := by
        have h1 := card_O_add_I (adj := adjR) x'
        have h2 := card_Oset (adj := adjR) x' hTR
        simp only [Oset, Iset] at h1 h2
        omega
      intro k
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl
      · rw [h0, c0]
      · rw [h1, c1]
      · omega
    obtain ⟨σ0, hσ0⟩ := exists_perm_fibers labF (col adjR x') hcnt
    -- class sizes in `T`
    have hcnt4 : ∀ k, (univ.filter fun v => lab4F v = k).card =
        (univ.filter fun v => col4 adj x z v = k).card := by
      intro k
      rcases k with _ | k
      · rw [card_univ_none (cs _) (Fin.last _) lab4F labF hl4 hl4z hsurjL,
          card_univ_none (eV z) z (col4 adj x z) (col adjR x') hc4 hcz4 hsurjV]
      · rw [card_univ_some (cs _) (Fin.last _) lab4F labF hl4 hl4z hsurjL,
          card_univ_some (eV z) z (col4 adj x z) (col adjR x') hc4 hcz4 hsurjV, hcnt]
    obtain ⟨σ4, hσ4⟩ := exists_perm_fibers lab4F (col4 adj x z) hcnt4
    -- the blocks
    let blk10 : ({b // b ∈ B} ⊕ Fin (6 * t + 10)) → Finset (Fin (12 * t + 22)) :=
      Sum.elim (fun b => b.1) (Xb t)
    have hblk10 : ∀ i j, i ≠ j → (blk10 i ∩ blk10 j).card ≤ 1 := by
      rintro (b | i) (b' | j) hij
      · exact inter_design hB b.2 b'.2 (fun h => hij (congrArg Sum.inl (Subtype.ext h)))
      · exact inter_X hB b.2 j
      · show (Xb t i ∩ b'.1).card ≤ 1
        rw [inter_comm]; exact inter_X hB b'.2 i
      · exact inter_XX i j (fun h => hij (congrArg Sum.inr h))
    have hold : ∀ (i : {b // b ∈ B} ⊕ Fin (6 * t + 10)) (q : Fin (3 * t + 3) × Bool),
        ((blk10 i).map (cs _) ∩ ZB t q.1 q.2).card ≤ 1 := by
      rintro (b | i) q
      · exact inter_DZ hB b.2 q.1 q.2
      · exact inter_XZ i q.1 q.2
    let blk : (({b // b ∈ B} ⊕ Fin (6 * t + 10)) ⊕ (Fin (3 * t + 3) × Bool)) →
        Finset (Fin (12 * t + 22 + 1)) :=
      Sum.elim (fun i => (blk10 i).map (cs _)) (fun q => ZB t q.1 q.2)
    have hblk : ∀ i j, i ≠ j → (blk i ∩ blk j).card ≤ 1 := by
      rintro (i | q) (i' | q') hij
      · show ((blk10 i).map (cs _) ∩ (blk10 i').map (cs _)).card ≤ 1
        rw [← map_inter, card_map]
        exact hblk10 i i' (fun h => hij (congrArg Sum.inl h))
      · exact hold i q'
      · show (ZB t q.1 q.2 ∩ (blk10 i').map (cs _)).card ≤ 1
        rw [inter_comm]; exact hold i' q
      · exact inter_ZZ q.1 q'.1 q.2 q'.2 (fun h => hij (congrArg Sum.inr (by simpa using h)))
    obtain ⟨σ, -, P, hP, -, hcard⟩ := theoremP hT blk hblk univ (fun _ => 0)
      (fun i hi => (hi (mem_univ i)).elim) (col4 adj x z) lab4F ⟨σ4, hσ4⟩
    refine ⟨P, hP, ?_⟩
    simp only [compl_univ, sum_empty, zero_add] at hcard
    -- design blocks
    have hD : ∀ b : {b // b ∈ B}, typeFrac adj (col4 adj x z) lab4F (blk (Sum.inl (Sum.inl b))) =
        ff adjR x' ((b.1.filter fun v => labF v = 1).card) := by
      intro b
      show typeFrac adj (col4 adj x z) lab4F (b.1.map (cs _)) = _
      rw [typeFrac_res z (cs _) (col adjR x') labF (col4 adj x z) lab4F hc4 hcz4 hl4 b.1]
      have hb3 := (tri_of hB b.2).1
      have hsp := card_split3 labF b.1
      have hb0 : (b.1.filter fun v => labF v = 0).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro v hv h; exact zero_notin hB b.2 hv ((hlab0 v).1 h)
      rw [hb3] at hsp
      exact typeFrac_D x' labF b.1 _ hb0 rfl (by omega)
    -- x-blocks
    have hXv : ∀ i : Fin (6 * t + 10), typeFrac adj (col4 adj x z) lab4F (blk (Sum.inl (Sum.inr i))) = 1 := by
      intro i
      show typeFrac adj (col4 adj x z) lab4F ((Xb t i).map (cs _)) = 1
      rw [typeFrac_res z (cs _) (col adjR x') labF (col4 adj x z) lab4F hc4 hcz4 hl4 (Xb t i)]
      have hne : (typeSets (col adjR x') labF (Xb t i)).Nonempty :=
        ⟨(Xb t i).image σ0, mem_filter.2 ⟨mem_univ _, sameProfile_image hσ0 _⟩⟩
      have q1 : (⟨0, by omega⟩ : Fin (12 * t + 22)) ≠ ⟨2 + 2 * i.val, by omega⟩ := fun h =>
        absurd (congrArg Fin.val h) (show ¬ (0 = 2 + 2 * i.val) by omega)
      have q2 : (⟨0, by omega⟩ : Fin (12 * t + 22)) ≠ ⟨3 + 2 * i.val, by omega⟩ := fun h =>
        absurd (congrArg Fin.val h) (show ¬ (0 = 3 + 2 * i.val) by omega)
      have q3 : (⟨2 + 2 * i.val, by omega⟩ : Fin (12 * t + 22)) ≠ ⟨3 + 2 * i.val, by omega⟩ := fun h =>
        absurd (congrArg Fin.val h) (show ¬ (2 + 2 * i.val = 3 + 2 * i.val) by omega)
      have hf : ∀ k, ((Xb t i).filter fun v => labF v = k).card =
          (if labF ⟨0, by omega⟩ = k then 1 else 0) + (if labF ⟨2 + 2 * i.val, by omega⟩ = k then 1 else 0) +
            (if labF ⟨3 + 2 * i.val, by omega⟩ = k then 1 else 0) := fun k =>
        card_filter_three q1 q2 q3 _
      have hpair : labF ⟨3 + 2 * i.val, by omega⟩ = labF ⟨2 + 2 * i.val, by omega⟩ := by
        show lab true p.1 p.2.1 p.2.2 _ = lab true p.1 p.2.1 p.2.2 _
        unfold lab
        rw [if_neg (show ¬ (3 + 2 * i.val = 0) by omega), if_neg (show ¬ (2 + 2 * i.val = 0) by omega),
          side_pair true p.1 p.2.1 p.2.2 i.val]
      have hl0 : labF ⟨0, by omega⟩ = 0 := (hlab0 _).2 rfl
      have hl2 : labF ⟨2 + 2 * i.val, by omega⟩ ≠ 0 := fun h => by
        have := (hlab0 _).1 h; simp at this
      apply typeFrac_X hTR x' labF _ hne
      · rw [hf, hpair, hl0]; simp [hl2]
      · rw [hf, hf, hpair, hl0]
        generalize labF ⟨2 + 2 * i.val, by omega⟩ = c at hl2
        fin_cases c <;> simp_all
    -- z-blocks
    have hZv : ∀ q : Fin (3 * t + 3) × Bool, typeFrac adj (col4 adj x z) lab4F (blk (Sum.inr q)) =
        zfrac adj x z := by
      rintro ⟨j, s⟩
      show typeFrac adj (col4 adj x z) lab4F (ZB t j s) = zfrac adj x z
      have hrb := rb_lt j s
      have hra := ra_lt_rb j s
      have hra10 := ra_ge j s
      have w1 : (⟨12 * t + 22, by omega⟩ : Fin (12 * t + 22 + 1)) ≠ ⟨ra j s, by omega⟩ := fun h =>
        absurd (congrArg Fin.val h) (show ¬ (12 * t + 22 = ra j s) by omega)
      have w2 : (⟨12 * t + 22, by omega⟩ : Fin (12 * t + 22 + 1)) ≠ ⟨rb j s, by omega⟩ := fun h =>
        absurd (congrArg Fin.val h) (show ¬ (12 * t + 22 = rb j s) by omega)
      have w3 : (⟨ra j s, by omega⟩ : Fin (12 * t + 22 + 1)) ≠ ⟨rb j s, by omega⟩ := fun h =>
        absurd (congrArg Fin.val h) (show ¬ (ra j s = rb j s) by omega)
      have hf : ∀ k, ((ZB t j s).filter fun v => lab4F v = k).card =
          (if lab4F ⟨12 * t + 22, by omega⟩ = k then 1 else 0) + (if lab4F ⟨ra j s, by omega⟩ = k then 1 else 0) +
            (if lab4F ⟨rb j s, by omega⟩ = k then 1 else 0) := fun k =>
        card_filter_three w1 w2 w3 _
      have e1 : lab4F ⟨12 * t + 22, by omega⟩ = none := by simp [lab4F]
      have e2 : lab4F ⟨ra j s, by omega⟩ =
          some (if (oN p.2.2 j.val == false) then 1 else 2) := by
        simp only [lab4F, show ra j s ≠ 12 * t + 22 by omega, if_false, lab,
          show ra j s ≠ 0 by omega, Option.some.injEq]
        rw [hZ0, side_ra]
      have e3 : lab4F ⟨rb j s, by omega⟩ =
          some (if (oN p.2.2 j.val == true) then 1 else 2) := by
        simp only [lab4F, show rb j s ≠ 12 * t + 22 by omega, if_false, lab,
          show rb j s ≠ 0 by omega, Option.some.injEq]
        rw [hZ0, side_rb]
      apply typeFrac_Z x z lab4F (ZB t j s) <;> rw [hf, e1, e2, e3] <;>
        (generalize oN p.2.2 j.val = c; cases c <;> simp)
    have hsum : ∑ i, typeFrac adj (col4 adj x z) lab4F (blk i) =
        ((6 * t + 10 : ℕ) : ℚ) + val p + (((3 * t + 3) * 2 : ℕ) : ℚ) * zfrac adj x z := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, sum_congr rfl fun b _ => hD b,
        sum_congr rfl fun i _ => hXv i, sum_congr rfl fun q _ => hZv q,
        sum_coe_sort B (fun b => ff adjR x' ((b.filter fun v => labF v = 1).card)),
        sum_const, sum_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, nsmul_eq_mul]
      simp only [val, labF]
      push_cast; ring
    rw [← hsum]; exact hcard
  /- Average over the states. -/
  have hW : ∀ ψ : ℕ → ℚ, ((table 10).map fun e => ((e.2.1 : ℚ) + e.2.2.1 * t + e.2.2.2 * (t : ℚ) ^ 2) *
      gK S4 true ((3 * t + 3 : ℕ) : ℚ) ((0 : ℕ) : ℚ) ψ e.1).sum =
        S4.card * ∑ i ∈ range 4, Wk2 (t : ℚ) i * ψ i := by
    intro ψ
    rw [hcast3, Nat.cast_zero]
    unfold S4
    rw [tab_k2_1, show ({{0, 1}, {0, 2}, {1, 3}, {2, 3}} : Finset (Finset ℕ)).card = 4 by decide]
    push_cast; ring
  have hStne : (St (3 * t + 3) 0).Nonempty := by
    rw [← card_pos, card_St]; exact Nat.mul_pos (Nat.choose_pos (Nat.zero_le _)) (by positivity)
  have hSne : S4.Nonempty := ⟨{0, 1}, by unfold S4; simp⟩
  have hSt : (S4 ×ˢ St (3 * t + 3) 0).Nonempty := hSne.product hStne
  obtain ⟨p, hp, hmax⟩ := exists_max_image (S4 ×ˢ St (3 * t + 3) 0) val hSt
  have hStq : (0 : ℚ) < (S4 ×ˢ St (3 * t + 3) 0).card := by exact_mod_cast card_pos.2 hSt
  have htot : ∑ p' ∈ S4 ×ˢ St (3 * t + 3) 0, val p' =
      ((S4 ×ˢ St (3 * t + 3) 0).card : ℚ) * ∑ i ∈ range 4, Wk2 (t : ℚ) i * ff adjR x' i := by
    have h := total_sum t hB S4 true 0 (ff adjR x')
    rw [hW] at h
    rw [card_product]; push_cast
    simp only [val]; rw [h]; ring
  have hbest : ∑ i ∈ range 4, Wk2 (t : ℚ) i * ff adjR x' i ≤ val p := by
    have h1 : ∑ p' ∈ S4 ×ˢ St (3 * t + 3) 0, val p' ≤ ∑ _p' ∈ S4 ×ˢ St (3 * t + 3) 0, val p :=
      sum_le_sum fun p' hp' => hmax p' hp'
    rw [sum_const, nsmul_eq_mul, htot] at h1
    exact le_of_mul_le_mul_left h1 hStq
  /- Conclusion. -/
  obtain ⟨P, hP, hPc⟩ := hpack p hp
  refine ⟨P, hP, ?_⟩
  have hfin : ((18 * t ^ 2 + 66 * t + 61 : ℕ) : ℚ) - 1 <
      ((6 * t + 10 : ℕ) : ℚ) + val p + (((3 * t + 3) * 2 : ℕ) : ℚ) * zfrac adj x z := by
    have hg : ((18 * t ^ 2 + 66 * t + 61 : ℕ) : ℚ) = gg (t : ℚ) + (3 * t + 6) := by
      simp only [gg, mm]; push_cast; ring
    rw [hg]
    have hm : ((6 * t + 10 : ℕ) : ℚ) = mm (t : ℚ) := by simp only [mm]; push_cast; ring
    rw [hm]
    have hz : (((3 * t + 3) * 2 : ℕ) : ℚ) * zfrac adj x z = (6 * t + 6) * zfrac adj x z := by push_cast; ring
    rw [hz]
    linarith
  have hceil : ((18 * t ^ 2 + 66 * t + 61 : ℕ) : ℤ) - 1 <
      ⌈((6 * t + 10 : ℕ) : ℚ) + val p + (((3 * t + 3) * 2 : ℕ) : ℚ) * zfrac adj x z⌉ := by
    rw [Int.lt_ceil]; push_cast at hfin ⊢; linarith
  have hfinal : ((18 * t ^ 2 + 66 * t + 61 : ℕ) : ℤ) ≤ (P.card : ℤ) := by linarith
  exact_mod_cast hfinal

/-! ## 7. Choosing `z` -/

set_option maxHeartbeats 1000000 in
/-- **Lemma Z, balanced branch**: a tournament on `12t + 23` vertices (`t ≥ 3`) with a vertex of score
`6t + 11` has `g(12t + 23)` arc-disjoint transitive triangles, given the class-10 design on `12t + 22` labels. -/
theorem bal11 {B : Finset (Finset (Fin (12 * t + 22)))} (hB : FSpec (12 * t + 22) B) (ht3 : 3 ≤ t)
    {adj : Fin (12 * t + 22 + 1) → Fin (12 * t + 22 + 1) → Prop} (hT : IsTournament adj)
    (x : Fin (12 * t + 22 + 1)) (hdeg : outdeg adj x = 6 * t + 11) :
    ∃ P, IsPacking adj P ∧ gN (12 * t + 22 + 1) ≤ P.card := by
  rw [gN_odd11]
  -- `c ≤ U`
  have hcU : 24 * ((cycSets adj).card : ℚ) ≤ (12 * t + 23) * (12 * t + 22) * (12 * t + 24) := by
    have h1 := card_cycSets hT
    have h2 := ttCount_ge_tMin hT
    have hodd : Odd (12 * t + 22 + 1) := ⟨6 * t + 11, by ring⟩
    rw [tMin_odd hodd] at h2
    have h3 : ((cycSets adj).card : ℚ) + ttCount adj = ((12 * t + 22 + 1).choose 3 : ℕ) := by
      exact_mod_cast h1
    rw [cast_choose_three] at h3
    push_cast at h2 h3
    linarith
  -- `∑_{z ≠ x} c_z ≤ 2c`
  have hsum : ∑ z ∈ univ.erase x, (zcyc adj x z).card ≤ 2 * (cycSets adj).card :=
    le_trans (sum_le_sum_of_subset (subset_univ _)) (sum_zcyc hT x)
  have hne : (univ.erase x).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  obtain ⟨z, hz, hzmin⟩ := exists_min_image (univ.erase x) (fun z => (zcyc adj x z).card) hne
  have hzx : z ≠ x := ne_of_mem_erase hz
  have hcard : (univ.erase x).card • (zcyc adj x z).card ≤ ∑ z ∈ univ.erase x, (zcyc adj x z).card :=
    card_nsmul_le_sum _ _ _ hzmin
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul] at hcard
  have hcz : 6 * (zcyc adj x z).card ≤ (12 * t + 23) * (6 * t + 12) := by
    have h1 : ((12 * t + 22 + 1 - 1 : ℕ) : ℚ) * (zcyc adj x z).card ≤ 2 * (cycSets adj).card := by
      exact_mod_cast hcard.trans hsum
    rw [show 12 * t + 22 + 1 - 1 = 12 * t + 22 by omega] at h1
    push_cast at h1
    have hq : ((zcyc adj x z).card : ℚ) * (12 * t + 22) ≤ (12 * t + 23) * (t + 2) * (12 * t + 22) := by
      nlinarith
    have hq' : ((zcyc adj x z).card : ℚ) ≤ (12 * t + 23) * (t + 2) :=
      le_of_mul_le_mul_right hq (by positivity)
    have : (6 * (zcyc adj x z).card : ℚ) ≤ (12 * t + 23) * (6 * t + 12) := by nlinarith
    exact_mod_cast this
  by_cases hzx' : adj z x
  · exact core11 hB hT x z hzx' hdeg hcz ht3
  · have hxz : adj x z := (hT.tour x z (Ne.symm hzx)).2 hzx'
    have hdeg' : outdeg (rev adj) x = 6 * t + 11 := by
      have := outdeg_add_rev hT x; omega
    have hcz' : 6 * (zcyc (rev adj) x z).card ≤ (12 * t + 23) * (6 * t + 12) := by
      rw [zcyc_rev]; exact hcz
    obtain ⟨P, hP, hc⟩ := core11 hB hT.rev x z hxz hdeg' hcz' ht3
    obtain ⟨hP', hc'⟩ := packing_of_rev hP
    exact ⟨_, hP', hc'.symm ▸ hc⟩

end Tuza32.Odd11

end
