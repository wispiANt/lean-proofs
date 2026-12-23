module

public import ArStar.Small

@[expose] public section

/-! The bound for `r = 7`. -/

namespace ArStar

open Finset

/-- One or two colours on the points. -/
def sd7a : SD where
  D := 2300
  wk := 35000
  g := 10/23
  pd := [(2, 2, 21000), (2, 3, 21000)]
  pn := []
  z0 := [0, 0, 3/23, 4/23]
  z1 := [0, 0, 0, 0]
  y := [0, 0, 300]

/-- Three or four colours on the points. -/
def sd7b : SD where
  D := 1
  wk := 21
  g := 3/5
  pd := []
  pn := []
  z0 := [0]
  z1 := [0]

/-- At least five colours on the points. -/
def sd7c : SD where
  D := 1
  wk := 7
  g := 1/5
  pd := []
  pn := []
  z0 := [0]
  z1 := [0]

theorem odd3 : Bound (2 * 3 + 1) := by
  classical
  refine bound_of_conf (by norm_num) fun f R v b F T L1 L2 C => ?_
  have hc := two_le_cZ (m := 3 + 1) (by omega)
  have hL1 : 0 < L1.card := card_pos.2 ⟨_, C.h1' ⟨0, by omega⟩⟩
  have hs : ∀ i ∈ L1, ∃ x : Fin (2 * 3 + 1), f {x} = i := by
    intro i hi
    obtain ⟨h1, h2⟩ := C.h1 i hi
    obtain ⟨x, hx⟩ := card_eq_one.1 h2
    exact ⟨x, by rw [← hx, (C.hR i h1).2.2.1]⟩
  rcases Nat.lt_or_ge L1.card 3 with h3 | h3
  · have h := C.far_done (d := sd7a) (tot := 5) (fuel := 400) (b1 := 0) (b2 := 16) (s := 1) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (Nat.zero_le _)
    have h' : L2.card < b + 1 := by exact_mod_cast h
    omega
  have h4 : 4 ≤ b := by
    obtain ⟨i, j, l, hi, hj, hl, hij, hil, hjl⟩ := two_lt_card_iff.1 h3
    obtain ⟨x, rfl⟩ := hs i hi
    obtain ⟨y, rfl⟩ := hs j hj
    obtain ⟨w, rfl⟩ := hs l hl
    have h5 := three_singles (by norm_num) (Fintype.card_fin _) C.hf C.hF C.hint hij hil hjl
    have h6 := C.hb
    have h7 : (2 * 3 - 2).choose (3 - 2) = 4 := by decide
    omega
  have himg : L1 ⊆ (univ : Finset (Fin (2 * 3 + 1))).image fun x => f {x} := by
    intro i hi
    obtain ⟨x, hx⟩ := hs i hi
    exact mem_image.2 ⟨x, mem_univ _, hx⟩
  have h8 : L1.card ≤ 7 :=
    (card_le_card himg).trans (card_image_le.trans (by rw [card_univ, Fintype.card_fin]))
  rcases Nat.lt_or_ge L1.card 5 with h5 | h5
  · have h := C.far_done (d := sd7b) (tot := 3) (fuel := 400) (b1 := 4) (b2 := 4) (s := -1) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) h4
    have h' : (L2.card : ℚ) + 1 < b := by linarith
    have h'' : L2.card + 1 < b := by exact_mod_cast h'
    omega
  rcases Nat.lt_or_ge L1.card 7 with h7 | h7
  · have h := C.far_done (d := sd7c) (tot := 1) (fuel := 400) (b1 := 4) (b2 := 4) (s := -3) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) h4
    have h' : (L2.card : ℚ) + 3 < b := by linarith
    have h'' : L2.card + 3 < b := by exact_mod_cast h'
    omega
  · -- all points have different colours, so there is no top colour
    have hinj : Function.Injective fun x : Fin (2 * 3 + 1) => f {x} := by
      refine Set.injOn_univ.1 ?_
      rw [← coe_univ, ← Finset.card_image_iff]
      refine le_antisymm card_image_le ?_
      rw [card_univ, Fintype.card_fin]
      exact h7.trans (card_le_card himg)
    have hF0 : F.card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro S hS
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 (C.hF S hS).1
      have h1 := C.split_top (by norm_num) hS (D := {z}) (by simp) (by simp) (by simp)
      have h2 : ({x, y, z} : Finset (Fin (2 * 3 + 1))) \ {z} = {x, y} := by
        ext t; simp only [mem_sdiff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h | h | h, h'⟩ <;> tauto
        · rintro (rfl | rfl) <;> tauto
      rw [h2] at h1
      have h3 := C.hf.tri {x} {y} (singleton_ne_empty x) (singleton_ne_empty y)
        (by rw [disjoint_singleton]; exact hxy)
        (by
          intro h'
          have := congrArg card h'
          rw [card_univ, Fintype.card_fin, card_union_of_disjoint (by rw [disjoint_singleton]; exact hxy),
            card_singleton, card_singleton] at this
          omega) (fun h => hxy (hinj h))
      rw [show ({x} ∪ {y} : Finset (Fin (2 * 3 + 1))) = {x, y} from rfl, ← h1] at h3
      rcases h3 with h3 | h3
      · exact hxz (hinj h3).symm
      · exact hyz (hinj h3).symm
    have h15 : (2 * 3).choose (3 - 1) = 15 := by decide
    have hb := C.hb
    have h := C.far_done (d := sd7c) (tot := 1) (fuel := 400) (b1 := 4) (b2 := 4) (s := -3) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) h4
    have h' : (L2.card : ℚ) + 3 < b := by linarith
    have h'' : L2.card + 3 < b := by exact_mod_cast h'
    have hg : (L2.card : ℚ) < 1/5 * b + 1 := by
      have h := C.far_done (d := sd7c) (tot := 1) (fuel := 400) (b1 := 15) (b2 := 15) (s := -11) (by norm_num)
        (by decide +kernel) (by decide +kernel) (by omega) (by decide +kernel) (by omega)
      have : (b : ℚ) = 15 := by exact_mod_cast (by omega : b = 15)
      linarith
    have : (b : ℚ) = 15 := by exact_mod_cast (by omega : b = 15)
    rw [this] at hg
    have h9 : L2.card < 4 := by
      have : (L2.card : ℚ) < 4 := by linarith
      exact_mod_cast this
    omega

end ArStar
