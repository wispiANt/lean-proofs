module

public import ChanPak.Euclidean
public import ChanPak.Explicit
public import ChanPak.Fibers
public import ChanPak.Systems
public import ChanPak.Mixed

@[expose] public section


/-!
# Three distinct totally unimodular polytopes

Geometric and combinatorial reduction for the question following Conjecture 10.1
in Chan–Pak §10.8. No computational complexity hypothesis occurs in these results.
-/
noncomputable section
open scoped Classical Pointwise
namespace ChanPak

/-- The equality test works with *any* labelling of the padded coordinates. -/
theorem test {P Q : Marked} {m : ℕ} (hm : 2 ≤ m) (hp : size P = m) (hq : size Q = m)
    (e : Fin (2*m) ≃ Idx P Q) :
    let K := body e 2 1 1
    let L := body e 1 2 1
    let C := body e 1 1 0
    0 < mixed K K C ∧ 0 < mixed K L C ∧ 0 < mixed L L C ∧
      (mixed K L C ^ 2 = mixed K K C * mixed L L C ↔ CRLE P Q) := by
  have hn : 2 ≤ 2*m := by omega
  have hv := fiberVolume P Q m hm hp hq
  have hk := diagonal e hn hv (by norm_num : (0:ℝ) < 2) zero_lt_one zero_lt_one
  have hl := diagonal e hn hv zero_lt_one (by norm_num : (0:ℝ) < 2) zero_lt_one
  have hs := diagonal e hn hv (by norm_num : (0:ℝ) < 3) (by norm_num : (0:ℝ) < 3)
    (by norm_num : (0:ℝ) < 2)
  have hsum := mixed_square hn (cb e 2 1 1 (by norm_num) zero_le_one zero_le_one)
    (cb e 1 2 1 zero_le_one (by norm_num) zero_le_one) (cb e 1 1 0 zero_le_one zero_le_one le_rfl)
  simp only [ConvexBody.coe_add, coe_cb] at hsum
  rw [body_sum e (by norm_num : (0:ℝ) < 2) zero_lt_one zero_lt_one
    zero_le_one (by norm_num) zero_le_one] at hsum
  norm_num at hsum
  rw [hsum] at hs
  obtain ⟨ha,hb⟩ := pos_counts P Q m
  have hD : 0 < ((2*m).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  rw [← counts_iff P Q m]
  exact slopes_finish hm ha hb hD hk hl hs

/-- The padding, dimension and three inequality systems are determined before
evaluating any extension count. -/
theorem three_bodies (P Q : Marked) : Reduction P Q := by
  let m := padSize P Q
  have hm : 2 ≤ m := le_max_left _ _
  obtain ⟨hp,hc,hd⟩ := padded_spec P m (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨hq,hc',hd'⟩ := padded_spec Q m (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨padded P m, padded Q m, indexing P Q, hp, hq, hc, hc', hd, hd',
    geometric _ _ m hm hp hq, ?_⟩
  have h := test hm hp hq (indexing P Q)
  simpa only [CRLE, hc, hc', hd, hd'] using h


/-- Direct Euclidean version, with a single specified padding and labelling,
including the actual inequality certificates on the mixed-volume inputs. -/
theorem explicit_reduction (P Q : Marked) :
    let e := indexing P Q
    let K := body e 2 1 1
    let L := body e 1 2 1
    let C := body e 1 1 0
    let n := 2 * padSize P Q
    Certified K ∧ Certified L ∧ Certified C ∧ K ≠ L ∧ K ≠ C ∧ L ≠ C ∧
    Module.finrank ℝ (vectorSpan ℝ K) = n ∧
    Module.finrank ℝ (vectorSpan ℝ L) = n ∧
    Module.finrank ℝ (vectorSpan ℝ C) = n - 1 ∧
    0 < mixed K K C ∧ 0 < mixed K L C ∧ 0 < mixed L L C ∧
    (mixed K L C ^ 2 = mixed K K C * mixed L L C ↔ ratio P = ratio Q) := by
  let m := padSize P Q
  have hm : 2 ≤ m := le_max_left _ _
  obtain ⟨hp,hc,hd⟩ := padded_spec P m (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨hq,hc',hd'⟩ := padded_spec Q m (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨ta,tb,tc,ab,ac,bc,_,ra,rb,rc⟩ := geometric _ _ m hm hp hq
  let e := indexing P Q
  refine ⟨body_certified e ta, body_certified e tb, body_certified e tc,
    body_ne e ab, body_ne e ac, body_ne e bc, (body_dim e (by norm_num : (0:ℝ) ≤ 2) zero_le_one zero_le_one).trans ra,
    (body_dim e zero_le_one (by norm_num : (0:ℝ) ≤ 2) zero_le_one).trans rb, (body_dim e zero_le_one zero_le_one le_rfl).trans rc, ?_⟩
  rw [← crle_iff_ratio]
  simpa only [CRLE, hc, hc', hd, hd'] using test hm hp hq e

end ChanPak
