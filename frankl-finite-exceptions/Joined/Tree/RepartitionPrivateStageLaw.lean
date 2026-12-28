module

public import Joined.Tree.DeletedNestedSlices
public import Joined.Tree.PoolRows
public import Joined.Tree.PoolVariance
public import Joined.Tree.PrivateCutoffTwoTrials
public import Joined.Tree.RepartitionBinaryExperiment

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

private theorem permuted_half_mean {m k : ℕ} (U : Row m) (p : Equiv.Perm (Fin m))
    (f : Row m → ℝ) :
    (𝔼 X ∈ U.powersetCard k, f (p • X)) = 𝔼 X ∈ (p • U).powersetCard k, f X := by
  have hmap (X : Row m) : p • X = X.map p.toEmbedding := by
    rw [← image_smul,map_eq_image]
    rfl
  rw [hmap U,powersetCard_map,expect_eq_sum_div_card,expect_eq_sum_div_card,card_map,sum_map]
  simp only [hmap]
  rfl

/-- A pair of disjoint positional rows under uniform relabeling,
followed by an independent split of their union, has two independent
uniform half choices conditional on that union. -/
theorem repartition_one_part_stage_law {m k : ℕ} (X Y : Row m)
    (hx : X ∈ slice m k) (hy : Y ∈ slice m k) (hxy : Disjoint X Y)
    (f : Row m → Row m → Row m → ℝ) :
    (𝔼 p : Equiv.Perm (Fin m), 𝔼 Z ∈ (X∪Y).powersetCard k,
      f (p • (X∪Y)) (p • X) (p • Z)) =
      𝔼 U ∈ slice m (2*k), 𝔼 W ∈ U.powersetCard k, 𝔼 Z ∈ U.powersetCard k, f U W Z := by
  calc
    _ = 𝔼 p : Equiv.Perm (Fin m), 𝔼 Z ∈ (p • (X∪Y)).powersetCard k,
        f (p • (X∪Y)) (p • X) Z :=
      expect_congr rfl fun p _ => permuted_half_mean (X∪Y) p (f (p • (X∪Y)) (p • X))
    _ = _ := by
      have hX : X ∈ (X∪Y).powersetCard k := mem_powersetCard.mpr ⟨subset_union_left,(mem_powersetCard.mp hx).2⟩
      have hU : X∪Y ∈ slice m (2*k) :=
        mem_powersetCard.mpr ⟨subset_univ _,by
          rw [card_union_of_disjoint hxy,(mem_powersetCard.mp hx).2,(mem_powersetCard.mp hy).2,two_mul]⟩
      obtain ⟨r,hr,hf⟩ := private_frame_order_disintegration (X∪Y) hU
      rw [hf]
      refine expect_congr rfl fun U hU' => ?_
      simp only [mul_smul]
      have hh (p : Equiv.Perm (Fin m)) (hp : p ∈ (univ : Finset (Equiv.Perm (Fin m))).filter (fun p => p • (X∪Y) = X∪Y)) :
          (r U*p) • (X∪Y) = U := by rw [mul_smul,(mem_filter.mp hp).2,(hr U hU').1]
      have he : (𝔼 p ∈ (univ : Finset (Equiv.Perm (Fin m))).filter (fun p => p • (X∪Y) = X∪Y),
          𝔼 Z ∈ ((r U*p) • (X∪Y)).powersetCard k, f ((r U*p) • (X∪Y)) ((r U*p) • X) Z) =
          𝔼 p ∈ (univ : Finset (Equiv.Perm (Fin m))).filter (fun p => p • (X∪Y) = X∪Y),
            𝔼 Z ∈ U.powersetCard k, f U ((r U*p) • X) Z :=
        expect_congr rfl fun p hp => by rw [hh p hp]
      simp only [mul_smul] at he
      rw [he]
      have hh' := conditional_frame_order (X∪Y) U (r U) (hr U hU').1
        (fun p => 𝔼 Z ∈ U.powersetCard k, f U (p • X) Z)
      simp only [mul_smul] at hh'
      rw [hh']
      exact conditional_subframe_order (X∪Y) U X hX
        ((mem_powersetCard.mp hU).2.trans (mem_powersetCard.mp hU').2.symm)
        (fun W => 𝔼 Z ∈ U.powersetCard k, f U W Z)

set_option maxHeartbeats 500000 in
/-- The actual two-part stage has the two independent half choices
on its shared union, even when it starts from arbitrary fixed
disjoint positional rows. -/
theorem repartition_product_stage_law {m N k l : ℕ} (X Y : RowPair m N)
    (hX : X.1 ∈ slice m k) (hY : Y.1 ∈ slice m k) (hI : Disjoint X.1 Y.1)
    (hU : X.2 ∈ slice N l) (hV : Y.2 ∈ slice N l) (hO : Disjoint X.2 Y.2)
    (f : RowPair m N → RowPair m N → RowPair m N → ℝ) :
    (𝔼 p : Equiv.Perm (Fin m), 𝔼 q : Equiv.Perm (Fin N),
      𝔼 A ∈ (X.1∪Y.1).powersetCard k, 𝔼 B ∈ (X.2∪Y.2).powersetCard l,
        f (p • (X.1∪Y.1),q • (X.2∪Y.2)) (p • X.1,q • X.2) (p • A,q • B)) =
      𝔼 I ∈ slice m (2*k), 𝔼 O ∈ slice N (2*l),
        𝔼 W ∈ I.powersetCard k, 𝔼 Z ∈ O.powersetCard l,
          𝔼 A ∈ I.powersetCard k, 𝔼 B ∈ O.powersetCard l, f (I,O) (W,Z) (A,B) := by
  calc
    _ = 𝔼 p : Equiv.Perm (Fin m), 𝔼 A ∈ (X.1∪Y.1).powersetCard k, 𝔼 q : Equiv.Perm (Fin N),
        𝔼 B ∈ (X.2∪Y.2).powersetCard l,
          f (p • (X.1∪Y.1),q • (X.2∪Y.2)) (p • X.1,q • X.2) (p • A,q • B) :=
      expect_congr rfl fun p _ => expect_comm ..
    _ = 𝔼 I ∈ slice m (2*k), 𝔼 W ∈ I.powersetCard k, 𝔼 A ∈ I.powersetCard k,
        𝔼 O ∈ slice N (2*l), 𝔼 Z ∈ O.powersetCard l, 𝔼 B ∈ O.powersetCard l, f (I,O) (W,Z) (A,B) := by
      rw [repartition_one_part_stage_law X.1 Y.1 hX hY hI
        (fun I W A => 𝔼 q : Equiv.Perm (Fin N), 𝔼 B ∈ (X.2∪Y.2).powersetCard l,
          f (I,q • (X.2∪Y.2)) (W,q • X.2) (A,q • B))]
      exact expect_congr rfl fun I _ => expect_congr rfl fun W _ => expect_congr rfl fun A _ =>
        repartition_one_part_stage_law X.2 Y.2 hU hV hO (fun O Z B => f (I,O) (W,Z) (A,B))
    _ = _ := by
      refine expect_congr rfl fun I _ => ?_
      rw [expect_congr rfl (fun W _ => expect_comm (I.powersetCard k) (slice N (2*l)) _),expect_comm]
      exact expect_congr rfl fun O _ => expect_congr rfl fun W _ => expect_comm ..

end WindowTree
