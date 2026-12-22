module

public import Many.Cap

@[expose] public section


open Finset
namespace EF.Tail
open Weighted
variable {n a d m z : ℕ} {U V X : PointSet n} {E F : Family n} {w b : ℝ}

def front (n z : ℕ) : PointSet n := univ.filter fun i => i.val < z
@[simp] theorem mem_front {i : Fin n} : i ∈ front n z ↔ i.val < z := by simp [front]
theorem front_mono (h : m ≤ z) : front n m ⊆ front n z :=
  fun _ hx => mem_front.mpr ((mem_front.mp hx).trans_le h)
theorem front_eq (hm : m ≤ n) : front n m = (suffix n (n-m))ᶜ := by
  ext i; rw [mem_front,mem_compl,mem_suffix]; omega
theorem front_card (hm : m ≤ n) : (front n m).card = m := by
  rw [front_eq hm,card_compl,card_suffix (by omega),Fintype.card_fin]; omega
theorem seg (hm : m ≤ z) (X : PointSet n) :
    (X ∩ front n z).card = (X ∩ front n m).card + ((X \ front n m) ∩ front n z).card := by
  have e : (X ∩ front n z) ∩ front n m = X ∩ front n m := by
    rw [inter_assoc,inter_eq_right.mpr (front_mono hm)]
  have f : (X ∩ front n z) \ front n m = (X \ front n m) ∩ front n z := by
    ext; simp only [mem_inter,mem_sdiff]; tauto
  exact (card_inter_add_card_sdiff (X ∩ front n z) (front n m)).symm.trans (by rw [e,f])

theorem weight_power (w : ℝ) (U : PointSet n) : weight w U.powerset = (1+w)^U.card := by
  simpa [weight,add_comm] using sum_pow_mul_eq_add_pow w 1 U

def box (U : PointSet n) (E F : Family n) : Family n :=
  univ.filter fun X => X ∩ U ∈ E ∧ X \ U ∈ F
@[simp] theorem mem_box : X ∈ box U E F ↔ X ∩ U ∈ E ∧ X \ U ∈ F := by simp [box]

theorem join_parts (ha : X ⊆ U) (hb : V ⊆ Uᶜ) :
    (X ∪ V) ∩ U = X ∧ (X ∪ V) \ U = V := by
  constructor <;> ext i <;> have h := @ha i <;> have g := @hb i <;>
    simp only [mem_inter,mem_union,mem_sdiff,mem_compl] at * <;> tauto

theorem box_weight (w : ℝ) (he : E ⊆ U.powerset) (hf : F ⊆ Uᶜ.powerset) :
    weight w (box U E F) = weight w E * weight w F := by
  unfold weight
  rw [sum_mul_sum,← sum_product']
  apply sum_bij' (fun X _ => (X ∩ U,X \ U)) (fun p _ => p.1 ∪ p.2)
  · exact fun X h => mem_product.mpr (mem_box.mp h)
  · rintro ⟨X,V⟩ h
    obtain ⟨hx,hv⟩ := mem_product.mp h
    obtain ⟨a,b⟩ := join_parts (mem_powerset.mp (he hx)) (mem_powerset.mp (hf hv))
    exact mem_box.mpr (by simpa only [a,b] using And.intro hx hv)
  · intro X _; ext; simp only [mem_union,mem_inter,mem_sdiff]; tauto
  · rintro ⟨X,V⟩ h
    obtain ⟨hx,hv⟩ := mem_product.mp h
    exact Prod.ext (join_parts (mem_powerset.mp (he hx)) (mem_powerset.mp (hf hv))).1
      (join_parts (mem_powerset.mp (he hx)) (mem_powerset.mp (hf hv))).2
  · intro X _; dsimp; rw [← pow_add,card_inter_add_card_sdiff]

theorem layer_weight (w : ℝ) (U : PointSet n) (i : ℕ) :
    weight w (U.powersetCard i) = (U.card.choose i:ℝ)*w^i := by
  unfold weight
  rw [sum_congr rfl (g := fun _ => w^i) (fun A h => by rw [(mem_powersetCard.mp h).2])]
  simp

open scoped Classical
noncomputable def walk (U : PointSet n) (d a : ℕ) : Family n :=
  U.powerset.filter fun Y => ∃ z ∈ range (n+1),
    a + d*(Y ∩ front n z).card ≤ (U ∩ front n z).card
@[simp] theorem mem_walk : X ∈ walk U d a ↔ X ⊆ U ∧
    ∃ z ≤ n, a + d*(X ∩ front n z).card ≤ (U ∩ front n z).card := by
  simp [walk,Nat.lt_succ_iff]

theorem walk_bound (hw : 0 < w) (hb : 0 < b) (step : 1+w*b^d ≤ (1+w)*b)
    (U : PointSet n) (a : ℕ) : weight w (walk U d a) ≤ (1+w)^U.card*b^a := by
  induction U using Finset.strongInductionOn generalizing a with
  | _ U ih =>
    cases a with
    | zero =>
      rw [pow_zero,mul_one,← weight_power]
      exact mono hw fun _ hx => mem_powerset.mpr (mem_walk.mp hx).1
    | succ a =>
      by_cases h : U.Nonempty
      case neg =>
        have e : walk U d (a+1) = ∅ := by
          ext X
          simp [mem_walk,not_nonempty_iff_eq_empty.mp h]
        simp only [e,weight,sum_empty]; positivity
      obtain ⟨x,hx,hmin⟩ := exists_min_image U Fin.val h
      let V := U.erase x
      let A := walk V d a
      let B := walk V d (a+d)
      have sub : walk U d (a+1) ⊆ A ∪ B.image (insert x) := by
        intro X hX
        obtain ⟨hs,z,hz,he⟩ := mem_walk.mp hX
        have pos : 0 < (U ∩ front n z).card := by omega
        obtain ⟨y,hy⟩ := card_pos.mp pos
        have xf := mem_front.mpr ((hmin y (mem_inter.mp hy).1).trans_lt
          (mem_front.mp (mem_inter.mp hy).2))
        have cut (W : PointSet n) (h : x ∈ W) :
            (W ∩ front n z).card = (W.erase x ∩ front n z).card + 1 := by
          rw [show W.erase x ∩ front n z = (W ∩ front n z).erase x by ext; simp,
            card_erase_add_one (mem_inter.mpr ⟨h,xf⟩)]
        rw [cut U hx] at he
        by_cases e : x ∈ X
        · rw [cut X e,Nat.mul_add,Nat.mul_one] at he
          exact mem_union_right _ (mem_image.mpr ⟨X.erase x,mem_walk.mpr
            ⟨erase_subset_erase _ hs,z,hz,by unfold V; omega⟩,insert_erase e⟩)
        exact mem_union_left _ (mem_walk.mpr ⟨fun i hi => mem_erase.mpr
          ⟨by rintro rfl; contradiction,hs hi⟩,z,hz,by unfold V; omega⟩)
      have out (X) (hx : X ∈ B) : x ∉ X := fun h => (notMem_erase x U) ((mem_walk.mp hx).1 h)
      have eq : weight w (B.image (insert x)) = w*weight w B := by
        unfold weight
        rw [sum_image (by
          intro X hX Y hY e
          simpa [erase_insert (out X hX),erase_insert (out Y hY)] using congrArg (·.erase x) e),mul_sum]
        exact sum_congr rfl fun X hX => by rw [card_insert_of_notMem (out _ hX),pow_succ']
      have split : weight w (A ∪ B.image (insert x)) ≤ weight w A + weight w (B.image (insert x)) := by
        apply le_trans (le_add_of_nonneg_right (nonneg hw (A ∩ B.image (insert x))))
        exact le_of_eq sum_union_inter
      rw [eq] at split
      apply le_trans ((mono hw sub).trans split)
      apply le_trans (add_le_add (ih V (erase_ssubset hx) a)
        (mul_le_mul_of_nonneg_left (ih V (erase_ssubset hx) (a+d)) hw.le))
      rw [show U.card = V.card+1 from (card_erase_add_one hx).symm,pow_add b,pow_succ,pow_succ]
      linarith only [mul_le_mul_of_nonneg_left step (show 0 ≤ (1+w)^V.card*b^a by positivity)]
end EF.Tail
