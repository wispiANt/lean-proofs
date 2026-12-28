module

public import Joined.Location.Contraction
public import Joined.Location.DeletionOrder
public import Joined.Location.EndPlacement

@[expose] public section

namespace Window.Location

open Finset

theorem insert_at_antitone {M : ℕ} (i : Fin M) :
    Antitone (fun x : Fin (M+1) => x.succAbove i) := by
  intro x y hxy
  change y.succAbove i ≤ x.succAbove i
  by_cases hy : i.castSucc < y
  · rw [Fin.succAbove_of_castSucc_lt _ _ hy]
    by_cases hx : i.castSucc < x
    · rw [Fin.succAbove_of_castSucc_lt _ _ hx]
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hx)]
      show i.val ≤ i.val+1
      omega
  · have hx := hxy.trans (le_of_not_gt hy)
    rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hy),Fin.succAbove_of_le_castSucc _ _ hx]

theorem insertion_shifted_test {M d : ℕ} (g : Test (M+1)) (hg : ShiftedTest (d := d) g)
    (i : Fin (M+1)) :
    ShiftedTest (d := d) (fun X => g (X.map i.succAboveEmb)) := by
  constructor
  · intro X hX
    apply hg.1
    rw [mem_slice,card_map,mem_slice.mp hX]
  · intro X hX x hx y hy hxy
    have hmem : X.map i.succAboveEmb ∈ slice (M+1) d := by rw [mem_slice,card_map,mem_slice.mp hX]
    have hxx : i.succAbove x ∈ X.map i.succAboveEmb :=
      mem_map.mpr ⟨x,hx,rfl⟩
    have hyy : i.succAbove y ∉ X.map i.succAboveEmb := by simpa using hy
    have hlt := (Fin.succAboveOrderEmb i).strictMono hxy
    have h := hg.2 _ hmem _ hxx _ hyy hlt
    simpa only [rightShift, Finset.map_insert, Finset.map_erase, Fin.coe_succAboveEmb] using h

/-- Inserting one zero in a fixed position preserves shiftedness. The
uniform mixture over any nonempty set of positions preserves it as well. -/
theorem prefix_contraction_shifted {M d : ℕ} (g : Test (M+1)) (hg : ShiftedTest (d := d) g)
    (I : Finset (Fin (M+1))) (hI : I.Nonempty) :
    ShiftedTest (d := d) (prefixContraction I g) := by
  have hN : (0:ℝ) < I.card := by exact_mod_cast hI.card_pos
  constructor
  · intro X hX
    unfold prefixContraction
    refine ⟨div_nonneg (sum_nonneg (fun j hj => (insertion_shifted_test g hg j).1 X hX |>.1))
      hN.le,(div_le_one hN).mpr ?_⟩
    calc
      _ ≤ ∑ _ ∈ I, (1:ℝ) := sum_le_sum fun j hj => (insertion_shifted_test g hg j).1 X hX |>.2
      _ = _ := by simp
  · intro X hX x hx y hy hxy
    unfold prefixContraction
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun j hj => (insertion_shifted_test g hg j).2 X hX x hx y hy hxy) hN.le

/-- Earlier fixed zero insertion is pointwise better for a shifted test. -/
theorem insertion_position_gain {M d : ℕ} (g : Test (M+1)) (hg : ShiftedTest (d := d) g)
    (X : Row M) (hX : X ∈ slice M d) :
    Antitone (fun i : Fin (M+1) => g (X.map i.succAboveEmb)) := by
  intro i j hij
  let R := X.orderEmbOfFin (mem_slice.mp hX)
  let f (k : Fin d) := j.succAbove (R k)
  let e (k : Fin d) := i.succAbove (R k)
  have hF : StrictMono f := (Fin.succAboveOrderEmb j).strictMono.comp R.strictMono
  have hE : StrictMono e := (Fin.succAboveOrderEmb i).strictMono.comp R.strictMono
  have h := shifted_test_monotone_ordered g hg f e hF hE (fun k => insert_at_antitone (R k) hij)
  have hMap (x : Fin (M+1)) : univ.image (fun k => x.succAbove (R k)) = X.map x.succAboveEmb := by
    rw [← image_orderEmbOfFin_univ X (mem_slice.mp hX)]
    simp only [map_eq_image, image_image, Fin.coe_succAboveEmb]
    rfl
  rw [show univ.image f = X.map j.succAboveEmb from hMap j,
    show univ.image e = X.map i.succAboveEmb from hMap i] at h
  exact h

end Window.Location
