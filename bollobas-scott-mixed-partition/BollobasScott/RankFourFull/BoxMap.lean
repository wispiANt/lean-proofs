module

public import BollobasScott.RankFourFull.Box.apply_cubical_sperner
public import BollobasScott.RankFourFull.Interface

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
set_option maxHeartbeats 3200000

/-- Affine change of coordinates from the cubical fixed-point theorem.
The equivalence with Fin (card V) needs no nonempty index assumption. -/
theorem closed_box (V : Type) [Fintype V] : BoxProperty V := by
  intro M pos F cont maps
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let down := fun (x : @unit_cube n) (i : V) => 2*M*x.val (e i)-M
  let up := fun (y : V → ℝ) (j : Fin n) => (y (e.symm j)+M)/(2*M)
  have inside (x : @unit_cube n) : down x ∈ scoreBox V M := by
    constructor
    · intro i
      change -M ≤ 2*M*x.val (e i)-M
      linarith only [mul_nonneg pos.le (show 0 ≤ x.val (e i) from x.property.1 (e i))]
    · intro i
      change 2*M*x.val (e i)-M ≤ M
      linarith only [mul_le_mul_of_nonneg_left
        (show x.val (e i) ≤ 1 from x.property.2 (e i)) pos.le]
  have cube (y) (hy : y ∈ scoreBox V M) : up y ∈ @unit_cube n := by
    constructor
    · intro j
      change 0 ≤ (y (e.symm j)+M)/(2*M)
      have h : -M ≤ y (e.symm j) := hy.1 _
      exact div_nonneg (by linarith) (by positivity)
    · intro j
      change (y (e.symm j)+M)/(2*M) ≤ 1
      have h : y (e.symm j) ≤ M := hy.2 _
      rw [div_le_iff₀ (by positivity)]
      linarith
  have cd : Continuous down := continuous_pi fun i =>
    (continuous_const.mul ((continuous_apply (e i)).comp continuous_subtype_val)).sub
      continuous_const
  have cu : Continuous up := by unfold up; fun_prop
  let g : C(@unit_cube n, @unit_cube n) :=
    ⟨fun x => ⟨up (F (down x)),cube _ (maps (inside x))⟩,
     (cu.comp (cont.comp_continuous cd inside)).subtype_mk _⟩
  obtain ⟨x,hx⟩ := fixed_point_unit_cube g
  refine ⟨down x,inside x,?_⟩
  funext i
  have p := congrArg (fun y : @unit_cube n => y.val (e i)) hx
  change (F (down x) (e.symm (e i)) + M)/(2*M) = x.val (e i) at p
  rw [e.symm_apply_apply,div_eq_iff (by positivity)] at p
  change F (down x) i = 2*M*x.val (e i)-M
  linarith only [p]

end
end BollobasScott.RankFour.Full
