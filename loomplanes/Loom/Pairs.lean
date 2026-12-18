module
public import Loom.Defs

@[expose] public section
namespace Loom
open Finset
variable {V : Type} [DecidableEq V] {m : ℕ}

theorem weighted_load [Fintype V] (H : Family V) (w : Finset V → ℝ) (f : V → ℝ) :
    ∑ e ∈ H, w e * ∑ v ∈ e, f v = ∑ v, load H w v * f v := by
  unfold load
  simp_rw [sum_mul]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun e _ => ?_
  simp [mul_sum, ite_mul]

noncomputable def pairMass (H : Fin m → Family V) (w : Fin m → Finset V → ℝ)
    (v u : V) : ℝ :=
  ∑ i, ∑ e ∈ H i, if v ∈ e ∧ u ∈ e ∧ v ≠ u then w i e else 0

noncomputable def edgeMass (M : V → V → ℝ) (e : Finset V) : ℝ :=
  ∑ v ∈ e, ∑ u ∈ e, if v ≠ u then M v u else 0

variable (H : Fin m → Family V) (w : Fin m → Finset V → ℝ)

theorem pairMass_symm (v u : V) : pairMass H w v u = pairMass H w u v := by
  unfold pairMass
  simp [ne_comm, and_left_comm]

theorem pairMass_diag (v : V) : pairMass H w v v = 0 := by simp [pairMass]

theorem pairMass_nonneg (hw : ∀ i, ∀ e ∈ H i, 0 ≤ w i e) (v u : V) :
    0 ≤ pairMass H w v u := by
  refine sum_nonneg fun i _ => sum_nonneg fun e he => ?_
  split
  · exact hw i e he
  exact le_rfl

variable [Fintype V]

theorem pairMass_row {r : ℕ} (hs : System r H) (v : V) :
    ∑ u, pairMass H w v u = ((r : ℝ)-1)*∑ i, load (H i) (w i) v := by
  unfold pairMass load
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e he => ?_
  by_cases hv : v ∈ e
  · have h : univ.filter (fun u => v ∈ e ∧ u ∈ e ∧ v ≠ u) = e.erase v := by
      ext u
      simp [hv,ne_comm,and_comm]
    rw [← sum_filter, h, sum_const, nsmul_eq_mul, card_erase_of_mem hv, hs.1 i e he,
      Nat.cast_sub (by rw [← hs.1 i e he]; exact card_pos.mpr ⟨v,hv⟩), Nat.cast_one, ite_eq_left hv]
  simp [hv]

theorem pairMass_sum (M : V → V → ℝ) :
    ∑ i, ∑ e ∈ H i, w i e * edgeMass M e = ∑ v, ∑ u, pairMass H w v u * M v u := by
  unfold pairMass
  simp_rw [sum_mul]
  simp_rw [sum_comm (γ := V) (α := Fin m)]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [sum_comm (γ := V) (α := Finset V)]
  refine sum_congr rfl fun e _ => ?_
  simp [edgeMass, mul_sum, ite_mul, mul_ite, ite_and]

theorem pairMass_energy :
    ∑ i, ∑ e ∈ H i, w i e * edgeMass (pairMass H w) e =
      ∑ v, ∑ u, pairMass H w v u ^ 2 := by
  simpa [sq] using pairMass_sum H w (pairMass H w)

omit [Fintype V] in
theorem edgeMass_formula (e : Finset V) :
    edgeMass (pairMass H w) e =
      ∑ i, ∑ g ∈ H i, w i g * ((e ∩ g).card : ℝ) * (((e ∩ g).card : ℝ) - 1) := by
  have aux (v u : V) :
      (if v ≠ u then pairMass H w v u else 0) = pairMass H w v u := by
    by_cases h : v = u
    · simp [h, pairMass_diag]
    simp [h]
  unfold edgeMass
  simp_rw [aux, pairMass, sum_comm (γ := V) (α := Fin m)]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [sum_comm (γ := V) (α := Finset V)]
  refine sum_congr rfl fun g _ => ?_
  have row (v : V) (hv : v ∈ e) :
      (∑ u ∈ e, if v ∈ g ∧ u ∈ g ∧ v ≠ u then w i g else 0) =
        if v ∈ g then (((e ∩ g).card : ℝ)-1)*w i g else 0 := by
    by_cases h : v ∈ g
    · have hmem := mem_inter.mpr ⟨hv,h⟩
      have hf : e.filter (fun u => v ∈ g ∧ u ∈ g ∧ v ≠ u) = (e ∩ g).erase v := by
        ext u
        simp [h, ne_comm, and_comm, and_left_comm]
      rw [← sum_filter, hf, sum_const, nsmul_eq_mul, card_erase_of_mem hmem,
        Nat.cast_sub (card_pos.mpr ⟨v,hmem⟩), Nat.cast_one, ite_eq_left h]
    simp [h]
  rw [sum_congr rfl row, ← sum_filter, show e.filter (· ∈ g) = e ∩ g by ext; simp,
    sum_const, nsmul_eq_mul]
  ring

noncomputable def edgeDefect (i : Fin m) (e : Finset V) : ℝ :=
  ∑ v ∈ e, (1-load (H i) (w i) v)

/-- Sum the right side of (4). The correction β equals δ on exact edges
and vanishes elsewhere. The parameter r occurs only as a coefficient. -/
theorem upper_total {r A t : ℝ} (a : V → ℝ) (β : Fin m → Finset V → ℝ)
    (hmean : ∀ v, ∑ i, load (H i) (w i) v = m * a v)
    (ht : ∀ i, ∑ e ∈ H i, w i e = t) :
    let S := ∑ i, ∑ v, load (H i) (w i) v*(1-load (H i) (w i) v)
    let D := ∑ v, a v*(1-a v)
    let B := ∑ i, ∑ e ∈ H i, w i e * β i e
    ∑ i, ∑ e ∈ H i, w i e * (A - (r-3)*edgeDefect H w i e -
       2*(∑ j, edgeDefect H w j e) + 2*β i e) =
      m*t*A - 2*(m : ℝ)^2*D - (r-3)*S + 2*B := by
  intro S D B
  have self : ∑ i, ∑ e ∈ H i, w i e * edgeDefect H w i e = S :=
    sum_congr rfl fun i _ => weighted_load _ _ _
  have per (i : Fin m) : ∑ e ∈ H i, w i e * ∑ j, edgeDefect H w j e =
      ∑ v, load (H i) (w i) v * ∑ j, (1-load (H j) (w j) v) := by
    simp_rw [mul_sum]
    rw [sum_comm, sum_comm (γ := V) (α := Fin m)]
    exact sum_congr rfl fun j _ => weighted_load _ _ _
  have all : ∑ i, ∑ e ∈ H i, w i e * ∑ j, edgeDefect H w j e = (m : ℝ)^2*D := by
    simp_rw [per]
    unfold D
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_mul, hmean, sum_sub_distrib, hmean, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have mass : ∑ i, ∑ e ∈ H i, w i e * A = m*t*A := by
    simp_rw [← sum_mul, ht]
    simp [mul_assoc]
  simp only [mul_add, mul_sub, mul_left_comm (w _ _) (r-3), mul_left_comm (w _ _) 2,
    sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [mass, self, all]
  unfold B
  ring

/-- Upper bound (5) with pointwise equality on all positive edges when tight. -/
theorem upper_moment {r A t : ℝ} (a : V → ℝ) (β : Fin m → Finset V → ℝ)
    (hmean : ∀ v, ∑ i, load (H i) (w i) v = m * a v)
    (ht : ∀ i, ∑ e ∈ H i, w i e = t)
    (hw : ∀ i, ∀ e ∈ H i, 0 ≤ w i e)
    (hbound : ∀ i, ∀ e ∈ H i, edgeMass (pairMass H w) e ≤
      A - (r-3)*edgeDefect H w i e - 2*(∑ j, edgeDefect H w j e) + 2*β i e) :
    let S := ∑ i, ∑ v, load (H i) (w i) v*(1-load (H i) (w i) v)
    let D := ∑ v, a v*(1-a v)
    let B := ∑ i, ∑ e ∈ H i, w i e * β i e
    let E := ∑ v, ∑ u, pairMass H w v u ^ 2
    let U := m*t*A - 2*(m : ℝ)^2*D - (r-3)*S + 2*B
    E ≤ U ∧ (U ≤ E → ∀ i, ∀ e ∈ H i, 0 < w i e → edgeMass (pairMass H w) e =
      A - (r-3)*edgeDefect H w i e - 2*(∑ j, edgeDefect H w j e) + 2*β i e) := by
  intro S D B E U
  let G (i : Fin m) (e : Finset V) :=
    A - (r-3)*edgeDefect H w i e - 2*(∑ j, edgeDefect H w j e) + 2*β i e
  have cmp (i : Fin m) (e : Finset V) (he : e ∈ H i) :
      w i e * edgeMass (pairMass H w) e ≤ w i e * G i e :=
    mul_le_mul_of_nonneg_left (hbound i e he) (hw i e he)
  have per (i : Fin m) (_ : i ∈ univ) :
      ∑ e ∈ H i, w i e * edgeMass (pairMass H w) e ≤ ∑ e ∈ H i, w i e * G i e :=
    sum_le_sum (cmp i)
  have hU : ∑ i, ∑ e ∈ H i, w i e * G i e = U :=
    upper_total H w a β hmean ht
  have hE : ∑ i, ∑ e ∈ H i, w i e * edgeMass (pairMass H w) e = E := pairMass_energy H w
  rw [← hE, ← hU]
  refine ⟨sum_le_sum per, fun h i e he hp => ?_⟩
  have eq := (sum_eq_sum_iff_of_le per).mp (le_antisymm (sum_le_sum per) h) i (mem_univ i)
  exact mul_left_cancel₀ hp.ne' ((sum_eq_sum_iff_of_le (cmp i)).mp eq e he)

end Loom
