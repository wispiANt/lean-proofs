module

public import KneserGrundy.PivotWedge

/-! # Opposite pivots decrease the common upper shadow -/

@[expose] public noncomputable section

namespace KneserGrundy.Pivot

open exteriorPower Finset Module Submodule

variable {n k l u : ℕ} {L R : Finset (Pt n)}

theorem off_support {x : E n k} (hx : x ∈ space k L) :
    ∀ a : D n k, a ∉ indices k L → (e n k).equivFun x a = 0 := by
  intro a ha
  rw [Basis.equivFun_apply]
  by_contra h
  exact ha ((e n k).mem_span_image.mp hx (Finsupp.mem_support_iff.mpr h))

theorem card_common (u : ℕ) (L R : Finset (Pt n)) :
    (indices u (upper u L) ∩ indices u (upper u R)).card = (common u L R).card := by
  have he : indices u (upper u L) ∩ indices u (upper u R) = indices u (common u L R) := by
    ext s
    simp only [common, mem_inter, mem_indices]
  rw [he]
  exact card_indices fun _ hs => (mem_upper.mp (mem_inter.mp hs).1).1

def rev (a : Pt n) : (Colex (Pt n))ᵒᵈ := OrderDual.toDual (toColex a)

theorem pairing_bound {g h : V n →ₗ[ℚ] V n}
    (hg : Function.Injective g) (hh : Function.Injective h)
    (pair : ∀ x y : E n (k+l), (Pairing.dot n).exteriorPower (k+l)
      (exteriorPower.map (k+l) g x) (exteriorPower.map (k+l) h y) =
        (Pairing.dot n).exteriorPower (k+l) x y) :
    (common (k+l) (family toColex (moved k L g)) (family rev (moved k R h))).card ≤
      (common (k+l) L R).card := by
  let A := family toColex (moved k L g)
  let B := family rev (moved k R h)
  let S := indices (k+l) (upper (k+l) A) ∩ indices (k+l) (upper (k+l) B)
  let U := indices (k+l) (upper (k+l) L)
  let T := indices (k+l) (upper (k+l) R)
  let I := ↥S
  let J := ↥(U ∩ T)
  let pos : I → D n (k+l) := Subtype.val
  have left (i : I) : ∃ x ∈ space (k+l) (upper (k+l) L),
      Leads toColex (exteriorPower.map (k+l) g x) (pos i) :=
    lift_upper extend_colex hg ((mem_indices _ _).mp (mem_inter.mp i.property).1)
  have right (i : I) : ∃ x ∈ space (k+l) (upper (k+l) R),
      Leads rev (exteriorPower.map (k+l) h x) (pos i) :=
    lift_upper (fun a c b ha hc => extend_colex c a b hc ha) hh
      ((mem_indices _ _).mp (mem_inter.mp i.property).2)
  choose x hx lx using left
  choose y hy ly using right
  let z := (e n (k+l)).equivFun
  let X := fun i => z (exteriorPower.map (k+l) g (x i))
  let Y := fun i => z (exteriorPower.map (k+l) h (y i))
  let p := fun (i : I) (d : J) => z (x i) d.val
  let q := fun (i : I) (d : J) => z (y i) d.val
  have dot (i j : I) : X i ⬝ᵥ Y j = p i ⬝ᵥ q j := by
    have H := pair (x i) (y j)
    rw [Pairing.exterior_dot, Pairing.exterior_dot] at H
    exact H.trans (Pairing.restrict_dot U T _ _ (off_support (hx i)) (off_support (hy j)))
  rw [← card_common, ← card_common (k+l) L R, ← Fintype.card_coe, ← Fintype.card_coe]
  let : LinearOrder (D n (k+l)) :=
    LinearOrder.lift' (fun a => toColex a.val) (fun _ _ h => Subtype.ext (toColex.injective h))
  let : LinearOrder I := LinearOrder.lift' pos Subtype.val_injective
  exact Pairing.common_bound pos (fun _ _ h => h) X Y p q dot
    (fun i d hd => (lx i).2 d hd) (fun i d hd => (ly i).2 d hd)
    (fun i => (lx i).1) (fun i => (ly i).1)


def tuple (t : Fin n → ℚ) (a : D n k) : Fin k → ℚ :=
  t ∘ Set.powersetCard.ofFinEmbEquiv.symm a

theorem moved_basis (t : Fin n → ℚ) (a : D n k) :
    exteriorPower.map k (Matrix.toLin' (Matrix.vandermonde t).transpose) (e n k a) =
      ιMulti ℚ k (Pairing.moment n ∘ tuple t a) := by
  rw [e, basis_apply, ιMulti_family, map_apply_ιMulti]
  congr 1
  funext i
  simp only [Function.comp_apply, Pi.basisFun_apply, Pairing.moment_column, tuple]

theorem moved_projection (hm : k+l ≤ n) (t : Fin n → ℚ) {I : Type*} [LinearOrder I]
    (a : I → D n k) (cover : ∀ s ∈ L, ∃ i, (a i).val = s) (b : I → Fin l → ℚ)
    (diag : ∀ i, Function.Injective (Fin.append (tuple t (a i)) (b i)))
    (cross : ∀ i j, i < j → ¬ Function.Injective (Fin.append (tuple t (a i)) (b j))) :
    Set.InjOn (exteriorPower.map k (Pairing.truncate hm))
      (moved k L (Matrix.toLin' (Matrix.vandermonde t).transpose)) := by
  apply (Pairing.projection_injOn hm (fun i => tuple t (a i)) b diag cross).mono
  rw [moved, space, map_span]
  apply span_mono
  rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩
  obtain ⟨i,hi⟩ := cover s.val ((mem_indices _ _).mp hs)
  refine ⟨i,?_⟩
  rw [moved_basis, ← show a i = s from Subtype.ext hi]

/-- Pivot reduction for uniform families with a triangular system of partners on the left.
The partners can use parameters outside the original `n` points. -/
theorem reduce (hm : k+k ≤ n) (hL : ∀ s ∈ L, s.card = k) (hR : ∀ s ∈ R, s.card = k)
    (t : Fin n → ℚ) (ht : Function.Injective t) {I : Type*} [LinearOrder I]
    (a : I → D n k) (cover : ∀ s ∈ L, ∃ i, (a i).val = s) (b : I → Fin k → ℚ)
    (diag : ∀ i, Function.Injective (Fin.append (tuple t (a i)) (b i)))
    (cross : ∀ i j, i < j → ¬ Function.Injective (Fin.append (tuple t (a i)) (b j))) :
    ∃ L' R' : Finset (Pt n),
      (∀ s ∈ L', s.card = k) ∧ (∀ s ∈ R', s.card = k) ∧
      L'.card = L.card ∧ R'.card = R.card ∧
      (∀ s ∈ L', ∀ i ∈ s, i.val < k+k) ∧
      (common (k+k) L' R').card ≤ (common (k+k) L R).card := by
  let M := Matrix.vandermonde t
  let g := Matrix.toLin' M.transpose
  let h := Matrix.toLin' M⁻¹
  have hm' : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr ht))
  have hg : Function.Injective g :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_transpose M).mpr hm')
  have hh : Function.Injective h :=
    Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr hm')
  refine ⟨family toColex (moved k L g), family rev (moved k R h), uniform, uniform, ?_, ?_,
    confined hm (moved_projection hm t a cover b diag cross),
    pairing_bound hg hh (Pairing.preserve_moment t ht (k+k))⟩
  · rw [family_card toColex toColex.injective, moved_dim hL hg]
  · rw [family_card rev (OrderDual.toDual.injective.comp toColex.injective), moved_dim hR hh]

end KneserGrundy.Pivot
