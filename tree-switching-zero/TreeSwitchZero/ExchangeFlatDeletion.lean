module

public import TreeSwitchZero.ExchangeFlatInduction
public import TreeSwitchZero.WedgeSwap

@[expose] public section


/-! Deletion for a determinant of logarithmic differences.
A repeated row gives the identity for the labels of the list. After
multiplication by the inserted linear form the identity is linear in
that form, so it extends to the whole flat. -/
namespace TreeSwitchZero.Residue.Forms.Flat
open Finset Matrix MvPolynomial
noncomputable section
variable {ι R J V : Type} [CommRing R]

lemma del_congr {l : List ι} {f g : List ι → R}
    (h : ∀ j : List ι, j.length + 1 = l.length → f j = g j) : del l f = del l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    rw [del, del, h _ rfl]
    exact congrArg (_ - ·) (ih (fun j hj => h (i :: j) (by simp [hj])))

lemma del_neg (l : List ι) (f : List ι → R) : del l (fun j => -f j) = -del l f := by
  induction l generalizing f with
  | nil => simp [del]
  | cons i l ih =>
    rw [del, del, ih (fun j => f (i :: j))]
    abel

lemma del_zero (l : List ι) : del l (fun _ => (0 : R)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [del, ih, sub_zero]

variable [Fintype J] [DecidableEq J] [IsDomain R] [NeZero (2 : R)] (w : ι → J → R)

lemma adjacent (t : List ι) (a : ι) (l : List ι)
    (e : (t ++ a :: a :: l).length = Fintype.card J) :
    wedge w (t ++ a :: a :: l) = 0 := by
  have h := wedge_swap w t a a l e
  exact (mul_eq_zero.mp (show (2 : R) * wedge w (t ++ a :: a :: l) = 0 by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left (NeZero.ne 2)

lemma repeated (t : List ι) (a : ι) (l : List ι)
    (e : (t ++ a :: l).length = Fintype.card J) (ha : a ∈ l) :
    wedge w (t ++ a :: l) = 0 := by
  induction l generalizing t with
  | nil => simp at ha
  | cons i l ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact adjacent w _ _ _ e
    · rw [wedge_swap w t a i l e]
      simpa using congrArg Neg.neg (ih (t ++ [i]) (by simp at e ⊢; omega) ha)

lemma deletion_mem (t l : List ι) (a : ι)
    (e : (t ++ l).length = Fintype.card J) (ha : a ∈ l) :
    wedge w (t ++ l) = del l (fun j => wedge w (t ++ a :: j)) := by
  induction l generalizing t with
  | nil => simp at ha
  | cons i l ih =>
    rw [del]
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [del_congr (g := fun _ => 0) (fun j hj => adjacent w t a j (by simp at e ⊢; omega)),
        del_zero, sub_zero]
    · rw [repeated w t a l (by simpa using e) ha,
        del_congr (g := fun j => -wedge w (t ++ i :: a :: j))
          (fun j hj => wedge_swap w t a i j (by simp at e ⊢; omega)),
        del_neg, zero_sub, neg_neg]
      simpa using ih (t ++ [i]) (by simp at e ⊢; omega) ha

omit [IsDomain R] [NeZero (2 : R)] in
lemma wedge_row (t l : List ι)
    (e : (t ++ l).length + 1 = Fintype.card J) :
    ∃ F : (J → R) →ₗ[R] R, ∀ a, F (w a) = wedge w (t ++ a :: l) := by
  let u := Fintype.equivFin J
  let i := u.symm ⟨t.length,by simp at e; omega⟩
  have hi : (u i).val = t.length := by simp [i]
  let M : Matrix J J R := wedgeMatrix id (t.map w ++ 0 :: l.map w)
  refine ⟨{ toFun := fun z => (M.updateRow i z).det
            map_add' := det_updateRow_add M i
            map_smul' := fun r z => det_updateRow_smul M i r z }, ?_⟩
  intro a
  apply congrArg Matrix.det
  ext j k
  by_cases h : j = i
  · subst j
    rw [updateRow_self]
    change w a k = (((t ++ a :: l).map w)[(u i).val]?.getD 0) k
    simp [hi]
  rw [updateRow_ne h]
  change ((((t.map w ++ 0 :: l.map w).map id)[(u j).val]?).getD 0) k =
    (((t ++ a :: l).map w)[(u j).val]?.getD 0) k
  simp only [List.map_id, List.map_append, List.map_cons]
  by_cases hs : (u j).val < (t.map w).length
  · rw [List.getElem?_append_left hs, List.getElem?_append_left hs]
  have hn : (u j).val ≠ (t.map w).length := by
    rw [List.length_map]
    exact fun z => h (u.injective (Fin.ext (z.trans hi.symm)))
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
  simp only [List.getElem?_cons, ite_eq_right (show (u j).val - (t.map w).length ≠ 0 by omega)]

variable [DecidableEq V]

def scaled (e : J → V) (q : Pol V) : Pol V →ₗ[ℝ] Vec J V where
  toFun p i := logDeriv (e i) (inc p) - inc p * logarithm (inc q) (e i)
  map_add' x y := by ext i; simp [log_add, add_mul]; ring
  map_smul' c x := by
    ext i
    simp only [RingHom.id_apply, smul_eq_C_mul, map_mul, Pi.smul_apply, real_smul,
      log_product, ← show scalar (V := V) c = inc (C c) from rfl, log_scalar]
    ring

omit [Fintype J] [DecidableEq J] in
lemma scaled_twist (e : J → V) (q : Pol V) (A : ι → Pol V) (a : ι) :
    scaled e q (A a) = inc (A a) • (twist A q a ∘ e) := by
  ext i
  simp only [scaled, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Function.comp_apply,
    twist, Pi.sub_apply, smul_eq_mul, logarithm]
  by_cases hz : inc (A a) = 0
  · simp [hz]
  rw [mul_sub, mul_div_cancel₀ _ hz]

variable (A : ι → Pol V) (e : J → V) (q : Pol V)

omit [DecidableEq V] in
lemma del_linear (l : List ι) (f : ι → List ι → RatFun V)
    (hf : ∀ j : List ι, j.length + 1 = l.length →
      ∃ F : Pol V →ₗ[ℝ] RatFun V, ∀ a, F (A a) = inc (A a) * f a j) :
    ∃ F : Pol V →ₗ[ℝ] RatFun V, ∀ a, F (A a) = inc (A a) * del l (f a) := by
  induction l generalizing f with
  | nil => exact ⟨0, by simp [del]⟩
  | cons i l ih =>
    obtain ⟨F,hF⟩ := hf _ rfl
    obtain ⟨G,hG⟩ := ih (fun a j => f a (i :: j)) (fun j hj => hf _ (by simp [hj]))
    exact ⟨F - G, fun a => by rw [LinearMap.sub_apply, hF, hG, del, mul_sub]⟩

omit [DecidableEq V] in
private lemma two_ne : NeZero (2 : RatFun V) := by
  have h := inc_ne (V := V) (show (2 : Pol V) ≠ 0 by
    intro h
    rw [← one_add_one_eq_two] at h
    have e := congrArg (MvPolynomial.eval (fun _ : V => (0 : ℝ))) h
    rw [map_add, map_one, map_zero] at e
    norm_num at e)
  rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two] at h
  exact ⟨h⟩

attribute [local instance] two_ne

lemma wedge_laws (ha : ∀ i, A i ≠ 0) :
    Laws A (Fintype.card J) (wedge fun i => twist A q i ∘ e) where
  swap := wedge_swap _
  diag := adjacent _
  deletion t l a h hm := by
    let u := fun i => twist A q i ∘ e
    obtain ⟨F,hF⟩ := del_linear A l (fun i j => wedge u (t ++ i :: j)) (by
      intro j hj
      obtain ⟨f,hf⟩ := wedge_row u t j (by simp at h ⊢; omega)
      refine ⟨(f.restrictScalars ℝ).comp (scaled e q), ?_⟩
      intro i
      change f (scaled e q (A i)) = _
      rw [scaled_twist, map_smul, smul_eq_mul, hf])
    have eq : inc (A a) * wedge u (t ++ l) = F (A a) := by
      generalize A a = z at hm ⊢
      induction hm using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, hi, rfl⟩ := hz
        rw [hF, deletion_mem u t l i h hi]
      | zero => simp
      | add _ _ _ _ hx hy => rw [map_add, add_mul, hx, hy, map_add]
      | smul c _ _ hx =>
        rw [smul_eq_C_mul, map_mul, mul_assoc, hx, ← smul_eq_C_mul,
          map_smul, real_smul]
        rfl
    exact mul_left_cancel₀ (inc_ne (ha a)) (eq.trans (hF a))

end
end TreeSwitchZero.Residue.Forms.Flat
