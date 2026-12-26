module
public import KSU
public import KSRectLimit
public import KSStability
@[expose] public section

namespace URect
open Finset KS KSLocal KSAttachment KSRandom KSRect
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V]
variable (S A W : Finset V)

omit [Fintype V] in
theorem key_eq (i j x y : V) :
    U.key i j = U.key x y ↔ (i=x ∧ j=y) ∨ (i=y ∧ j=x) := by
  simp only [U.key,Prod.mk.injEq,min_def,max_def]
  split_ifs <;> grind

def patch (X Y : Finset V) := (X ×ˢ Y).image (fun e => U.key e.1 e.2)

omit [Fintype V] in
@[simp] theorem key_patch {i j : V} {X Y : Finset V} :
    U.key i j ∈ patch X Y ↔ (i ∈ X ∧ j ∈ Y) ∨ (j ∈ X ∧ i ∈ Y) := by
  simp only [patch,mem_image,Prod.exists,mem_product,key_eq]
  grind

def glue (o z u : Finset (V × V)) :=
  mix (patch S A) (mix (patch (univ \ W) W) o z) u

theorem glue_avg (p : ℝ) (g : Finset (V × V) → ℝ) :
    avg p g = avg p (fun o => avg p (fun z =>
      avg p (fun u => g (glue S A W o z u)))) := by
  unfold glue
  let h := fun r => avg p (fun u => g (mix (patch S A) r u))
  change avg p g = avg p (fun o => avg p (fun z => h (mix (patch (univ \ W) W) o z)))
  rw [resample p _ h]
  unfold h
  rw [resample]

def slot : Slots W W ↪ V × V where
  toFun x := U.key x.1.val x.2.val
  inj' := by
    intro x y h
    rcases (key_eq _ _ _ _).mp h with ⟨a,b⟩ | ⟨a,_⟩
    · exact Prod.ext (Subtype.ext a) (Subtype.ext b)
    exact (x.1.property (a.symm ▸ y.2.property)).elim

theorem slot_glue (o z u : Finset (V × V)) (i : V) (hi : i ∉ S ∪ A)
    (j : V) (hj : j ∈ S ∪ A) :
    U.net (glue S A (S ∪ A) o z u) i j ↔
      ((⟨i,hi⟩,⟨j,hj⟩) : Slots (S ∪ A) (S ∪ A)) ∈ proj (slot (S ∪ A)) z := by
  have ne : i ≠ j := by rintro rfl; exact hi hj
  have a : U.key i j ∉ patch S A := by simp only [key_patch]; grind
  have b : U.key i j ∈ patch (univ \ (S ∪ A)) (S ∪ A) :=
    key_patch.mpr (.inl ⟨mem_sdiff.mpr ⟨mem_univ _,hi⟩,hj⟩)
  rw [proj,mem_filter]
  simp [U.net,glue,ne,a,b,slot]

theorem outside_glue (o z u : Finset (V × V)) :
    KS.outside (U.net (glue S A (S ∪ A) o z u)) (S ∪ A) (S ∪ A) =
    KS.outside (U.net o) (S ∪ A) (S ∪ A) := by
  funext i j
  apply propext
  by_cases hi : i ∈ S ∪ A
  · simp [KS.outside,hi]
  by_cases hj : j ∈ S ∪ A
  · simp [KS.outside,hj]
  have a : U.key i j ∉ patch S A := by simp only [key_patch]; grind
  have b : U.key i j ∉ patch (univ \ (S ∪ A)) (S ∪ A) :=
    fun h => (key_patch.mp h).elim (fun t => hj t.2) (fun t => hi t.2)
  simp [KS.outside,U.net,glue,a,b]

def orient (v : V × V) : V × V :=
  if (v.1 ∈ S ∧ v.2 ∈ A ∧ v.2 < v.1) ∨ (v.2 ∈ S ∧ v.1 ∈ A ∧ v.1 < v.2)
  then v.swap else v

def orientMap : V × V ↪ V × V :=
  ⟨orient S A, Function.Involutive.injective (by
    rintro ⟨i,j⟩
    simp only [orient]
    split <;> simp only [Prod.swap_prod_mk]
    split <;> grind)⟩

theorem internal_glue (o z u : Finset (V × V)) (dis : Disjoint S A)
    (h : Internal (U.net (glue S A (S ∪ A) o z u)) S A) :
    Internal (edges (proj (orientMap S A) u)) S A := by
  have from_net (i : V) (hi : i ∈ S) (j : V) (hj : j ∈ A)
      (e : U.net (glue S A (S ∪ A) o z u) i j) : edges (proj (orientMap S A) u) i j := by
    have a : U.key i j ∈ patch S A := key_patch.mpr (.inl ⟨hi,hj⟩)
    have b : U.key i j ∈ u := by simpa [glue,a] using e.2
    have eq : orientMap S A (i,j) = U.key i j := by
      change orient S A (i,j) = _
      simp only [orient,U.key,min_def,max_def]
      split_ifs <;> try simp only [Prod.swap_prod_mk]
      all_goals grind [Finset.disjoint_left]
    exact mem_filter.mpr ⟨mem_univ _,eq.symm ▸ b⟩
  constructor
  · intro i hi
    obtain ⟨v,hv,w,hw,ne,ev,ew⟩ := h.1 i hi
    exact ⟨v,hv,w,hw,ne,from_net i hi v hv ev,from_net i hi w hw ew⟩
  · intro j hj
    obtain ⟨v,hv,w,hw,ne,ev,ew⟩ := h.2 j hj
    exact ⟨v,hv,w,hw,ne,from_net v hv j hj ev,from_net w hw j hj ew⟩

end
end URect
