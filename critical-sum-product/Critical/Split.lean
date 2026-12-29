module
public import Critical.Large

@[expose] public section
noncomputable section
open EF Finset CrossMany
namespace Critical
variable {r k l : ℕ}

def glue (A : PointSet k) (B : PointSet l) : PointSet (k+l) :=
  A.map (Fin.castAddEmb l) ∪ B.map (Fin.natAddEmb k)

theorem sep (i : Fin k) (j : Fin l) : Fin.castAdd l i ≠ Fin.natAdd k j := by
  intro h
  have a := congrArg Fin.val h
  simp at a
  omega

@[simp] theorem mem_left (A : PointSet k) (B : PointSet l) (i : Fin k) :
    Fin.castAdd l i ∈ glue A B ↔ i ∈ A := by
  simp [glue,mem_map,fun (j : Fin l) => (sep i j).symm]

@[simp] theorem mem_right (A : PointSet k) (B : PointSet l) (i : Fin l) :
    Fin.natAdd k i ∈ glue A B ↔ i ∈ B := by
  simp [glue,mem_map,sep]

@[simp] theorem glue_card (A : PointSet k) (B : PointSet l) :
    (glue A B).card = A.card+B.card := by
  unfold glue
  rw [card_union_of_disjoint,card_map,card_map]
  apply disjoint_left.mpr
  intro x h g
  obtain ⟨i,_,rfl⟩ := mem_map.mp h
  obtain ⟨j,_,e⟩ := mem_map.mp g
  exact sep i j e.symm

def front (l : ℕ) (Y : PointSet (k+l)) := univ.filter fun i : Fin k => Fin.castAdd l i ∈ Y
def back (k : ℕ) {l : ℕ} (Y : PointSet (k+l)) := univ.filter fun i : Fin l => Fin.natAdd k i ∈ Y

@[simp] theorem front_glue (A : PointSet k) (B : PointSet l) : front l (glue A B) = A := by
  ext; simp [front]
@[simp] theorem back_glue (A : PointSet k) (B : PointSet l) : back k (glue A B) = B := by
  ext; simp [back]
@[simp] theorem glue_split (Y : PointSet (k+l)) : glue (front l Y) (back k Y) = Y := by
  ext i; induction i using Fin.addCases <;> simp [front,back]

theorem omissions_split (Y : PointSet (k+l)) : glue (head l Y) (tail k Y) = Yᶜ := by
  ext i; induction i using Fin.addCases <;> simp [head,tail]

theorem glue_biUnion (A : Fin r → PointSet k) (B : Fin r → PointSet l) :
    univ.biUnion (fun i => glue (A i) (B i)) = glue (univ.biUnion A) (univ.biUnion B) := by
  ext i; induction i using Fin.addCases <;> simp

def joinEquiv (k l : ℕ) : PointSet k × PointSet l ≃ PointSet (k+l) where
  toFun a := glue a.1 a.2
  invFun Y := (front l Y,back k Y)
  left_inv a := by simp
  right_inv := glue_split

def atomMass (q : ℝ) (A : PointSet k) := q^A.card * (1-q)^(k-A.card)

theorem wt_glue (q : ℝ) (A : PointSet k) (B : PointSet l) :
    atomMass q (glue A B) = atomMass q A * atomMass q B := by
  have a := card_le_univ A
  have b := card_le_univ B
  simp only [Fintype.card_fin] at a b
  rw [atomMass,atomMass,atomMass,glue_card,show k+l-(A.card+B.card) = k-A.card+(l-B.card) by omega,pow_add,pow_add]
  ring

def fiber (D : Family (k+l)) (A : PointSet k) : Family l :=
  univ.filter fun B => glue A B ∈ D

@[simp] theorem mem_fiber (D : Family (k+l)) (A : PointSet k) (B : PointSet l) :
    B ∈ fiber D A ↔ glue A B ∈ D := by simp [fiber]

theorem sum_split (q : ℝ) (f : PointSet (k+l) → ℝ) :
    ∑ Y, atomMass q Y * f Y = ∑ A : PointSet k, atomMass q A * ∑ B : PointSet l, atomMass q B * f (glue A B) := by
  rw [← Equiv.sum_comp (joinEquiv k l),Fintype.sum_prod_type]
  simp only [joinEquiv,Equiv.coe_fn_mk,wt_glue,mul_sum,mul_assoc]

theorem mass_split (q : ℝ) (D : Family (k+l)) :
    μ q D = ∑ A : PointSet k, atomMass q A * μ q (fiber D A) := by
  have e := sum_split (k := k) (l := l) q (fun Y => if Y ∈ D then 1 else 0)
  simpa [μ,atomMass,fiber,mul_ite,← sum_filter] using e

end Critical
