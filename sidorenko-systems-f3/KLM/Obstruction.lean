module

public import KLM.Certificate
public import KLM.System

@[expose] public section

noncomputable section
namespace KLM.Connected
open Finset Test
open scoped Classical

abbrev Pair := B × C
abbrev Samples := (Pair → F × F) × Six
def input (q : Samples) : I → D
  | (i,none,b) =>
    let p := q.2
    let x : B → F × F := ![(p.1,p.2.1),(p.2.2.1,p.2.2.2.1),(p.2.2.2.2.1,p.2.2.2.2.2)]
    point (if b then (x i).1 else (x i).2)
  | (i,some j,b) => point (if b then (q.1 (i,j)).1 else (q.1 (i,j)).2)

lemma input_inj : Function.Injective input := by
  intro p q h
  apply Prod.ext
  · funext ij
    rcases ij with ⟨i,j⟩
    exact Prod.ext (point_inj (congrFun h (i,some j,true)))
      (point_inj (congrFun h (i,some j,false)))
  · exact Prod.ext (point_inj (congrFun h (0,none,true)))
      (Prod.ext (point_inj (congrFun h (0,none,false)))
      (Prod.ext (point_inj (congrFun h (1,none,true)))
      (Prod.ext (point_inj (congrFun h (1,none,false)))
      (Prod.ext (point_inj (congrFun h (2,none,true)))
        (point_inj (congrFun h (2,none,false)))))))

def testSet : Finset (Space 2) := univ.image point
lemma test_size : testSet.card = 3 := by rw [testSet,card_image_of_injective _ point_inj,card_univ,ZMod.card]

lemma sample (q : Samples) (i : I) : input q i ∈ testSet := by
  rcases i with ⟨i,_|j,b⟩ <;> exact mem_image.mpr ⟨_,mem_univ _,rfl⟩

def root : I → F
  | (i,none,true) => if i = 0 then 1 else 0
  | _ => 0

lemma root_out : ¬ P root := by simp [equations,total,diff,root]

def axis (k : Pair) : I → F
  | (i,some j,true) => if k = (i,j) then 1 else 0
  | _ => 0

def xsum (x : I → F) := ∑ i : B, (x (i,none,true) + x (i,none,false))
def rep (x : I → F) :=
  xsum x • root + ∑ k : Pair, diff x k.1 k.2 • axis k

lemma residual (x : I → F) : P (x - rep x) := by
  have d (i j) : diff (x-rep x) i j = 0 := by
    simp [diff,rep,root,Finset.sum_apply,axis,mul_ite]
  rw [equations]
  simp only [total,d,add_zero]
  simp [rep,root,axis,Finset.sum_apply,mul_ite,sum_sub_distrib,sum_add_distrib,xsum]

variable {J : Type} [Fintype J] (e : J ≃ I) (L : (J → F) →ₗ[F] F)

def pull : (I → F) →ₗ[F] F where
  toFun x := L (x ∘ e)
  map_add' x y := L.map_add (x ∘ e) (y ∘ e)
  map_smul' a x := L.map_smul a (x ∘ e)

lemma bad (ann : ∀ x, P x → pull e L x = 0) (hb : pull e L root ≠ 0) :
    ¬ Sidorenko (fun x => L x = 0) 1 := by
  let l := pull e L
  let c (k : Pair) := (l root)⁻¹ * l (axis k)
  have formula (x : I → F) : l x = l root *
      (xsum x + ∑ k : Pair, c k * diff x k.1 k.2) := by
    have h : l (x - rep x) = 0 := ann _ (residual x)
    rw [map_sub,sub_eq_zero,rep,map_add,map_smul,map_sum] at h
    rw [h,mul_add,mul_sum]
    apply congrArg₂ (· + ·)
    · exact mul_comm _ _
    · apply sum_congr rfl; intro k _
      rw [map_smul,smul_eq_mul]
      have nz : l root ≠ 0 := hb
      unfold c; rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ nz,one_mul,mul_comm]
  let val (q : Samples) := sixSum q.2 (offset univ c q.1)
  have eval (q : Samples) (j : Fin 2) :
      L (fun i => input q (e i) j) = l root * val q j := by
    change l (fun i => input q i j) = _
    rw [formula]
    apply congrArg (l root * ·)
    simp only [val,sixSum,offset,Finset.sum_apply,step,Pi.add_apply,Pi.smul_apply,
      Pi.sub_apply,smul_eq_mul,xsum,Fin.sum_univ_succ,diff,input]
    simp
    ring
  let f (q : Samples) (i : J) : ↥testSet := ⟨input q (e i),sample _ _⟩
  have inj : Function.Injective f := by
    intro x y he
    apply input_inj
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrArg Subtype.val (congrFun he j)
  have cj : Fintype.card J = 36 := (Fintype.card_congr e).trans num_vars
  have cs : Fintype.card Samples = 3^36 := by
    simp [Samples,Pair,Six,F,B,C,ZMod.card]
  let E := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [cs,Fintype.card_fun,Fintype.card_coe,test_size,cj]⟩)
  let A := Solutions (fun x => L x = 0) testSet
  have cnt : (#A : ℚ) = ∑ q, (bump (val q) : ℚ) := by
    unfold A Solutions
    rw [card_filter,Nat.cast_sum,← Equiv.sum_comp E]
    apply sum_congr rfl
    intro q _
    have hh : (∀ j, L (fun i => (E q i).val j) = 0) ↔
        val q 0 = 0 ∧ val q 1 = 0 := by
      change (∀ j, L (fun i => input q (e i) j) = 0) ↔ _
      have nz : l root ≠ 0 := hb
      simp [eval,nz,Fin.forall_fin_succ]
    simp [hh,bump]
  have h := fails c
  rw [← avg_prod (fun q : Samples => (bump (val q) : ℚ)),avg,← cnt,cs] at h
  intro good
  have lower := good 2 testSet
  rw [test_size,cj,show Fintype.card (Space 2) = 9 by
    simp [Space,F,ZMod.card],pow_one] at lower
  have lower' : (3:ℚ)^36 ≤ (#A:ℚ) * 9 := by exact_mod_cast lower
  norm_num at h
  linarith

theorem no_presentation {E : Type} (e : J ≃ I) (M : E → (J → F) →ₗ[F] F)
    (pres : Presents P e M) : ¬ ∀ r, Sidorenko (fun x => M r x = 0) 1 := by
  intro good
  apply root_out
  apply (pres root).mpr
  intro r
  by_contra h
  exact bad e (M r) (fun x hx => (pres x).mp hx r) h (good r)

end KLM.Connected
