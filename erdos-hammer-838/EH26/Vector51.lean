module

public import EH26.Basic51

/-! Quantify a finite array by adjoining one scalar at a time. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Local51
open Std Trajectory Cells Cell48 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
variable {K X Y : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K] {A : Params K} {E : X → Env K}
  {G : Y → Env K} {p q : X → Prop} {f g : X → K}

theorem arrayEx {I : Type} (xs : List I) (full : ∀ i, i ∈ xs)
    {p : X → (I → K) → Prop}
    (h : ∀ (Y : Type) (G : Y → Env K) (g : Y → X) (r : Nat → Nat),
      (∀ y, Valued.Reads r (G y) (E (g y))) → ∀ w : Y → I → K,
      (∀ j, Fn A G (fun y => w y j)) → Def A G (fun y => p (g y) (w y))) :
    Def A E (fun x => ∃ w, p x w) := by
  classical
  have aux (is : List I) (Y : Type) (G : Y → Env K) (g : Y → X) (r : Nat → Nat)
      (read : ∀ y, Valued.Reads r (G y) (E (g y))) (v : Y → I → K)
      (hv : ∀ j, Fn A G (fun y => v y j)) :
      Def A G (fun y => ∃ w, p (g y) w ∧ ∀ j, j ∉ is → w j = v y j) := by
    induction is generalizing Y r with
    | nil =>
      refine (h Y G g r read v hv).congr ?_
      intro y
      constructor
      · exact fun t => ⟨_,t,fun _ _ => rfl⟩
      rintro ⟨w,pw,eq⟩
      rwa [show w = v y from funext fun j => eq j (by simp)] at pw
    | cons i is ih =>
      let u (y : Y × K) (j : I) := if j = i then y.2 else v y.1 j
      have hu (j : I) : Fn A (push G) (fun y => u y j) := by
        by_cases e : j = i
        · simpa [u,e] using (Fn.top (A:=A) (E:=G))
        simpa [u,e] using (hv j).up
      have t := ih _ (push G) (fun y => g y.1) (fun d => r d + 1)
        (fun y d => read y.1 d) u hu
      refine (Def.ex (p:=fun y z => ∃ w, p (g y) w ∧
        ∀ j, j ∉ is → w j = u (y,z) j) t).congr ?_
      intro y
      constructor
      · rintro ⟨z,w,pw,eq⟩
        refine ⟨w,pw,fun j hj => ?_⟩
        simp at hj
        exact (eq j hj.2).trans (if_neg hj.1)
      rintro ⟨w,pw,eq⟩
      refine ⟨w i,w,pw,fun j hj => ?_⟩
      by_cases e : j = i
      · simp [u,e]
      simpa [u,e] using eq j (by simp [e,hj])
  exact (aux xs X E id id (fun _ _ => rfl) (fun _ _ => 0) (fun _ => Fn.zero)).congr
    (by simp [full])

theorem vecEx {n : Nat} {p : X → (Fin n → K) → Prop}
    (h : ∀ (Y : Type) (G : Y → Env K) (g : Y → X) (r : Nat → Nat),
      (∀ y, Valued.Reads r (G y) (E (g y))) → ∀ w : Y → Fin n → K,
      (∀ j, Fn A G (fun y => w y j)) → Def A G (fun y => p (g y) (w y))) :
    Def A E (fun x => ∃ w, p x w) :=
  arrayEx (List.finRange n) (by simp [List.finRange]) h

end EH26.Frame.Local51
