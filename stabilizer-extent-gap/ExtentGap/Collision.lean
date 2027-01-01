module
public import ExtentGap.CollMoments
public import ExtentGap.Common

noncomputable section
public section
open Classical Finset
namespace ExtentGap
namespace Coll

variable {k j m p q : ℕ} {ι : Type} [Fintype ι]

theorem fixed (g : Bits k → Bits j) (ht : Fintype.card ι = 2*m)
    (hp : p + q = m) (e : (Fin p ⊕ Fin p) ↪ ι) :
    (univ.filter fun X : ι → Bits k => balanced X ∧
      ∀ i, g (X (e (.inl i))) = g (X (e (.inr i)))).card ≤
      (matched g p (Fin (2*q))).card := by
  let R := {a : ι // a ∉ Set.range e}
  let E := (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl R)).trans
    (Equiv.sumCompl (fun a => a ∈ Set.range e))
  have hr : Fintype.card (Fin (2*q)) = Fintype.card R := by
    have h := Fintype.card_congr E
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,ht] at h
    rw [Fintype.card_fin]
    omega
  let F := (Equiv.sumCongr (Equiv.refl (Fin p ⊕ Fin p)) (Fintype.equivOfCardEq hr)).trans E
  let A := univ.filter fun X : ι → Bits k => balanced X ∧
      ∀ i, g (X (e (.inl i))) = g (X (e (.inr i)))
  let U := fun X : A => fun i : Fin p =>
    (⟨(X.val (e (.inl i)), X.val (e (.inr i))), (mem_filter.mp X.property).2.2 i⟩ : Edge g)
  let V := fun X : A => fun i : Fin (2*q) => X.val (F (.inr i))
  have hX (X : A) : Sum.elim (endpoints (U X)) (V X) = X.val ∘ F := by
    funext i
    rcases i with (i|i)|i <;> rfl
  let _ : DecidableEq (Fin (2*q)) := fun x y => Classical.propDecidable (x = y)
  have h (X : A) : (U X, V X) ∈ matched g p (Fin (2*q)) := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change balanced (Sum.elim (endpoints (U X)) (V X))
    rw [hX]
    intro f
    apply Eq.trans _ ((mem_filter.mp X.property).2.1 f)
    exact Equiv.prod_comp F (fun i => phase (f.1 (X.val i)))
  let u := fun X : A => (⟨(U X,V X), h X⟩ : matched g p (Fin (2*q)))
  have hu : Function.Injective u := by
    intro X Y he
    have H : (U X,V X) = (U Y,V Y) := congrArg Subtype.val he
    have h₁ : U X = U Y := congrArg Prod.fst H
    have h₂ : V X = V Y := congrArg Prod.snd H
    have He := hX X
    rw [h₁,h₂,hX] at He
    apply Subtype.ext
    funext i
    obtain ⟨a,rfl⟩ := F.surjective i
    exact congrFun He.symm a
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective u hu

end Coll

/-- Sum over ordered lists of disjoint pairs. Taking the m-th power keeps all bounds integral. -/
theorem collision_count {ι : Type} [Fintype ι] {k j m p D s : ℕ}
    (g : Bits k → Bits j) (hg : AffineMap g)
    (hf : ∀ y, (univ.filter fun x => g x = y).card ≤ 2^D)
    (ht : Fintype.card ι = 2*m) (hp : p ≤ m) (_hm : 0 < m)
    (hs : 0 < s) (hs' : m ≤ s^2) (hk : 2*D + 4*s ≤ k) :
    (univ.filter (fun X : ι → Bits k => balanced X ∧ Paired p (g ∘ X))).card ^ m ≤
      ((2*m)^(2*p) * 2^((k+1)*p))^m * momentCount k m ^ (m-p) := by
  let A := univ.filter (fun X : ι → Bits k => balanced X ∧ Paired p (g ∘ X))
  let B := fun e : (Fin p ⊕ Fin p) ↪ ι =>
    univ.filter fun X : ι → Bits k => balanced X ∧
      ∀ i, g (X (e (.inl i))) = g (X (e (.inr i)))
  let M := (Coll.matched g p (Fin (2*(m-p)))).card
  have hsub : A ⊆ univ.biUnion B := by
    intro X hx
    obtain ⟨h,e,he⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨e,mem_univ _,mem_filter.mpr ⟨mem_univ _,h,he⟩⟩
  have hc : Fintype.card ((Fin p ⊕ Fin p) ↪ ι) ≤ (2*m)^(2*p) := by
    let f := fun e : (Fin p ⊕ Fin p) ↪ ι => (e : Fin p ⊕ Fin p → ι)
    have hi : Function.Injective f := fun _ _ h => Function.Embedding.ext (congrFun h)
    simpa only [Fintype.card_fun,ht,Fintype.card_sum,Fintype.card_fin,two_mul p] using
      Fintype.card_le_of_injective f hi
  have hh : A.card ≤ (2*m)^(2*p) * M := by
    apply (card_le_card hsub).trans
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun e _ => Coll.fixed g ht (Nat.add_sub_of_le hp) e)).trans
    rw [sum_const,smul_eq_mul,card_univ]
    exact Nat.mul_le_mul_right _ hc
  apply (Nat.pow_le_pow_left hh m).trans
  rw [mul_pow _ _ m,mul_pow _ _ m, mul_assoc]
  exact Nat.mul_le_mul_left _
    (Coll.matched_bound hg hf (Nat.add_sub_of_le hp) (Fintype.card_fin _) hs hs' hk)

end ExtentGap
