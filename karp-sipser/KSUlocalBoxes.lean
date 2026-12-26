module
public import KSUlocalWeighted
@[expose] public section
namespace ULocal
open Finset KSRect KSRandom
noncomputable section
variable {V : Type} [DecidableEq V] {S A : Finset V} {q k a r : ℕ} {τ ρ D z : ℝ}

open scoped Classical in
def nearBoxes (S A : Finset V) (τ ρ : ℝ) (q : ℕ) :=
  ((S ×ˢ A).powersetCard q).filter fun w => rowsAndCols S A τ ρ (net w)

omit [DecidableEq V] in
theorem mem_boxes {w : Finset (V × V)} : w ∈ nearBoxes S A τ ρ q ↔
    (w ⊆ S ×ˢ A ∧ w.card = q) ∧ rowsAndCols S A τ ρ (net w) := by
  classical
  simp only [nearBoxes,mem_filter,mem_powersetCard]

theorem near_min {w : Finset (V × V)} (hw : w ∈ nearBoxes S A τ ρ q) : 2*S.card ≤ q := by
  obtain ⟨⟨sub,eq⟩,rows,_⟩ := mem_boxes.mp hw
  have h : ∀ i ∈ S, 2 ≤ (w.filter (fun e => e.1 = i)).card := by
    intro i hi
    obtain ⟨v,_,u,_,ne,hv,hu⟩ := rows i hi
    exact one_lt_card.mpr ⟨(i,v),mem_filter.mpr ⟨hv,rfl⟩,(i,u),mem_filter.mpr ⟨hu,rfl⟩,
      fun e => ne (congrArg Prod.snd e)⟩
  have b := sum_le_sum h
  rw [sum_const,smul_eq_mul,Nat.mul_comm,Finset.sum_card_fiberwise_eq_card_filter] at b
  exact b.trans ((card_filter_le _ _).trans eq.le)

theorem prod_toll {f : Fin q → ↥A} {B : Finset V}
    (hD : 0 ≤ D) (sub : B ⊆ A) (few : (A.card : ℝ)-B.card ≤ τ*k)
    (h : ∀ a : ↥A, a.val ∈ B → 2 ≤ freq f a) :
    Real.exp (-(D*(τ*k))) ≤ ∏ a, toll D (freq f a) := by
  let J := univ.filter fun a : ↥A => freq f a < 2
  have subJ : J.image Subtype.val ⊆ A \ B := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_sdiff.mpr ⟨a.property,fun ha' => (mem_filter.mp ha).2.not_ge (h a ha')⟩
  have b := card_le_card subJ
  rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset sub] at b
  have j : (J.card : ℝ) ≤ τ*k := by
    apply le_trans (Nat.cast_le.mpr b)
    rwa [Nat.cast_sub (card_le_card sub)]
  have eq : (∏ a, toll D (freq f a)) = Real.exp ((J.card:ℝ)*(-D)) := by
    rw [Real.exp_natCast_mul,← prod_const]
    unfold J
    rw [Finset.prod_filter]
    apply prod_congr rfl
    intro a _
    unfold toll
    split <;> simp
  rw [eq, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left j hD]

theorem near_box_bound (hz : 0 < z) (hD : Real.exp (-D) ≤ z^3) (hd : 0 ≤ D)
    (eq : q = 2*S.card + r) :
    ((nearBoxes S A τ ρ q).card : ℝ) * (2^S.card * r.factorial) * z^q ≤
      q.factorial * S.card^r * (z^2/2 * Real.exp (3*z))^A.card *
        Real.exp (D*(τ*S.card)) := by
  classical
  let T := nearBoxes S A τ ρ q
  let X := ↥T × Equiv.Perm (Fin q)
  let lab (s : ↥T) := (Fintype.equivFinOfCardEq
    ((Fintype.card_coe s.val).trans (mem_boxes.mp s.property).1.2)).symm
  let e (x : X) := x.2.trans (lab x.1)
  have edge (x : X) (a : Fin q) :=
    mem_product.mp ((mem_boxes.mp x.1.property).1.1 (e x a).property)
  let row (x : X) : Twice ↥S q := by
    refine ⟨fun i => ⟨(e x i).val.1,(edge x i).1⟩,?_⟩
    intro a
    obtain ⟨v,_,w,_,ne,hv,hw⟩ := (mem_boxes.mp x.1.property).2.1 _ a.property
    obtain ⟨i,hi⟩ := (e x).surjective ⟨(a.val,v),hv⟩
    obtain ⟨j,hj⟩ := (e x).surjective ⟨(a.val,w),hw⟩
    refine ⟨i,j,?_,Subtype.ext (congrArg (fun m : ↥x.1.val => m.val.1) hi),
      Subtype.ext (congrArg (fun m : ↥x.1.val => m.val.1) hj)⟩
    rintro rfl
    exact ne (congrArg (fun m : ↥x.1.val => m.val.2) (hi.symm.trans hj))
  let col (x : X) (i : Fin q) : ↥A := ⟨(e x i).val.2,(edge x i).2⟩
  let W := univ.image col
  have wt : ∀ w ∈ W, Real.exp (-(D*(τ*S.card))) ≤ ∏ a, toll D (freq w a) := by
    intro w hw
    obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    obtain ⟨B,sub,few,h⟩ := (mem_boxes.mp x.1.property).2.2.1
    refine prod_toll hd sub few ?_
    intro a ha
    obtain ⟨v,_,u,_,ne,hv,hu⟩ := h _ ha
    obtain ⟨i,hi⟩ := (e x).surjective ⟨(v,a.val),hv⟩
    obtain ⟨j,hj⟩ := (e x).surjective ⟨(u,a.val),hu⟩
    rw [freq,Fintype.card_subtype]
    apply one_lt_card.mpr
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,Subtype.ext (congrArg (fun m : ↥x.1.val => m.val.2) hi)⟩,
      j,mem_filter.mpr ⟨mem_univ _,Subtype.ext (congrArg (fun m : ↥x.1.val => m.val.2) hj)⟩,?_⟩
    rintro rfl
    exact ne (congrArg (fun m : ↥x.1.val => m.val.1) (hi.symm.trans hj))
  let g (x : X) : Twice ↥S q × ↥W := (row x,⟨col x,mem_image_of_mem col (mem_univ _)⟩)
  have inj : Function.Injective g := by
    rintro ⟨s,u⟩ ⟨t,v⟩ he
    have hp (i : Fin q) : (e (s,u) i).val = (e (t,v) i).val :=
      Prod.ext (congrArg (fun x => (x.1.val i).val) he)
        (congrArg (fun x => (x.2.val i).val) he)
    have surj (x : X) (p : V × V) : p ∈ x.1.val ↔ ∃ i, (e x i).val = p := by
      constructor
      · intro hv
        obtain ⟨i,hi⟩ := (e x).surjective ⟨p,hv⟩
        exact ⟨i,congrArg Subtype.val hi⟩
      · rintro ⟨i,rfl⟩
        exact (e x i).property
    have st : s = t := by
      apply Subtype.ext
      ext p
      change p ∈ (s,u).1.val ↔ p ∈ (t,v).1.val
      rw [surj (s,u),surj (t,v)]
      simp_rw [hp]
    subst t
    have uv : u = v := by
      apply Equiv.ext
      intro i
      exact (lab s).injective (Subtype.ext (hp i))
    rw [uv]
  have bound := Fintype.card_le_of_injective g inj
  unfold X at bound
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_perm,Fintype.card_fin,
    Fintype.card_prod,Fintype.card_coe] at bound
  have left := twice_bound (α := ↥S) (q := q) (r := r) (by simpa using eq)
  rw [Fintype.card_coe] at left
  have right := weighted_words hz hD W wt
  rw [Fintype.card_fin,Fintype.card_coe] at right
  have b : (T.card : ℝ)*q.factorial ≤ (Fintype.card (Twice ↥S q) : ℝ)*W.card := by exact_mod_cast bound
  have l : (Fintype.card (Twice ↥S q) : ℝ)*(2^S.card*r.factorial) ≤
      q.factorial*(S.card:ℝ)^r := by exact_mod_cast left
  have fp : (0:ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos _
  rw [← mul_le_mul_iff_right₀ fp]
  have h1 := mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ (2^S.card*r.factorial)*z^q by positivity)
  have h2 := mul_le_mul l right (by positivity) (by positivity)
  unfold T at h1
  linarith only [h1,h2]

end
end ULocal
