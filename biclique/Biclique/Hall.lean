module
public import Biclique.Loom
@[expose] public section
namespace Biclique
open Finset
open scoped Classical

/-- Hall's theorem in forbidden rectangle form. -/
theorem rectangle {L R : Type} [Fintype L] [Fintype R]
    (sizes : Fintype.card L = Fintype.card R) (blocked : L → R → Prop)
    (h : ∀ e : L ≃ R, ∃ i, blocked i (e i)) :
    ∃ P : Finset L, ∃ Q : Finset R, Fintype.card R < P.card + Q.card ∧
      ∀ i ∈ P, ∀ j ∈ Q, blocked i j := by
  classical
  let t := fun i => univ.filter fun j => ¬ blocked i j
  by_cases hall : ∀ P : Finset L, P.card ≤ (P.biUnion t).card
  · obtain ⟨f,hf,ht⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
    obtain ⟨i,hi⟩ := h (Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,sizes⟩))
    exact ((mem_filter.mp (ht i)).2 hi).elim
  push Not at hall
  obtain ⟨P,hP⟩ := hall
  refine ⟨P,(P.biUnion t)ᶜ,?_,?_⟩
  · rw [card_compl]
    omega
  intro i hi j hj
  by_contra hn
  exact (mem_compl.mp hj) (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)

theorem hall_gap {n t j : ℤ} (t1 : 1 ≤ t) (hn : 100*t^2 ≤ n)
    (cost : j*(n+1-j) ≤ 2*n*t) : j < 4*t ∨ n-4*t < j := by
  by_cases hj : j < 4*t
  · exact Or.inl hj
  right
  by_contra h
  have ht : 100*t ≤ n := by nlinarith
  have hprod := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hj))
    (sub_nonneg.mpr (le_of_not_gt h))
  nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ t by omega)]

/-- A small rectangle would force a full row. A large one leaves few empty rows. -/
private theorem few_empty {A W : Type} [Fintype A] {n t : ℕ}
    (ht : 1 ≤ t) (hn : 100*t^2 ≤ n) (hc : Fintype.card A = n)
    (F : A → Finset (Fin n)) (g : A → W) (hg : Function.Injective g)
    (D : Finset W) (ho : D.card ≤ 1)
    (hd : ∀ a, n ≤ (F a).card + 4*t → g a ∈ D)
    (hi : ∀ a, g a ∈ D → (F a).card < n)
    (test : ∀ e : A ≃ Fin n, ∃ a, e a ∈ F a)
    (cost : ∀ P : Finset A, ∀ Q : Finset (Fin n), (∀ a ∈ P, Q ⊆ F a) →
      P.card * Q.card ≤ 2*n*t) :
    (univ.filter fun a => (F a).card = 0).card ≤ 4*t := by
  obtain ⟨P,Q,hsize,hrect⟩ := rectangle (hc.trans (Fintype.card_fin n).symm)
    (fun a j => j ∈ F a) test
  rw [Fintype.card_fin] at hsize
  have sub : ∀ a ∈ P, Q ⊆ F a := fun a ha _ hj => hrect a ha _ hj
  have hp := P.card_le_univ.trans_eq hc
  have hq := Q.card_le_univ.trans_eq (Fintype.card_fin n)
  have c : (P.card : ℤ) * Q.card ≤ 2*n*t := by exact_mod_cast cost P Q sub
  have hgap := hall_gap (j := P.card) (n := n) (t := t) (by omega)
    (by exact_mod_cast hn) ((mul_le_mul_of_nonneg_left (show
      (n : ℤ)+1-P.card ≤ Q.card by omega) (Int.natCast_nonneg _)).trans c)
  rcases hgap with small | large
  · have mem : ∀ a ∈ P, g a ∈ D := by
      intro a ha
      have := card_le_card (sub a ha)
      exact hd a (by omega)
    have one := (card_le_card_of_injOn g (s := P) (t := D)
      (fun a ha => mem a ha) hg.injOn).trans ho
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < P.card by omega)
    have := hi a (mem a ha)
    have := card_le_card (sub a ha)
    omega
  · refine le_trans (b := Pᶜ.card) (card_le_card ?_) ?_
    · intro a ha
      apply mem_compl.mpr
      intro hap
      have := card_le_card (sub a hap)
      have := (mem_filter.mp ha).2
      omega
    · rw [card_compl, hc]
      omega

variable {B : Type} [Fintype B] {r s M : ℕ}
  {X Y : Family B} {S : Finset (Cell B r s M)} {x y : Finset B}

theorem left_hall (ht : LeftTest X S) (hb : S.card ≤ 2*r*s*M) (hs : 1 ≤ s)
    (hr : 100*s^2 ≤ r) (hm : 100*r^2 ≤ M) (hx : X x) (hc : x.card = r)
    (ho : (x ∩ heavy S).card ≤ 1)
    (hi : ∀ v ∈ x ∩ heavy S, (blocked S v).card < r) :
    (x.filter fun v => (blocked S v).card = 0).card ≤ 4*s := by
  have key := few_empty hs hr ((Fintype.card_coe x).trans hc)
    (fun v : ↥x => blocked S v) Subtype.val Subtype.val_injective _ ho
    (fun v h => mem_inter.mpr ⟨v.property,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    (fun v h => hi v h)
    (fun e => (ht x hx e).imp fun v h => mem_filter.mpr ⟨mem_univ _,h⟩)
  have cost (P : Finset ↥x) (Q : Finset (Fin r)) (h : ∀ v ∈ P, Q ⊆ blocked S v) :
      P.card * Q.card ≤ 2*r*s := by
    let f : (↥x × Fin r) × Fin M → Row B r M := fun p => ((p.1.1,p.1.2),p.2)
    have inj : Function.Injective f := by
      rintro ⟨⟨v,i⟩,j⟩ ⟨⟨v',i'⟩,j'⟩
      simp [f]
    have maps : Set.MapsTo f ↑((P ×ˢ Q) ×ˢ (univ : Finset (Fin M))) ↑(S.image Prod.fst) := by
      rintro ⟨⟨v,i⟩,j⟩ hp
      obtain ⟨hv,hi'⟩ := mem_product.mp (mem_product.mp hp).1
      have allrows : touched S v i = univ :=
        (card_eq_iff_eq_univ _).mp ((mem_filter.mp (h v hv hi')).2.trans (Fintype.card_fin M).symm)
      obtain ⟨l,hl⟩ := card_pos.mp (mem_filter.mp (show j ∈ touched S v i by
        rw [allrows]; exact mem_univ _)).2
      exact mem_image.mpr ⟨(_,l),(mem_filter.mp hl).2,rfl⟩
    have c := (card_le_card_of_injOn f maps inj.injOn).trans (card_image_le.trans hb)
    rw [card_product,card_product,card_univ,Fintype.card_fin] at c
    have : 1 ≤ r := by nlinarith
    exact Nat.le_of_mul_le_mul_right c (by nlinarith)
  refine le_trans ?_ (key cost)
  refine card_le_card_of_injective (f := fun v =>
    ⟨⟨v.val,(mem_filter.mp v.property).1⟩,mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp v.property).2⟩⟩) ?_
  exact fun _ _ h => Subtype.ext (congrArg (fun z => z.val.val) h)

theorem right_hall (ht : RightTest Y S) (hb : S.card ≤ 2*r*s*M) (hs : 1 ≤ s)
    (hr : 100*s^2 ≤ r) (hm : 100*r^2 ≤ M) (hy : Y y) (hc : y.card = s)
    (ho : ((dense S).filter fun w => w.1.1 ∈ y).card ≤ 1)
    (hi : ∀ w ∈ dense S, w.1.1 ∈ y → (picked S w).card < s*M) :
    ∀ v ∈ y, ∃ i, M ≤ (touched S v i).card + 4*r := by
  obtain ⟨i,test⟩ := ht y hy
  let g : ↥y × Fin M → Row B r M := fun p => ((p.1,i),p.2)
  have hg : Function.Injective g := by
    rintro ⟨v,j⟩ ⟨v',j'⟩
    simp [g]
  have hn : 100*r^2 ≤ s*M := hm.trans (Nat.le_mul_of_pos_left M hs)
  have size : Fintype.card (↥y × Fin M) = s*M := by simp [hc]
  have key := few_empty (show 1 ≤ r by nlinarith) hn size
    (fun p => picked S (g p)) g hg _ ho
    (fun p h => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,p.1.property⟩)
    (fun p h => hi _ (mem_filter.mp h).1 p.1.property)
    (fun e => (test e).imp fun p h => mem_filter.mpr ⟨mem_univ _,h⟩)
  have cost (P : Finset (↥y × Fin M)) (Q : Finset (Fin (s*M)))
      (h : ∀ p ∈ P, Q ⊆ picked S (g p)) : P.card * Q.card ≤ 2*(s*M)*r := by
    have maps : Set.MapsTo (Prod.map g (id : Fin (s*M) → Fin (s*M))) ↑(P ×ˢ Q) ↑S := by
      rintro ⟨p,l⟩ hpl
      obtain ⟨hp,hl⟩ := mem_product.mp hpl
      exact (mem_filter.mp (h p hp hl)).2
    rw [← card_product]
    refine (card_le_card_of_injOn _ maps ?_).trans (hb.trans_eq (by ring))
    rintro ⟨p,l⟩ _ ⟨p',l'⟩ _
    simp [hg.eq_iff]
  intro v hv
  refine ⟨i,?_⟩
  have bound : (touched S v i)ᶜ.card ≤ 4*r := by
    refine le_trans ?_ (key cost)
    refine card_le_card_of_injOn (fun j => (⟨v,hv⟩,j)) ?_ ?_
    · intro j hj
      have h : ¬ 0 < (picked S ((v,i),j)).card :=
        fun h => mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,h⟩)
      exact mem_filter.mpr ⟨mem_univ _,Nat.eq_zero_of_not_pos h⟩
    · exact fun _ _ _ _ e => congrArg Prod.snd e
  rw [card_compl,Fintype.card_fin] at bound
  omega

end Biclique
