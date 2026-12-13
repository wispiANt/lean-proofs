module

public import SarvateZhang.HoleGDD
public import SarvateZhang.Inputs

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

open Finset
open scoped Classical BigOperators
noncomputable section

private abbrev LocalPoints (r : ℕ) := (Fin r × Fin 2) ⊕ Fin 4
private abbrev FilledPoints (a r : ℕ) := (Fin a × (Fin r × Fin 2)) ⊕ Fin 4

private def fillIn {a r : ℕ} (i : Fin a) : LocalPoints r ↪ FilledPoints a r :=
  (⟨Prod.mk i, fun _ _ h => congrArg Prod.snd h⟩ : (Fin r × Fin 2) ↪ _).sumMap
    (Function.Embedding.refl _)

private theorem fillIn_miss {a r : ℕ} {i j : Fin a} (h : i ≠ j) (p : Fin r × Fin 2) :
    (Sum.inl (i,p) : FilledPoints a r) ∉ Set.range (fillIn j) := by
  rintro ⟨z, hz⟩
  cases z with
  | inl q => exact h (congrArg Prod.fst (Sum.inl.inj hz).symm)
  | inr q => cases hz

private theorem pair_sum {V I : Type*} [DecidableEq V] (s : Finset I)
    (f : I → Blocks V) (x y : V) :
    pairMultiplicity (∑ i ∈ s, f i) x y = ∑ i ∈ s, pairMultiplicity (f i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairMultiplicity]
  | insert i s hi ih => simp [hi, ih]

private theorem triple_sum {V I : Type*} (s : Finset I) (f : I → Blocks V)
    (hf : ∀ i, IsTripleSystem (f i)) : IsTripleSystem (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsTripleSystem]
  | insert i s hi ih => rw [sum_insert hi]; exact (hf i).add ih

private theorem fill {a r : ℕ}
    (C : Blocks (Fin a × (Fin r × Fin 2))) (hC : IsTripleSystem C)
    (hc : ∀ x y : Fin a × (Fin r × Fin 2), x ≠ y →
      pairMultiplicity C x y = if x.1 = y.1 then 0 else 1)
    (L : Blocks (LocalPoints r)) (hL : IsTwoFourGDD L) :
    ∃ B, IsTwoFourGDD (t := a * r) B := by
  let f (i : Fin a) := L.map (Finset.map (fillIn i))
  let inc : (Fin a × (Fin r × Fin 2)) ↪ FilledPoints a r := Function.Embedding.inl
  let B : Blocks (FilledPoints a r) := C.map (Finset.map inc) + ∑ i, f i
  have hB : IsTripleSystem B := ((isTripleSystem_map _ _).2 hC).add
    (triple_sum _ _ fun _ => (isTripleSystem_map _ _).2 hL.1)
  have hreg (i : Fin a) (p : Fin r × Fin 2) (y : FilledPoints a r) :
      pairMultiplicity B (.inl (i,p)) y =
        pairMultiplicity (C.map (Finset.map inc)) (.inl (i,p)) y +
        pairMultiplicity (f i) (.inl (i,p)) y := by
    dsimp only [B]
    rw [pairMultiplicity_add, pair_sum, Finset.sum_eq_single i]
    · intro j _ hji
      exact pairMultiplicity_map_of_not_mem_range _ _ (fillIn_miss hji.symm p) _
    · simp
  have hhole (j k : Fin 4) (hjk : j ≠ k) :
      pairMultiplicity B (.inr j) (.inr k) = 0 := by
    have hm : (Sum.inr j : FilledPoints a r) ∉ Set.range inc := by
      rintro ⟨x, hx⟩; cases hx
    dsimp only [B]
    rw [pairMultiplicity_add, pairMultiplicity_map_of_not_mem_range _ _ hm,
      zero_add, pair_sum]
    apply Finset.sum_eq_zero
    intro i _
    change pairMultiplicity (f i) (fillIn i (.inr j)) (fillIn i (.inr k)) = 0
    exact (pairMultiplicity_map _ _ _ _).trans (hL.2 _ _ (fun h => hjk (Sum.inr.inj h)))
  have hmix (i : Fin a) (p : Fin r × Fin 2) (j : Fin 4) :
      pairMultiplicity B (.inl (i,p)) (.inr j) = 1 := by
    have hm : (Sum.inr j : FilledPoints a r) ∉ Set.range inc := by
      rintro ⟨x, hx⟩; cases hx
    rw [hreg, pairMultiplicity_comm (C.map (Finset.map inc)) (Sum.inl (i,p)) (Sum.inr j),
      pairMultiplicity_map_of_not_mem_range _ _ hm, zero_add]
    change pairMultiplicity (f i) (fillIn i (.inl p)) (fillIn i (.inr j)) = 1
    exact (pairMultiplicity_map _ _ _ _).trans (hL.2 _ _ (by simp))
  have hleft (i j : Fin a) (p q : Fin r × Fin 2) (hn : (i,p) ≠ (j,q)) :
      pairMultiplicity B (.inl (i,p)) (.inl (j,q)) =
        if i = j ∧ p.1 = q.1 then 0 else 1 := by
    rw [hreg]
    change pairMultiplicity (C.map (Finset.map inc)) (inc (i,p)) (inc (j,q)) + _ = _
    rw [pairMultiplicity_map, hc _ _ hn]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left (show (i,p).1 = (i,p).1 from rfl), zero_add]
      simp only [true_and]
      change pairMultiplicity (f i) (fillIn i (.inl p)) (fillIn i (.inl q)) = _
      rw [pairMultiplicity_map]
      exact hL.2 _ _ (fun he => hn (congrArg (Prod.mk i) (Sum.inl.inj he)))
    · rw [pairMultiplicity_comm (f i) (Sum.inl (i,p)) (Sum.inl (j,q)),
        pairMultiplicity_map_of_not_mem_range _ _ (fillIn_miss (Ne.symm h) q)]
      simp [h]
  let e : FilledPoints a r ≃ LocalPoints (a*r) :=
    (Equiv.prodAssoc _ _ _).symm.trans
      (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)) |>.sumCongr (Equiv.refl _)
  refine ⟨B.map (Finset.map e.toEmbedding), (isTripleSystem_map _ _).2 hB, ?_⟩
  intro x y hxy
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  change pairMultiplicity (B.map (Finset.map e.toEmbedding)) (e.toEmbedding x)
    (e.toEmbedding y) = _
  rw [pairMultiplicity_map]
  have hn : x ≠ y := fun h => hxy (congrArg e h)
  rcases x with ⟨i,p⟩ | j <;> rcases y with ⟨k,q⟩ | l
  · have he : finProdFinEquiv (i,p.1) = finProdFinEquiv (k,q.1) ↔ i = k ∧ p.1 = q.1 :=
      by simp [finProdFinEquiv.injective.eq_iff]
    change pairMultiplicity B (.inl (i,p)) (.inl (k,q)) =
      if finProdFinEquiv (i,p.1) = finProdFinEquiv (k,q.1) then 0 else 1
    simpa only [he] using hleft i k p q (fun h => hn (congrArg Sum.inl h))
  · exact hmix i p l
  · rw [pairMultiplicity_comm]; exact hmix k q j
  · exact hhole j l (fun h => hn (congrArg Sum.inr h))

private theorem inflateFill {A : Type*} [DecidableEq A] {a b d r : ℕ}
    (label : A ≃ Fin a) (hsize : b * d = r * 2)
    (S : Finset (Finset (A × Fin b))) (hS : ∀ L ∈ S, L.card = 3)
    (hhit : ∀ {x y : A × Fin b}, x.1 ≠ y.1 → ∃! L, L ∈ S ∧ x ∈ L ∧ y ∈ L)
    (hmiss : ∀ {x y : A × Fin b} {L}, L ∈ S → x ≠ y → x.1 = y.1 → x ∈ L → y ∈ L → False)
    (L : Blocks (LocalPoints r)) (hL : IsTwoFourGDD L) :
    ∃ B, IsTwoFourGDD (t := a*r) B := by
  obtain ⟨D,hD,hp⟩ := inflateCross (n := d) Prod.fst S hS @hhit @hmiss
  let u : Fin b × Fin d ≃ Fin r × Fin 2 :=
    finProdFinEquiv.trans ((finCongr hsize).trans finProdFinEquiv.symm)
  let e := (Equiv.prodAssoc A (Fin b) (Fin d)).trans (Equiv.prodCongr label u)
  apply fill (D.map (Finset.map e.toEmbedding)) ((isTripleSystem_map _ _).2 hD) _ L hL
  intro x y hxy
  obtain ⟨⟨⟨i,p⟩,q⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨⟨j,v⟩,w⟩,rfl⟩ := e.surjective y
  rw [show pairMultiplicity (D.map (Finset.map e.toEmbedding)) (e ⟨⟨i,p⟩,q⟩)
    (e ⟨⟨j,v⟩,w⟩) = _ from pairMultiplicity_map _ _ _ _,
    hp _ _ (fun h => hxy (congrArg e h))]
  simp [e, Equiv.prodAssoc, Equiv.prodCongr]

private theorem deletedSkeleton {a : ℕ} (ha : 0 < a)
    (hadm : (2*a+1) % 6 = 1 ∨ (2*a+1) % 6 = 3) :
    ∃ S : Finset (Finset (Fin a × Fin 2)), (∀ L ∈ S, L.card = 3) ∧
      (∀ {x y : Fin a × Fin 2}, x.1 ≠ y.1 → ∃! L, L ∈ S ∧ x ∈ L ∧ y ∈ L) ∧
      (∀ {x y : Fin a × Fin 2} {L}, L ∈ S → x ≠ y → x.1 = y.1 →
        x ∈ L → y ∈ L → False) := by
  let E : BryantHorsley.PSTS (Fin 1) := ⟨∅, by simp, by simp⟩
  obtain ⟨P,hP,_⟩ := BryantHorsley.lemma7_5 1 (2*a+1) hadm (by omega) E
  let c : Fin (2*a+1) := 0
  let J := P.blocks.filter (fun L => c ∈ L)
  let fiber (j : ↥J) := j.val.erase c
  have hJ (j : ↥J) : j.val ∈ P.blocks ∧ c ∈ j.val := Finset.mem_filter.mp j.property
  have hf (j : ↥J) : (fiber j).card = 2 := by
    dsimp only [fiber]
    rw [ Finset.card_erase_of_mem (hJ j).2, P.triple (hJ j).1]
  let v (j : ↥J) : Fin 2 ≃ ↥(fiber j) :=
    (Fintype.equivFinOfCardEq (by simpa using hf j)).symm
  let V := {x : Fin (2*a+1) // x ≠ c}
  let toV (p : ↥J × Fin 2) : V :=
    ⟨(v p.1 p.2).val, (Finset.mem_erase.mp (v p.1 p.2).property).1⟩
  have hin (p : ↥J × Fin 2) : (toV p).val ∈ p.1.val :=
    (Finset.mem_erase.mp (v p.1 p.2).property).2
  have hj (p : ↥J × Fin 2) {A : Finset (Fin (2*a+1))}
      (hA : A ∈ P.blocks) (hc : c ∈ A) (hp : (toV p).val ∈ A) : A = p.1.val :=
    P.pair_unique hA (hJ p.1).1 (toV p).property hp hc (hin p) (hJ p.1).2
  have hb : Function.Bijective toV := by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ h
      have hi : j = i := Subtype.ext (hj (i,x) (hJ j).1 (hJ j).2 (h.symm ▸ hin (j,y)))
      subst j
      exact Prod.ext rfl ((v i).injective (Subtype.ext (congrArg (fun z : V => z.val) h)))
    · intro x
      obtain ⟨A,hA,hx,hc⟩ := hP x.property
      let j : ↥J := ⟨A, Finset.mem_filter.mpr ⟨hA,hc⟩⟩
      obtain ⟨y,hy⟩ := (v j).surjective ⟨x.val, Finset.mem_erase.mpr ⟨x.property,hx⟩⟩
      exact ⟨(j,y), Subtype.ext (congrArg (fun z : ↥(fiber j) => z.val) hy)⟩
  let eqv := Equiv.ofBijective toV hb
  have hv : Fintype.card V = 2*a := by
    change Fintype.card {x : Fin (2*a+1) // x ≠ c} = _
    rw [Fintype.card_subtype_compl (· = c), Fintype.card_subtype_eq, Fintype.card_fin]
    omega
  have hcount := Fintype.card_congr eqv
  rw [Fintype.card_prod, Fintype.card_fin, hv] at hcount
  let label : Fin a ≃ ↥J := (Fintype.equivFinOfCardEq (by omega)).symm
  let u : Fin a × Fin 2 ≃ V := (Equiv.prodCongr label (Equiv.refl _)).trans eqv
  let e : (Fin a × Fin 2) ↪ Fin (2*a+1) := u.toEmbedding.trans (Function.Embedding.subtype _)
  let S := (Finset.univ : Finset (Finset (Fin a × Fin 2))).filter fun L => L.map e ∈ P.blocks
  have hs (L : Finset (Fin a × Fin 2)) : L ∈ S ↔ L.map e ∈ P.blocks := by simp [S]
  have hu (x : Fin a × Fin 2) : e x = (toV (label x.1,x.2)).val := rfl
  have hn (x : Fin a × Fin 2) : e x ≠ c := (u x).property
  refine ⟨S, fun L hL => by simpa using P.triple ((hs L).mp hL), ?_, ?_⟩
  · intro x y hxy
    obtain ⟨A,hA,hx,hy⟩ := hP (fun h => hxy (congrArg Prod.fst (e.injective h)))
    have hc : c ∉ A := by
      intro hc
      have h1 := hj (label x.1,x.2) hA hc (hu x ▸ hx)
      have h2 := hj (label y.1,y.2) hA hc (hu y ▸ hy)
      exact hxy (label.injective (Subtype.ext (h1.symm.trans h2)))
    let inv (z : Fin (2*a+1)) := if hz : z ≠ c then u.symm ⟨z,hz⟩ else x
    let L := A.image inv
    have hmap : L.map e = A := by
      ext z
      simp only [L, Finset.mem_map, Finset.mem_image]
      have hi (w : Fin (2*a+1)) (hw : w ∈ A) : e (inv w) = w := by
        have hne : w ≠ c := fun h => hc (h ▸ hw)
        simp only [inv, dite_eq_left hne]
        exact congrArg Subtype.val (u.apply_symm_apply ⟨w,hne⟩)
      constructor
      · rintro ⟨p,⟨w,hw,rfl⟩,rfl⟩
        rwa [hi w hw]
      · intro hz
        exact ⟨inv z,⟨z,hz,rfl⟩,hi z hz⟩
    have hmem (p : Fin a × Fin 2) : p ∈ L ↔ e p ∈ A := by
      rw [← hmap, Finset.mem_map']
    refine ⟨L, ⟨(hs L).2 (hmap.symm ▸ hA), (hmem x).2 hx, (hmem y).2 hy⟩, ?_⟩
    rintro K ⟨hK,hxK,hyK⟩
    apply Finset.map_injective e
    rw [hmap]
    exact P.pair_unique ((hs K).1 hK) hA (fun h => hxy (congrArg Prod.fst (e.injective h)))
      (Finset.mem_map_of_mem e hxK) (Finset.mem_map_of_mem e hyK) hx hy
  · intro x y L hL hnxy hxy hx hy
    have hK := (hs L).1 hL
    have hE := P.pair_unique hK (hJ (label x.1)).1 (e.injective.ne hnxy)
      (Finset.mem_map_of_mem e hx) (Finset.mem_map_of_mem e hy)
      (hu x ▸ hin (label x.1,x.2)) (by rw [hu, hxy]; exact hin (label y.1,y.2))
    have hcent : c ∈ L.map e := hE.symm ▸ (hJ (label x.1)).2
    obtain ⟨z,_,hz⟩ := Finset.mem_map.mp hcent
    exact hn z hz

private theorem step_ne (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide

private theorem step_step_ne (i : Fin 3) : (i + 1) + 1 ≠ i := by fin_cases i <;> decide

private theorem layer_cases (i j : Fin 3) : i = j ∨ j = i+1 ∨ i = j+1 := by
  fin_cases i <;> fin_cases j <;> decide

private def midpointBlock {A : Type*} [DecidableEq A] (a b c : A) (i : Fin 3) :
    Finset (A × Fin 3) := {(a,i), (b,i), (c,i+1)}

private theorem midpointSkeleton {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (double : Function.Bijective (fun a : A => a+a)) :
    ∃ S : Finset (Finset (A × Fin 3)), (∀ L ∈ S, L.card = 3) ∧
      (∀ {x y : A × Fin 3}, x.1 ≠ y.1 → ∃! L, L ∈ S ∧ x ∈ L ∧ y ∈ L) ∧
      (∀ {x y : A × Fin 3} {L}, L ∈ S → x ≠ y → x.1 = y.1 → x ∈ L → y ∈ L → False) := by
  let S := (Finset.univ : Finset (Finset (A × Fin 3))).filter fun L =>
    ∃ a b c i, a ≠ b ∧ a+b=c+c ∧ L = midpointBlock a b c i
  have hs (L : Finset (A × Fin 3)) : L ∈ S ↔
      ∃ a b c i, a ≠ b ∧ a+b=c+c ∧ L = midpointBlock a b c i := by simp [S]
  have hm (x : A × Fin 3) (a b c : A) (i : Fin 3) :
      x ∈ midpointBlock a b c i ↔ x = (a,i) ∨ x = (b,i) ∨ x = (c,i+1) := by simp [midpointBlock]
  have hswap (a b c : A) (i : Fin 3) : midpointBlock a b c i = midpointBlock b a c i := by
    ext x
    simp only [hm, or_left_comm]
  refine ⟨S, ?_, ?_, ?_⟩
  · intro L hL
    obtain ⟨a,b,c,i,hab,_,rfl⟩ := (hs L).1 hL
    simp [midpointBlock, hab, Ne.symm (step_ne i)]
  · have adj (a c : A) (i : Fin 3) (hac : a ≠ c) :
        ∃! L, L ∈ S ∧ (a,i) ∈ L ∧ (c,i+1) ∈ L := by
      let b := c+c-a
      have hsum : a+b = c+c := by dsimp [b]; abel
      have hab : a ≠ b := fun e => hac (double.1 (e.symm ▸ hsum))
      refine ⟨midpointBlock a b c i, ⟨(hs _).2 ⟨a,b,c,i,hab,hsum,rfl⟩,
        (hm ..).2 (Or.inl rfl), (hm ..).2 (Or.inr (Or.inr rfl))⟩, ?_⟩
      rintro L ⟨hL,hx,hy⟩
      obtain ⟨p,q,m,j,_,he,rfl⟩ := (hs L).1 hL
      have hroles : ((a,i) = (p,j) ∨ (a,i) = (q,j)) ∧ (c,i+1) = (m,j+1) := by
        have hstep := step_ne i
        have hstep2 := step_step_ne j
        rcases (hm ..).1 hx with xp|xq|xm <;> rcases (hm ..).1 hy with yp|yq|ym
        all_goals first
          | exact ⟨Or.inl xp,ym⟩
          | exact ⟨Or.inr xq,ym⟩
          | exact (hstep ((congrArg Prod.snd yp).trans (congrArg Prod.snd xp).symm)).elim
          | exact (hstep ((congrArg Prod.snd yq).trans (congrArg Prod.snd xp).symm)).elim
          | exact (hstep ((congrArg Prod.snd yp).trans (congrArg Prod.snd xq).symm)).elim
          | exact (hstep ((congrArg Prod.snd yq).trans (congrArg Prod.snd xq).symm)).elim
          | exact (hstep2 ((congrArg (fun k : Fin 3 => k+1) (congrArg Prod.snd xm)).symm.trans (congrArg Prod.snd yp))).elim
          | exact (hstep2 ((congrArg (fun k : Fin 3 => k+1) (congrArg Prod.snd xm)).symm.trans (congrArg Prod.snd yq))).elim
          | exact (hstep ((congrArg Prod.snd ym).trans (congrArg Prod.snd xm).symm)).elim
      obtain ⟨h | h, hm'⟩ := hroles
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        have hmc : c = m := congrArg Prod.fst hm'
        subst m
        have hqb : q = b := add_left_cancel (he.trans hsum.symm)
        rw [hqb]
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        have hmc : c = m := congrArg Prod.fst hm'
        subst m
        have hpb : p = b := add_left_cancel ((add_comm a p).trans (he.trans hsum.symm))
        rw [hpb, hswap]
    rintro ⟨a,i⟩ ⟨b,j⟩ hab
    change a ≠ b at hab
    rcases layer_cases i j with rfl|rfl|h
    · obtain ⟨c,hc⟩ := double.2 (a+b)
      refine ⟨midpointBlock a b c i, ⟨(hs _).2 ⟨a,b,c,i,hab,hc.symm,rfl⟩,
        (hm ..).2 (Or.inl rfl), (hm ..).2 (Or.inr (Or.inl rfl))⟩, ?_⟩
      rintro L ⟨hL,hx,hy⟩
      obtain ⟨p,q,m,k,_,he,rfl⟩ := (hs L).1 hL
      have hk := step_ne k
      have hr : ((a,i) = (p,k) ∧ (b,i) = (q,k)) ∨ ((a,i) = (q,k) ∧ (b,i) = (p,k)) := by
        rcases (hm ..).1 hx with xp|xq|xm <;> rcases (hm ..).1 hy with yp|yq|ym
        all_goals first
          | exact Or.inl ⟨xp,yq⟩
          | exact Or.inr ⟨xq,yp⟩
          | exact (hab (congrArg Prod.fst (xp.trans yp.symm))).elim
          | exact (hab (congrArg Prod.fst (xq.trans yq.symm))).elim
          | exact (hab (congrArg Prod.fst (xm.trans ym.symm))).elim
          | exact (hk ((congrArg Prod.snd ym).symm.trans (congrArg Prod.snd xp))).elim
          | exact (hk ((congrArg Prod.snd ym).symm.trans (congrArg Prod.snd xq))).elim
          | exact (hk ((congrArg Prod.snd xm).symm.trans (congrArg Prod.snd yp))).elim
          | exact (hk ((congrArg Prod.snd xm).symm.trans (congrArg Prod.snd yq))).elim
      rcases hr with ⟨hx',hy'⟩ | ⟨hx',hy'⟩ <;>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx' <;> obtain ⟨rfl,_⟩ := Prod.mk.inj hy'
      · rw [double.1 (he.symm.trans hc.symm)]
      · rw [hswap, double.1 (he.symm.trans ((add_comm b a).trans hc.symm))]
    · exact adj a b i hab
    · subst i
      simpa only [and_left_comm, and_comm] using adj b a j hab.symm
  · intro x y L hL hn he hx hy
    obtain ⟨a,b,c,i,hab,hsum,rfl⟩ := (hs L).1 hL
    have hac : a ≠ c := by
      intro e
      subst c
      exact hab (add_left_cancel hsum).symm
    have hbc : b ≠ c := by
      intro e
      subst c
      exact hab (add_right_cancel hsum)
    rcases (hm ..).1 hx with rfl|rfl|rfl <;> rcases (hm ..).1 hy with rfl|rfl|rfl <;>
      first | exact hn rfl | exact hab he | exact hab he.symm | exact hac he |
        exact hac he.symm | exact hbc he | exact hbc he.symm

/-- A one-hole group-divisible design of type `2^t 4^1`. -/
theorem twoFourGDD_exists {t : ℕ} (ht : 6 ≤ t) (hd : 3 ∣ t) :
    ∃ B, IsTwoFourGDD (t := t) B := by
  obtain ⟨k,rfl⟩ := hd
  have hk : 2 ≤ k := by omega
  by_cases hodd : Odd k
  · let : NeZero k := ⟨by omega⟩
    obtain ⟨S,hS,hh,hm⟩ := midpointSkeleton (zmod_double_bijective hodd)
    let e : ZMod k ≃ Fin k := Fintype.equivFinOfCardEq (ZMod.card k)
    exact (Nat.mul_comm k 3) ▸ inflateFill (d := 2) e (rfl : 3*2 = 3*2) S hS @hh @hm _ twoFourGDD_three
  · by_cases h2 : k % 6 = 2
    · have he : (k/2)*6 = 3*k := by omega
      obtain ⟨S,hS,hh,hm⟩ := deletedSkeleton (a := k/2) (by omega) (by omega)
      exact he ▸ inflateFill (d := 6) (Equiv.refl _) (rfl : 2*6 = 6*2) S hS @hh @hm _ twoFourGDD_six
    · have hpar : k % 2 = 0 := by
        by_contra h
        exact hodd ⟨k/2, by omega⟩
      obtain ⟨S,hS,hh,hm⟩ := deletedSkeleton (a := k) (by omega) (by omega)
      exact (Nat.mul_comm k 3) ▸ inflateFill (d := 3) (Equiv.refl _) (rfl : 2*3 = 3*2) S hS @hh @hm _ twoFourGDD_three

/-- Edges of the local factor, on labels naming the matching edges and the star.
    The four-point group's label zero is the center. -/
def LocalFactorEdge {t : ℕ} : ((Fin t × Fin 2) ⊕ Fin 4) → ((Fin t × Fin 2) ⊕ Fin 4) → Prop
  | .inl p, .inl q => p.1 = q.1 ∧ p ≠ q
  | .inr p, .inr q => (p = 0 ∨ q = 0) ∧ p ≠ q
  | _, _ => False

private def leafTriangle {t : ℕ} : Finset (LocalPoints t) :=
  ({1,2,3} : Finset (Fin 4)).map Function.Embedding.inr

private theorem leaf_mem {t : ℕ} (j : Fin 4) :
    (Sum.inr j : LocalPoints t) ∈ leafTriangle ↔ j ≠ 0 := by
  change Function.Embedding.inr j ∈ ({1,2,3} : Finset (Fin 4)).map
    (Function.Embedding.inr : Fin 4 ↪ LocalPoints t) ↔ j ≠ 0
  rw [Finset.mem_map']
  fin_cases j <;> decide

/-- Prefill the complement of the matching and star, using the given labeling of its vertices. -/
theorem prefillLocalFactor {t : ℕ} {V : Type*} [DecidableEq V] (ht : 6 ≤ t) (hd : 3 ∣ t)
    (e : ((Fin t × Fin 2) ⊕ Fin 4) ≃ V) :
    ∃ D : Blocks V, IsTripleSystem D ∧ ∀ x y, x ≠ y →
      pairMultiplicity D x y = if LocalFactorEdge (e.symm x) (e.symm y) then 0 else 1 := by
  obtain ⟨B,hB⟩ := twoFourGDD_exists ht hd
  let L : Blocks (LocalPoints t) := {leafTriangle}
  have hL : IsTripleSystem L := by
    apply isTripleSystem_iff_mem.mpr
    intro b hb
    have he : b = leafTriangle := Multiset.mem_singleton.mp hb
    subst b
    rw [leafTriangle, Finset.card_map]
    decide +kernel
  refine ⟨(B+L).map (Finset.map e.toEmbedding), (isTripleSystem_map _ _).2 (hB.1.add hL), ?_⟩
  intro x y hxy
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  have hn : x ≠ y := fun h => hxy (congrArg e h)
  change pairMultiplicity ((B+L).map (Finset.map e.toEmbedding)) (e.toEmbedding x) (e.toEmbedding y) = _
  rw [pairMultiplicity_map, e.symm_apply_apply, e.symm_apply_apply, pairMultiplicity_add, hB.2 _ _ hn]
  have hleft (p : Fin t × Fin 2) : (Sum.inl p : LocalPoints t) ∉ leafTriangle := by
    simp [leafTriangle]
  rcases x with p | p <;> rcases y with q | q
  · have hne : p ≠ q := fun h => hn (congrArg Sum.inl h)
    simp [L, pairMultiplicity, hleft, LocalFactorEdge, hne]
  · simp [L, pairMultiplicity, hleft, LocalFactorEdge]
  · simp [L, pairMultiplicity, hleft, LocalFactorEdge]
  · have hne : p ≠ q := fun h => hn (congrArg Sum.inr h)
    simp only [L, pairMultiplicity, Multiset.filter_singleton, leaf_mem, LocalFactorEdge, zero_add]
    by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> simp [hp, hq]
    · exact hne (hp.trans hq.symm)
    · exact Ne.symm hq

#print axioms twoFourGDD_exists
#print axioms prefillLocalFactor

end
end SarvateZhang
