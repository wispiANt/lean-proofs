module

-- Adapted from EF.Reversal (Apache-2.0). Use local weight identity for ball cardinalities.
public import Many.Exchange

@[expose] public section


/-! The fiber lemmas are adapted from ThreeWise.Unshift.
Extend a disjoint pair to a full tuple, then use ThreeWise.consensus
on just three indices to propagate the orientation to every factor. -/
open Finset
namespace ThreeWise.General
open EF (mem_ball)
variable {n a b c u : ℕ} {x y : Fin n} {E F G : Family n} {A B C D : Finset (Fin n)}
private theorem same_card (h : compress x y E = ball C a) :
    E.card = (ball C a).card := by rw [← h,compress_card]

private theorem fixed (h : compress x y E = ball C a) (hn : ¬ (x ∈ C ∧ y ∉ C)) :
    E = ball C a := by
  apply eq_of_subset_of_card_le _ (same_card h).ge
  intro X hx
  have hm : move E x y X ∈ ball C a := h ▸ mem_image_of_mem _ hx
  unfold move at hm
  split at hm
  · next he =>
    rw [mem_ball] at hm ⊢
    by_cases hxy : x ∈ C
    · have hy : y ∈ C := by tauto
      have eq : sw x y X ∩ C = sw x y (X ∩ C) := by
        rw [show sw x y (X ∩ C) = sw x y X ∩ sw x y C from map_inter _ _,
          sw_fixed (iff_of_true hxy hy)]
      rwa [eq,card_sw] at hm
    refine (card_le_card ?_).trans hm
    intro i hi
    obtain ⟨hi,hc⟩ := mem_inter.mp hi
    have hh : i ≠ x := by rintro rfl; contradiction
    exact mem_inter.mpr ⟨by
      have ne : i ≠ y := by rintro rfl; exact he.2.1 hi
      simpa [Equiv.swap_apply_of_ne_of_ne hh ne] using hi,hc⟩
  exact hm

private def choice (E : Family n) (C : Finset (Fin n)) (A : Finset (Fin n)) :=
  A ∪ Cᶜ ∈ E

private def rep (E : Family n) (C : Finset (Fin n)) (x y : Fin n) (A : Finset (Fin n)) :=
  if A ∪ Cᶜ ∈ E then A ∪ Cᶜ else sw x y (A ∪ Cᶜ)

private theorem rep_spec (h : compress x y E = ball C a) (hx : x ∈ C) (hy : y ∉ C)
    (ha : A ∈ (C.erase x).powersetCard a) :
    rep E C x y A ∈ E ∧ A ⊆ rep E C x y A ∧ Cᶜ.erase y ⊆ rep E C x y A ∧
    (choice E C A → y ∈ rep E C x y A) ∧ (¬choice E C A → x ∈ rep E C x y A) := by
  obtain ⟨hs,he⟩ := mem_powersetCard.mp ha
  have hb : A ∪ Cᶜ ∈ compress x y E := by
    rw [h,mem_ball,show (A ∪ Cᶜ) ∩ C = A by
      ext i
      have : i ∈ A → i ∈ C := fun h => (mem_erase.mp (hs h)).2
      simp only [mem_inter,mem_compl,mem_union]
      tauto,he]
  have hh := (compress_mem.mp hb).1
  unfold rep choice
  split
  · next h0 =>
    exact ⟨h0,subset_union_left,(erase_subset _ _).trans subset_union_right,
      fun _ => mem_union.mpr (Or.inr (mem_compl.mpr hy)),fun h' => (h' h0).elim⟩
  · next h0 =>
    refine ⟨hh.resolve_left h0,?_,?_,fun h' => (h0 h').elim,fun _ => by simp [hy]⟩
    · intro i hi
      obtain ⟨hn,hc⟩ := mem_erase.mp (hs hi)
      have hn' : i ≠ y := by rintro rfl; contradiction
      simp [Equiv.swap_apply_of_ne_of_ne hn hn',hi]
    · intro i hi
      obtain ⟨hn,hc⟩ := mem_erase.mp hi
      have hn' : i ≠ x := by rintro rfl; exact mem_compl.mp hc hx
      simp [Equiv.swap_apply_of_ne_of_ne hn' hn,mem_compl.mp hc]

private theorem extend_top (hx : x ∈ C) (le : a < C.card)
    (hX : A ∈ ball C a) (hn : x ∉ A) :
    ∃ B ∈ (C.erase x).powersetCard a, A ⊆ B ∪ Cᶜ := by
  have sub : A ∩ C ⊆ C.erase x := by
    intro i hi
    obtain ⟨hi,hc⟩ := mem_inter.mp hi
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,hc⟩
  obtain ⟨B,hb,hs,he⟩ := exists_subsuperset_card_eq sub (mem_ball.mp hX)
    (by rw [card_erase_of_mem hx]; omega)
  refine ⟨B,mem_powersetCard.mpr ⟨hs,he⟩,?_⟩
  intro i hi
  by_cases h : i ∈ C
  · exact mem_union.mpr (Or.inl (hb (mem_inter.mpr ⟨hi,h⟩)))
  exact mem_union.mpr (Or.inr (mem_compl.mpr h))

private theorem recover (h : compress x y E = ball C a) (he : Down E)
    (hx : x ∈ C) (le : a < C.card)
    (hh : ∀ A ∈ (C.erase x).powersetCard a, choice E C A) : E = ball C a := by
  symm
  apply eq_of_subset_of_card_le _ (same_card h).le
  intro X hX
  by_cases hi : x ∈ X
  · exact ((compress_mem.mp (show X ∈ compress x y E by rwa [h])).2.1 hi).1
  obtain ⟨A,hA,hs⟩ := extend_top hx le hX hi
  exact he _ (hh A hA) X hs

private theorem recover_sw (h : compress x y E = ball C a) (he : Down E)
    (hx : x ∈ C) (hy : y ∉ C) (le : a < C.card)
    (hh : ∀ A ∈ (C.erase x).powersetCard a, ¬choice E C A) : E = ball (sw x y C) a := by
  symm
  apply eq_of_subset_of_card_le
  · intro X hX
    have hs : sw x y X ∈ ball C a := by
      have eq : sw x y X ∩ C = sw x y (X ∩ sw x y C) := by
        rw [show sw x y (X ∩ sw x y C) = sw x y X ∩ sw x y (sw x y C) from map_inter _ _,sw_sw]
      rwa [mem_ball,eq,card_sw,← mem_ball]
    by_cases hi : x ∈ sw x y X
    · have hm := ((compress_mem.mp (show sw x y X ∈ compress x y E by rwa [h])).2.1 hi).2
      simpa using hm
    obtain ⟨A,hA,hsub⟩ := extend_top hx le hs hi
    have hm := (rep_spec h hx hy hA).1
    rw [rep,if_neg (show A ∪ Cᶜ ∉ E from hh A hA)] at hm
    exact he _ hm X (by simpa using sw_mono x y hsub)
  · rw [same_card h,← EF.weight_one (EF.ball _ _),← EF.weight_one (EF.ball (sw x y C) a), EF.weight_ball, EF.weight_ball,card_sw]


variable {r : ℕ} {K : Fin r → ℕ} {H : Fin r → Family n}

private theorem fill (V W : Finset (Fin n)) (S : Finset (Fin r))
    (sub : W ⊆ V) (le : W.card + ∑ i ∈ S, K i ≤ V.card) :
    ∃ T : Fin r → Finset (Fin n), (∀ i ∈ S, T i ∈ V.powersetCard (K i)) ∧
      (W ∪ S.biUnion T).card = W.card + ∑ i ∈ S, K i := by
  induction S using Finset.induction_on generalizing W with
  | empty => exact ⟨fun _ => ∅,by simp⟩
  | @insert i S hi ih =>
    rw [sum_insert hi] at le
    obtain ⟨A,ha,hd⟩ := disjoint_choice sub (show W.card + K i ≤ V.card by omega)
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
    obtain ⟨T,ht,he⟩ := ih (W ∪ A) (union_subset sub sa)
      (by rw [card_union_of_disjoint hd];omega)
    refine ⟨Function.update T i A,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · rwa [Function.update_self]
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ h))]
      exact ht j h
    have eq : S.biUnion (Function.update T i A) = S.biUnion T := by
      apply biUnion_congr rfl
      intro j hj
      exact Function.update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _
    rw [biUnion_insert,Function.update_self,eq,← union_assoc,he,card_union_of_disjoint hd,
      ca,sum_insert hi,add_assoc]

private theorem agree_pair (hc : EF.UnionBound u H) (hx : x ∈ C) (hy : y ∉ C)
    (hu : n-C.card + ∑ i, K i = u) (hn : u < n)
    (im : ∀ i, compress x y (H i) = ball C (K i))
    {i j : Fin r} (hne : i ≠ j)
    (ha : A ∈ (C.erase x).powersetCard (K i))
    (hb : B ∈ (C.erase x).powersetCard (K j)) (hab : Disjoint A B) :
    choice (H i) C A ↔ choice (H j) C B := by
  let S := (univ.erase i).erase j
  have sum : (∑ k, K k) = K i + K j + ∑ k ∈ S, K k := by
    unfold S
    rw [add_assoc,add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm,mem_univ _⟩),
      add_sum_erase _ _ (mem_univ _)]
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
  obtain ⟨sb,cb⟩ := mem_powersetCard.mp hb
  have size : (A ∪ B).card = K i + K j := by rw [card_union_of_disjoint hab,ca,cb]
  obtain ⟨T,ht,he⟩ := fill (K := K) (C.erase x) (A ∪ B) S (union_subset sa sb)
    (by rw [card_erase_of_mem hx];omega)
  let U := A ∪ B ∪ S.biUnion T
  have sub : U ⊆ C.erase x := by
    refine union_subset (union_subset sa sb) ?_
    intro z hz
    obtain ⟨k,hk,hz⟩ := mem_biUnion.mp hz
    exact (mem_powersetCard.mp (ht k hk)).1 hz
  have cu : U.card = ∑ k, K k := he.trans (by rw [size,sum])
  let D := fun k => if k = i then A else if k = j then B else T k
  have hd (k) : D k ∈ (C.erase x).powersetCard (K k) := by
    by_cases hi : k = i
    · subst k; simpa [D] using ha
    by_cases hj : k = j
    · subst k; simpa [D,hne.symm] using hb
    simpa [D,hi,hj] using ht k (by simp [S,hi,hj])
  let R := fun k => rep (H k) C x y (D k)
  let W := univ.biUnion R
  have hw : W.card ≤ u := hc R fun k => (rep_spec (im k) hx hy (hd k)).1
  have inc (k) : R k ⊆ W := fun _ h => mem_biUnion.mpr ⟨k,mem_univ _,h⟩
  have contain (k) : D k ⊆ W := (rep_spec (im k) hx hy (hd k)).2.1.trans (inc k)
  have su : U ⊆ W := by
    refine union_subset (union_subset (by simpa [D] using contain i)
      (by simpa [D,hne.symm] using contain j)) ?_
    intro z hz
    obtain ⟨k,hk,hz⟩ := mem_biUnion.mp hz
    simp only [S,mem_erase] at hk
    exact contain k (by simpa [D,hk.1,hk.2.1] using hz)
  have no : ¬ (x ∈ W ∧ y ∈ W) := by
    rintro ⟨xt,yt⟩
    have dis : Disjoint Cᶜ U := disjoint_left.mpr fun _ h h' =>
      mem_compl.mp h (mem_erase.mp (sub h')).2
    have ne : x ∉ Cᶜ ∪ U := by
      intro h
      exact (mem_union.mp h).elim (fun h' => mem_compl.mp h' hx)
        (fun h' => (mem_erase.mp (sub h')).1 rfl)
    have fs : Cᶜ ⊆ W := by
      intro z hz
      by_cases e : z = y
      · exact e.symm ▸ yt
      exact inc i ((rep_spec (im i) hx hy (hd i)).2.2.1 (mem_erase.mpr ⟨e,hz⟩))
    have hh := card_le_card (insert_subset xt (union_subset fs su))
    rw [card_insert_of_notMem ne,card_union_of_disjoint dis,card_compl,Fintype.card_fin,cu] at hh
    omega
  have hyW (k) (h : choice (H k) C (D k)) : y ∈ W :=
    inc k ((rep_spec (im k) hx hy (hd k)).2.2.2.1 h)
  have hxW (k) (h : ¬ choice (H k) C (D k)) : x ∈ W :=
    inc k ((rep_spec (im k) hx hy (hd k)).2.2.2.2 h)
  have eq : choice (H i) C (D i) ↔ choice (H j) C (D j) :=
    ⟨fun h => by_contra fun hn => no ⟨hxW j hn,hyW i h⟩,
     fun h => by_contra fun hn => no ⟨hxW i hn,hyW j h⟩⟩
  simpa [D,hne.symm] using eq

-- Cross Many also needs the two-row case when t ≥ 2.
theorem unshiftGeneral (hr : 2 ≤ r) (slack : 3 ≤ r ∨ u+2 ≤ n) (hc : EF.UnionBound u H) (hd : ∀ i, Down (H i))
    (hu : n-C.card + ∑ i, K i = u) (hn : u < n)
    (im : ∀ i, compress x y (H i) = ball C (K i)) :
    ∃ V : Finset (Fin n), V.card = C.card ∧ ∀ i, H i = ball V (K i) := by
  by_cases h : x ∈ C ∧ y ∉ C
  case neg => exact ⟨C,rfl,fun i => fixed (im i) h⟩
  obtain ⟨hx,hy⟩ := h
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,by omega⟩
  have ij : i ≠ j := by simp [i,j]
  have hle : (∑ z, K z) ≤ (C.erase x).card := by rw [card_erase_of_mem hx]; omega
  have bound (z) : K z < C.card := by
    have h := single_le_sum (f := K) (fun _ _ => Nat.zero_le _) (mem_univ z)
    omega
  have sub (S : Finset (Fin r)) : ∑ z ∈ S, K z ≤ (C.erase x).card :=
    (sum_le_sum_of_subset (subset_univ S)).trans hle
  have orientation : ∃ t : Prop, ∀ A ∈ (C.erase x).powersetCard (K i), choice (H i) C A ↔ t := by
    rcases slack with h3|h2
    · have three : 3 ≤ r := h3
      let k : Fin r := ⟨2,by omega⟩
      have ik : i ≠ k := by simp [i,k]
      have jk : j ≠ k := by simp [j,k]
      have hh : K i + K j + K k ≤ (C.erase x).card := by
        simpa [ij,ik,jk,add_assoc] using sub {i,j,k}
      obtain ⟨t,hp,_,_⟩ := consensus (choice (H i) C) (choice (H j) C) (choice (H k) C) hh
        (fun _ ha _ hb _ hc' hab hd' =>
          ⟨agree_pair hc hx hy hu hn im ij ha hb hab,
            agree_pair hc hx hy hu hn im ik ha hc' (disjoint_union_left.mp hd').1⟩)
      exact ⟨t,hp⟩
    · have hsum : K i + K j ≤ ∑ z, K z := by
        simpa [ij] using (sum_le_sum_of_subset (f := K) (subset_univ {i,j}))
      have room : K i + K j + 1 ≤ (C.erase x).card := by rw [card_erase_of_mem hx]; omega
      obtain ⟨A,ha⟩ := powersetCard_nonempty.mpr (show K i ≤ (C.erase x).card by omega)
      exact ⟨choice (H i) C A,fun X hX => same (choice (H i) C) (choice (H j) C)
        (fun _ ha _ hb h => agree_pair hc hx hy hu hn im ij ha hb h) room hX ha⟩
  obtain ⟨t,hp⟩ := orientation
  have ht (z) (A) (ha : A ∈ (C.erase x).powersetCard (K z)) : choice (H z) C A ↔ t := by
    by_cases e : z = i
    · subst z; exact hp A ha
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
    have le : A.card + K i ≤ (C.erase x).card := by simpa [ca,e] using sub {z,i}
    obtain ⟨B,hb,hab⟩ := disjoint_choice sa le
    exact (agree_pair hc hx hy hu hn im e ha hb hab).trans (hp B hb)
  by_cases h0 : t
  · exact ⟨C,rfl,fun z => recover (im z) (hd z) hx (bound z)
      fun A ha => (ht z A ha).mpr h0⟩
  exact ⟨sw x y C,card_sw _ _ _,fun z => recover_sw (im z) (hd z) hx hy (bound z)
    fun A ha => mt (ht z A ha).mp h0⟩
theorem unshift (hr : 3 ≤ r) (hc : EF.UnionBound u H) (hd : ∀ i, Down (H i))
    (hu : n-C.card + ∑ i, K i = u) (hn : u < n)
    (im : ∀ i, compress x y (H i) = ball C (K i)) :
    ∃ V : Finset (Fin n), V.card = C.card ∧ ∀ i, H i = ball V (K i) :=
  unshiftGeneral (by omega) (Or.inl hr) hc hd hu hn im
end ThreeWise.General

namespace EF
variable {r n u t : ℕ} {F G : Fin r → Family n}

theorem shift_eq_three (x y : Fin n) (H : Family n) :
    shift x y H = ThreeWise.compress x y H := by
  have eq : step x y H = ThreeWise.move H x y := by
    funext A
    by_cases h : x ∈ A ∧ y ∉ A
    · simp only [step,Shifts,move,ThreeWise.move,ThreeWise.sw_eq h.1 h.2]
      split <;> simp_all
    simp [step,Shifts,ThreeWise.move,show ¬ (x ∈ A ∧ y ∉ A ∧ move x y A ∉ H) from
      fun he => h ⟨he.1,he.2.1⟩, show ¬ (x ∈ A ∧ y ∉ A ∧ ThreeWise.sw x y A ∉ H) from
      fun he => h ⟨he.1,he.2.1⟩]
  rw [shift,eq,ThreeWise.compress]

theorem Reachable.recover (h : Reachable F G) (hr : 3 ≤ r) (hu : UnionBound u F)
    (hd : ∀ i, Downward (F i)) (hn : u < n) {a : Fin r → ℕ}
    {C : PointSet n} (hs : n-C.card + ∑ i, a i = u)
    (he : ∀ i, G i = ball C (a i)) :
    ∃ V : PointSet n, V.card = C.card ∧ ∀ i, F i = ball V (a i) := by
  induction h generalizing C with
  | refl => exact ⟨C,rfl,he⟩
  | @next H x y h hxy ih =>
    obtain ⟨hc,hd',_⟩ := h.invariants hu hd (1 : ℕ)
    simp_rw [shift_eq_three] at he
    obtain ⟨W,hw,hf⟩ := ThreeWise.General.unshift hr hc hd' hs hn he
    obtain ⟨V,hv,hf⟩ := ih (C := W) (by rwa [hw]) hf
    exact ⟨V,hv.trans hw,hf⟩

end EF
