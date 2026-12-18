module

public import ThreeWise.Reflection
public import Mathlib.Data.Finset.Max

@[expose] public section

open Finset
namespace ThreeWise
variable {n u : ℕ} {E F G : Family n} {X Y Z : Finset (Fin n)}

private def Cost (u : ℕ) (X Y Z : Finset (Fin n)) :=
  ∃ h ≤ n, h + (X \ suffix n h).card + (Y \ suffix n h).card + (Z \ suffix n h).card ≤ u

private theorem cut (X : Finset (Fin n)) {h r : ℕ} (le : h ≤ r) :
    (X \ suffix n h).card =
      (X \ suffix n r).card + (X ∩ (suffix n r \ suffix n h)).card := by
  have sub : suffix n h ⊆ suffix n r := suffix_mono le
  have e : X \ suffix n h = (X \ suffix n r) ∪ (X ∩ (suffix n r \ suffix n h)) := by
    ext i
    have : i ∈ suffix n h → i ∈ suffix n r := fun hi => sub hi
    simp only [mem_sdiff,mem_union,mem_inter]
    grind
  rw [e,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2
    (mem_sdiff.mp (mem_inter.mp hy).2).1

private theorem extend_cut {h r : ℕ} (le : h ≤ r) (hr : r ≤ n)
    (sub : suffix n r \ suffix n h ⊆ X ∪ Y ∪ Z)
    (hc : h+(X \ suffix n h).card+(Y \ suffix n h).card+(Z \ suffix n h).card ≤ u) :
    r+(X \ suffix n r).card+(Y \ suffix n r).card+(Z \ suffix n r).card ≤ u := by
  let W := suffix n r \ suffix n h
  have he : W.card = r-h := by
    unfold W
    rw [card_sdiff_of_subset (suffix_mono le),card_suffix hr,card_suffix (le.trans hr)]
  have hw : W ⊆ X ∩ W ∪ (Y ∩ W) ∪ (Z ∩ W) := by
    intro i hi
    have := sub hi
    simp only [mem_union,mem_inter] at this ⊢
    grind
  have h1 := (card_le_card hw).trans (card_union_le _ _)
  have h2 := card_union_le (X ∩ W) (Y ∩ W)
  rw [cut X le,cut Y le,cut Z le] at hc
  unfold W at *
  omega

private theorem improve (hx : Right E) (he : X ∈ E) (i p : Fin n)
    (hi : i ∈ X) (hd : i ∈ Y ∪ Z) (hip : i < p) (hp : p ∉ X ∪ Y ∪ Z)
    (ih : ∀ A ∈ E, (X ∪ Y ∪ Z).card < (A ∪ Y ∪ Z).card → Cost u A Y Z) :
    Cost u X Y Z := by
  let V := (X ∪ Y ∪ Z)ᶜ.filter (fun j => i < j)
  obtain ⟨j,hj,hmin⟩ := exists_min_image V id
    ⟨p,mem_filter.mpr ⟨mem_compl.mpr hp,hip⟩⟩
  obtain ⟨hj0,hij⟩ := mem_filter.mp hj
  have hj' := mem_compl.mp hj0
  have hnot : j ∉ X := fun h => hj' (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl h))))
  let A := insert j (X.erase i)
  have hu : A ∪ Y ∪ Z = insert j (X ∪ Y ∪ Z) := by
    ext a
    have hei : a = i → a ∈ Y ∪ Z := fun e => e.symm ▸ hd
    simp only [A,mem_insert,mem_erase,mem_union] at hei ⊢
    grind
  obtain ⟨h,hn,hc⟩ := ih A (hx X he i hi j hij hnot) (by
    rw [hu,card_insert_of_notMem hj']; omega)
  have both (r : ℕ) (hr : n ≤ i.val+r) : X \ suffix n r = A \ suffix n r := by
    ext a
    have hi' : a = i → a ∈ suffix n r := fun e => e.symm ▸ mem_suffix.mpr hr
    have hj'' : a = j → a ∈ suffix n r := by
      rintro rfl
      rw [mem_suffix]
      omega
    simp only [A,mem_insert,mem_sdiff,mem_erase]
    grind
  by_cases h1 : n ≤ i.val+h
  · exact ⟨h,hn,by rw [both h h1]; exact hc⟩
  by_cases h2 : n ≤ j.val+h
  · have sub : suffix n (n-i.val) \ suffix n h ⊆ A ∪ Y ∪ Z := by
      intro a ha
      rw [hu,mem_insert]
      right
      rw [mem_sdiff,mem_suffix,mem_suffix] at ha
      by_contra hv
      have hl : i < a := by
        by_contra! haa
        have eq : a = i := by apply Fin.ext; omega
        exact hv (eq.symm ▸ mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hi))))
      have hjle : j ≤ a := hmin a (mem_filter.mpr ⟨mem_compl.mpr hv,hl⟩)
      omega
    refine ⟨n-i.val,by omega,?_⟩
    rw [both _ (by omega)]
    exact extend_cut (by omega) (by omega) sub hc
  · have eq : A \ suffix n h = insert j ((X \ suffix n h).erase i) := by
      ext a
      have hj'' : a = j → a ∉ suffix n h := by rintro rfl; exact mt mem_suffix.mp h2
      simp only [A,mem_insert,mem_sdiff,mem_erase]
      grind
    have hit := mem_sdiff.mpr ⟨hi,mt mem_suffix.mp h1⟩
    rw [eq,card_insert_of_notMem (fun h => hnot (mem_sdiff.mp (mem_erase.mp h).2).1),
      card_erase_of_mem hit] at hc
    have := card_pos.mpr ⟨i,hit⟩
    exact ⟨h,hn,by omega⟩


private theorem Cost.rotate (hc : Cost u X Y Z) : Cost u Y Z X := by
  obtain ⟨h,hn,hh⟩ := hc
  exact ⟨h,hn,by omega⟩

/-- Greedy proof of the suffix criterion. A repeated label can be moved to
the next vacancy. Every cut crossed by that move extends back over a full interval. -/
theorem prefix_of_right (hE : Right E) (_hF : Right F) (hG : Right G)
    (hc : Cross u E F G) : Prefix u E F G := by
  suffices ∀ m : ℕ, ∀ X ∈ E, ∀ Y ∈ F, ∀ Z ∈ G,
      u < (X ∪ Y ∪ Z).card + m → Cost u X Y Z from
    fun X hx Y hy Z hz => this (u+1) X hx Y hy Z hz (by omega)
  intro m
  induction m with
  | zero =>
    intro X hx Y hy Z hz lt
    have := hc X hx Y hy Z hz
    omega
  | succ m ih =>
    intro X hx Y hy Z hz lt
    have hu := hc X hx Y hy Z hz
    by_cases htop : (X ∪ Y ∪ Z)ᶜ = ∅
    · have he : X ∪ Y ∪ Z = univ := by simpa using congrArg (fun A : Finset (Fin n) => Aᶜ) htop
      rw [he,card_fin] at hu
      have hall : suffix n n = univ := by ext; simp
      exact ⟨n,le_rfl,by simpa [hall,Finset.sdiff_eq_inter_compl] using hu⟩
    obtain ⟨p,hp,hmax⟩ := exists_max_image (X ∪ Y ∪ Z)ᶜ id (nonempty_iff_ne_empty.mpr htop)
    have hp' := mem_compl.mp hp
    let h := n-1-p.val
    let W := suffix n h
    have sub : W ⊆ X ∪ Y ∪ Z := by
      intro i hi
      by_contra he
      have : i ≤ p := hmax i (mem_compl.mpr he)
      rw [show W = suffix n h from rfl,mem_suffix] at hi
      unfold h at hi
      omega
    have below (i : Fin n) (hi : i ∉ W) (hm : i ∈ X ∪ Y ∪ Z) : i < p := by
      have : i ≠ p := by rintro rfl; contradiction
      change i ∉ suffix n (n-1-p.val) at hi
      rw [mem_suffix] at hi
      omega
    by_cases hx' : Disjoint (X \ W) (Y \ W)
    · by_cases hz' : Disjoint ((X \ W) ∪ (Y \ W)) (Z \ W)
      · have eq : (X ∪ Y ∪ Z) \ W = (X \ W) ∪ (Y \ W) ∪ (Z \ W) := by
          ext
          simp only [mem_union,mem_sdiff]
          grind
        have he := card_sdiff_add_card_eq_card sub
        rw [eq,card_union_of_disjoint hz',card_union_of_disjoint hx'] at he
        have hw : W.card = h := card_suffix (by unfold h; omega)
        refine ⟨h,by unfold h; omega,?_⟩
        change h + (X \ W).card + (Y \ W).card + (Z \ W).card ≤ u
        omega
      obtain ⟨i,hi,hz''⟩ := not_disjoint_iff.mp hz'
      obtain ⟨hiZ,hiW⟩ := mem_sdiff.mp hz''
      have hiXY : i ∈ X ∪ Y := by
        simp only [mem_union,mem_sdiff] at hi ⊢
        grind
      have hip := below i hiW (mem_union.mpr (Or.inr hiZ))
      have hrot : Z ∪ X ∪ Y = X ∪ Y ∪ Z := by ac_rfl
      apply Cost.rotate
      refine improve hG hz i p hiZ hiXY hip (by rwa [hrot]) ?_
      intro A ha hlt
      rw [hrot,show A ∪ X ∪ Y = X ∪ Y ∪ A by ac_rfl] at hlt
      exact (ih X hx Y hy A ha (by omega)).rotate.rotate
    obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hx'
    obtain ⟨hiX,hiW⟩ := mem_sdiff.mp hi
    have hip := below i hiW (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hiX))))
    exact improve hE hx i p hiX (mem_union.mpr (Or.inl (mem_sdiff.mp hj).1)) hip hp'
      (fun A ha hlt => ih A ha Y hy Z hz (by omega))

end ThreeWise

namespace ThreeWise
variable {n u k j b : ℕ} {E F G : Family n}

structure Witness (E : Family n) (k : ℕ) : Prop where
  sparse : ∃ X ∈ E, X.card = k ∧ Sparse 4 X
  small : 5*k ≤ n

theorem witness_rigidity (hE : Right E) (hF : Right F) (hG : Right G)
    (hc : Cross u E F G) (hs : k+j+b = u)
    (wk : Witness E k) (wj : Witness F j) (wb : Witness G b)
    (hp : S n k * S n j * S n b ≤ E.card * F.card * G.card) :
    E = ball univ k ∧ F = ball univ j ∧ G = ball univ b := by
  subst u
  obtain ⟨X,hx,cx,sx⟩ := wk.sparse
  obtain ⟨Y,hy,cy,sy⟩ := wj.sparse
  obtain ⟨Z,hz,cz,sz⟩ := wb.sparse
  have hc' : Cross (j+b+k) F G E := by
    intro A ha B hb C hh
    simpa [union_assoc,union_comm,union_left_comm,add_assoc,add_comm,add_left_comm]
      using hc C hh A ha B hb
  have hc'' : Cross (b+k+j) G E F := by
    intro A ha B hb C hh
    simpa [union_assoc,union_comm,union_left_comm,add_assoc,add_comm,add_left_comm]
      using hc B hb C hh A ha
  exact reflection_rigidity E F G hc wk.small wj.small wb.small
    (reflect (prefix_of_right hE hF hG hc) hy hz cy cz sy sz)
    (reflect (prefix_of_right hF hG hE hc') hz hx cz cx sz sx)
    (reflect (prefix_of_right hG hE hF hc'') hx hy cx cy sx sy) hp

end ThreeWise
