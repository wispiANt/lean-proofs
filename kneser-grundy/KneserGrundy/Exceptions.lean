module

public import KneserGrundy.Path
public import KneserGrundy.Bounds

public section
namespace KneserGrundy.Pairs
open Finset
variable {n r m : ℕ} {P : Pairs n r m} {x : Fin n} {I J : Finset (Fin m)}

theorem one_pair {L R : Finset (Finset (Fin (n-1)))} {s t}
    (hr : 2 ≤ r) (hn : 3*r ≤ n) (hs : s ∈ L) (ht : t ∈ R) :
    (n-1-#(s ∪ t)).choose (r-1) ≤ #(common (n-r) L R) := by
  let D := powersetCard (r-1) (s ∪ t)ᶜ
  have he : #D = (n-1-#(s ∪ t)).choose (r-1) := by
    rw [show D = powersetCard _ _ from rfl,card_powersetCard,card_compl,Fintype.card_fin]
  rw [← he]
  apply card_le_card_of_injOn (fun u => uᶜ) _ compl_injective.injOn
  intro u hu
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hu
  have hcard : #uᶜ = n-r := by rw [card_compl,Fintype.card_fin,hc]; omega
  have hst : s ∪ t ⊆ uᶜ := fun i hi => mem_compl.mpr fun hi' => mem_compl.mp (hsub hi') hi
  exact mem_inter.mpr ⟨mem_upper.mpr ⟨hcard,s,hs,subset_union_left.trans hst⟩,
    mem_upper.mpr ⟨hcard,t,ht,subset_union_right.trans hst⟩⟩

theorem Split.two_le (h : P.Split x I J) (hr : 2 ≤ r) (hn : 3*r ≤ n)
    (hk : (n-1).choose (r-1) < m) (he : #(outIx x P.A I) = #(outIx x P.B J)) :
    2 ≤ #(outIx x P.B J) := by
  have hd := h.deficit (by omega) hk
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(outIx x P.A I) by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #(outIx x P.B J) by omega)
  have ha : dropCenter x (P.A i) ∈ outside x P.A I := mem_image_of_mem _ hi
  have hb : dropCenter x (P.B j) ∈ outside x P.B J := mem_image_of_mem _ hj
  have hu := card_union_le (dropCenter x (P.A i)) (dropCenter x (P.B j))
  have hsum := card_union_add_card_inter (dropCenter x (P.A i)) (dropCenter x (P.B j))
  rw [outside_size P.sizeA _ ha,outside_size P.sizeB _ hb] at hu hsum
  have hcount := one_pair hr hn ha hb
  have hpos := Nat.choose_pos (show r-1 ≤ n-1-#(dropCenter x (P.A i) ∪ dropCenter x (P.B j)) by omega)
  by_contra! hsmall
  have hij : i < j := by
    apply lt_of_le_of_ne (h.order _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1)
    rintro rfl
    have := card_pos.mpr (show (I ∩ J).Nonempty from
      ⟨i,mem_inter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hj).1⟩⟩)
    omega
  have hinter : 0 < #(dropCenter x (P.A i) ∩ dropCenter x (P.B j)) := by
    apply card_pos.mpr
    obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp (P.cross i j hij).2
    have hyx : y ≠ x := fun he => (mem_filter.mp hi).2 (he ▸ hy)
    obtain ⟨z,hz⟩ := (off_range x y).mpr hyx
    exact ⟨z,mem_inter.mpr ⟨by simp [dropCenter,hz,hy],by simp [dropCenter,hz,hy']⟩⟩
  have hc := Nat.choose_le_choose (r-1)
    (show r ≤ n-1-#(dropCenter x (P.A i) ∪ dropCenter x (P.B j)) by omega)
  rw [Nat.choose_symm (by omega : 1 ≤ r),Nat.choose_one_right] at hc
  omega

theorem counter (P : Pairs n r m) (hr : 2 ≤ r) (hn : 3*r ≤ n) (hk : (n-1).choose (r-1) < m)
    (hlex : LexBound n r) (x : Fin n) :
    ∃ t d : ℕ, t+d ≤ m ∧ d ≤ 1 ∧ P.a x t + d = P.b x t ∧
      P.a x (t+d) = P.b x t ∧ P.Split x (pre m (t+d)) (post m t) ∧
      #(pre m (t+d) ∩ post m t) = d ∧ 2 ≤ P.b x t ∧
      2 * P.b x t ≤ (r+r).choose r + #(P.family.filter fun s => x ∉ s) + 1 ∧
      Finite.B n r (P.b x t) (P.b x t) < 2 * P.b x t := by
  obtain ⟨t,d,ht,hd,he,he',hs,hi⟩ := P.balance x
  refine ⟨t,d,ht,hd,he,he',hs,hi,hs.two_le hr hn hk he',?_⟩
  have hcap := hs.cap
  have hdef := hs.lex_deficit (by omega) hk hlex
  unfold a b at *
  rw [he',hi] at hcap hdef
  omega

theorem upper_balanced (P : Pairs n r m) (hr : 2 ≤ r) (hn : 3*r ≤ n)
    (hlex : LexBound n r) (hnum : Finite.Balanced n r) : m ≤ (n-1).choose (r-1) := by
  by_contra! hk
  obtain ⟨u,hu,hur,hbudget,hbound⟩ := hnum
  obtain ⟨x,hx⟩ := P.diversity hu hur (by omega) hbudget hk
  obtain ⟨t,_,_,_,_,_,_,_,hl,hcap,hdef⟩ := P.counter hr hn hk hlex x
  exact hdef.not_ge (hbound _ hl (by omega))

theorem upper16 (P : Pairs 16 5 m) (hlex : LexBound 16 5) : m ≤ (16-1).choose (5-1) := by
  by_contra! hk
  obtain ⟨x,hx⟩ := P.diversity (u := 4) (by decide) (by decide) (by decide)
    (by decide +kernel) hk
  obtain ⟨t,d,ht,hd,he,_,_,_,hl,hcap,hdef⟩ := P.counter (by decide) (by decide) hk hlex x
  have hx' : #(P.family.filter fun s => x ∉ s) < 11 := hx
  have hu : 2 * P.b x t ≤ 252 + #(P.family.filter fun s => x ∉ s) + 1 := hcap
  by_cases hg : P.b x t ≤ 63 ∨ 67 ≤ P.b x t
  · exact hdef.not_ge (Finite.balanced16 (by omega) (by omega) hg)
  obtain ⟨i,_,hi⟩ := Finite.gap16 (P.start x) (P.step x (t := t) (by omega))
    (by omega) (by omega) (by omega) (by omega)
  exact (P.ordinary_deficit x i (by decide) hk hlex).not_ge hi

end KneserGrundy.Pairs
