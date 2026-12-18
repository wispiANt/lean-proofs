module

public import FW.Five

@[expose] public section

/-! The five-coordinate proof by sorted support lengths. -/
namespace FW.Five
open Finset Cells
noncomputable section
abbrev Rows := Fin 3 → Family 5
variable {F : Rows} {i j k : Fin 3}

theorem suffix_mono {a b : ℕ} (h : a ≤ b) : suffix a ⊆ suffix b := by
  intro x hx
  simp only [suffix,mem_filter] at *
  exact ⟨mem_univ _,by omega⟩

theorem contained {E : Family 5} (hd : Downward E) (hr : Right E)
    {X} (hx : X ∈ E) : X ⊆ suffix (len E) := by
  rw [← support_eq hr]
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,hd _ hx _ (singleton_subset_iff.mpr hi)⟩

theorem supplied {E : Family 5} (hr : Right E) {a : ℕ} (ha : a ≤ len E)
    {x} (hx : x ∈ suffix a) : {x} ∈ E := by
  have ht := suffix_mono ha hx
  rw [← support_eq hr] at ht
  exact (mem_filter.mp ht).2

theorem allowed_sub (hc : UnionBound 3 F) (hd : ∀ i, Downward (F i))
    (hr : ∀ i, Right (F i)) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a b c : ℕ} (hi : len (F i) ≤ a) (hj : b ≤ len (F j)) (hk : c ≤ len (F k)) :
    F i ⊆ allowed a b c := by
  intro X hx
  refine mem_filter.mpr ⟨mem_univ _,(contained (hd i) (hr i) hx).trans (suffix_mono hi),?_⟩
  intro y hy z hz
  let W := fun l => if l = i then X else if l = j then {y} else ({z} : PointSet 5)
  have all : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by omega
  have h : ∀ l, W l ∈ F l := by
    intro l
    rcases all l with rfl|rfl|rfl
    · simpa [W] using hx
    · simpa [W,hij.symm] using supplied (hr _) hj hy
    · simpa [W,hik.symm,hjk.symm] using supplied (hr _) hk hz
  apply le_trans _ (hc W h)
  apply card_le_card
  intro x hx
  simp only [mem_union,mem_singleton] at hx
  rcases hx with (hx|rfl)|rfl
  · exact mem_biUnion.mpr ⟨i,mem_univ _,by simpa [W] using hx⟩
  · exact mem_biUnion.mpr ⟨j,mem_univ _,by simp [W,hij.symm]⟩
  exact mem_biUnion.mpr ⟨k,mem_univ _,by simp [W,hik.symm,hjk.symm]⟩

theorem absent_bound {G : Family 5} (h : Downward G) :
    mass Q G ≤ mass Q (absent G) := by
  have ht := mass_mono Q_pos Q_lt_one h.nested
  rw [mass_split]
  linarith only [mul_le_mul_of_nonneg_left ht Q_pos.le]

theorem small_support (hc : UnionBound 3 F) (hne : ∀ i, (F i).Nonempty)
    (hd : ∀ i, Downward (F i)) (hr : ∀ i, Right (F i))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : len (F i) ≤ 1) :
    ∃ d : ℕ, (d=4 ∨ d=5) ∧ mass Q (F i) ≤ P^d ∧
      mass Q (F j)+mass Q (F k) ≤ val (pair d d) := by
  by_cases h0 : len (F i) = 0
  · refine ⟨5,.inr rfl,?_,pair_total (partner_pair hc hne hjk) (by decide) (hne j) (hne k)⟩
    have hs : F i ⊆ {∅} := by
      intro X hx
      have h := contained (hd i) (hr i) hx
      rw [h0,show suffix 0 = ∅ by decide +kernel] at h
      exact mem_singleton.mpr (subset_empty.mp h)
    simpa [mass,Q_add] using mass_mono Q_pos Q_lt_one hs
  have h1 : len (F i) = 1 := by omega
  have hs (X) (hx : X ∈ F i) : X ⊆ {Fin.last 4} := by
    have h := contained (hd i) (hr i) hx
    rwa [h1,show suffix 1 = {Fin.last 4} by decide +kernel] at h
  have hab (l) : (absent (F l)).Nonempty := by
    obtain ⟨X,hx⟩ := hne l
    exact ⟨∅,mem_absent.mpr (hd l _ hx _ (by simp [liftSet]))⟩
  have hp : (present (F i)).Nonempty := by
    refine ⟨∅,mem_present.mpr ?_⟩
    simpa [withLast,liftSet] using supplied (hr i) h1.ge
      (show Fin.last 4 ∈ suffix 1 by decide +kernel)
  have hc' := UnionBound.sections (n := 4) (u := 2) hc i
  have he : ∀ l, (if l=i then present (F l) else absent (F l)).Nonempty := by
    intro l; split
    · subst l; exact hp
    exact hab l
  have hb := partner_pair hc' he hjk
  rw [ite_eq_right hij.symm,ite_eq_right hik.symm] at hb
  refine ⟨4,.inl rfl, (absent_bound (hd i)).trans ?_,
    (add_le_add (absent_bound (hd j)) (absent_bound (hd k))).trans
      (pair_total hb (by decide) (hab j) (hab k))⟩
  have hsub : absent (F i) ⊆ {∅} := by
    intro X hx
    have ht := hs _ (mem_absent.mp hx)
    apply mem_singleton.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    exact Fin.castSucc_ne_last x (mem_singleton.mp (ht (cast_in.mpr hx)))
  simpa [mass,Q_add] using mass_mono Q_pos Q_lt_one hsub

theorem tied {G : Family 5} (hg : Common (fun _ => G)) (hs : ∀ i, F i ⊆ G)
    (hv : 3 ≤ value 5 F) : Common F := by
  have he (i) : F i = G := by
    apply Subset.antisymm (hs i)
    by_contra h
    have ht := total_strict (x := fun i => mass Q (F i)) (y := fun _ => mass Q G)
      (epos 5) (fun _ => mass_nonneg Q_pos.le Q_lt_one.le _)
      (fun j => mass_mono Q_pos Q_lt_one (hs j))
      (j := i) (mass_strict Q_pos Q_lt_one ⟨hs i,h⟩)
    exact ht.not_ge (hg.value_eq.le.trans hv)
  rw [funext he]
  exact hg

theorem ready : Ready 5 := by
  intro F hc hne hd hr hv
  change UnionBound 3 F at hc
  obtain ⟨i,j,k,hij,hjk,hs⟩ := order_three (fun l => -(len (F l):ℝ))
  have hall (l : Fin 3) : l=i ∨ l=j ∨ l=k := by
    by_contra! hn
    have h := hs (fun t => if t = l then 1 else 0)
    simp [hn.1.symm,hn.2.1.symm,hn.2.2.symm] at h
  have hdif : i ≠ j ∧ i ≠ k ∧ j ≠ k :=
    (show ∀ i j k : Fin 3, (∀ l, l=i ∨ l=j ∨ l=k) → i ≠ j ∧ i ≠ k ∧ j ≠ k by decide) i j k hall
  obtain ⟨h1,h2,h3⟩ := hdif
  have hi : len (F i) ≤ len (F j) := by exact_mod_cast neg_le_neg_iff.mp hij
  have hj : len (F j) ≤ len (F k) := by exact_mod_cast neg_le_neg_iff.mp hjk
  have hk : len (F k) ≤ 5 := card_finset_fin_le _
  have hn (i) := mass_nonneg Q_pos.le Q_lt_one.le (F i)
  have hp := P_pos
  have hsum := hv
  unfold value at hsum
  rw [normalized_total _ hn,le_div_iff₀ (by positivity),hs] at hsum
  have hb := (epos 5).le
  by_cases hsmall : len (F i) ≤ 1
  · obtain ⟨d,hd',hs',hp'⟩ := small_support hc hne hd hr h1 h2 h3 hsmall
    have ht : P^d ≤ Cells.val (w d 0) := by
      simpa [wt] using weight_bound (k := 0) (n := d) (by omega) (by omega)
    have hu := Real.rpow_le_rpow (hn i) (hs'.trans ht) hb
    have hu' := half_bound (hn j) (hn k) hb (exponent_range 5).2.le hp'
    have hlt : Cells.val (w d 0)^e 5 + Cells.val (up (pair d d) 2)^e 5 +
        Cells.val (up (pair d d) 2)^e 5 < 3*(P^2)^e 5 := by
      rcases hd' with rfl|rfl
      · exact strict pair4
      exact strict pair5
    exfalso
    linarith only [hsum,hu,hu',hlt]
  by_cases hstar : len (F k) ≤ 3
  · apply tied (G := ball {0,1} 0) ⟨0,by decide,{0,1},by decide,fun _ => rfl⟩ _ hv
    intro l X hx
    have hl : len (F l) ≤ 3 := by rcases hall l with rfl|rfl|rfl <;> omega
    have he : ∀ X : PointSet 5, X ⊆ suffix 3 → X ∈ ball {0,1} 0 := by decide +kernel
    exact he X ((contained (hd l) (hr l) hx).trans (suffix_mono hl))
  have forbid {A B C : Family 5} {x y z d : ℕ}
      (h : scalar (upperMass A) (upperMass B) (upperMass C) x y z d = true)
      (ha : F i ⊆ A) (hb' : F j ⊆ B) (hc' : F k ⊆ C) : False :=
    (strict h).not_ge (hsum.trans (add_le_add (add_le_add
      (Real.rpow_le_rpow (hn i) ((mass_mono Q_pos Q_lt_one ha).trans (mass_upper A)) hb)
      (Real.rpow_le_rpow (hn j) ((mass_mono Q_pos Q_lt_one hb').trans (mass_upper B)) hb))
      (Real.rpow_le_rpow (hn k) ((mass_mono Q_pos Q_lt_one hc').trans (mass_upper C)) hb)))
  have ai := @allowed_sub F i j k hc hd hr h1 h2 h3
  have aj := @allowed_sub F j i k hc hd hr h1.symm h3 h2
  have ak := @allowed_sub F k i j hc hd hr h2.symm h3.symm h1
  by_cases hlow : len (F j) ≤ 2
  · exfalso
    apply forbid two
    · apply ai <;> omega
    · apply aj <;> omega
    · apply ak <;> omega
  by_cases hmid : len (F j) = 3
  · exfalso
    apply forbid three
    · apply ai <;> omega
    · apply aj <;> omega
    · apply ak <;> omega
  by_cases hlast : len (F i) = 2
  · exfalso
    apply forbid many
    · apply ai <;> omega
    · apply aj <;> omega
    · apply ak <;> omega
  apply tied (G := ball univ 1) ⟨1,le_rfl,univ,by simp,fun _ => rfl⟩ _ hv
  intro l
  apply Subset.trans _ five_tie
  rcases hall l with rfl|rfl|rfl
  · apply ai <;> omega
  · apply aj <;> omega
  · apply ak <;> omega

end
end FW.Five
