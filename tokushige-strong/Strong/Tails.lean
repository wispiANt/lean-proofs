module

public import Strong.Cube

@[expose] public section

open EF Finset
noncomputable section
namespace Tokushige
variable {n t a : ℕ} {p : ℝ} {C X : PointSet n}

theorem patterns (ht : 4 ≤ t) (ha : Allowed t p C a) (hx : X ∉ omissions C a) :
    ∃ U ⊆ C, ∃ V ⊆ C, U ∈ omissions C a ∧ V ∈ omissions C a ∧
      (X ∩ U ∩ V).card < t := by
  have H := card_sdiff_add_card_inter C X
  simp only [omissions,mem_filter,mem_univ,true_and,not_le] at hx
  by_cases h : (C ∩ X).card < t
  · have hc : C ∈ omissions C a := by simp [omissions]
    exact ⟨C,Subset.rfl,C,Subset.rfl,hc,hc,by simpa [inter_comm,inter_assoc] using h⟩
  rcases ha with h'|⟨rfl,hc,_⟩
  · omega
  obtain ⟨x,hx',y,hy,e⟩ := one_lt_card.mp (show 1 < (C ∩ X).card by omega)
  have mem (z : Fin n) : C.erase z ∈ omissions C 1 := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have sub : C \ C.erase z ⊆ {z} := by
      intro w hw
      obtain ⟨hw,hn⟩ := mem_sdiff.mp hw
      exact mem_singleton.mpr (Classical.byContradiction fun he => hn (mem_erase.mpr ⟨he,hw⟩))
    exact (card_le_card sub).trans (by simp)
  refine ⟨_,erase_subset x C,_,erase_subset y C,mem x,mem y,?_⟩
  have sub : X ∩ C.erase x ∩ C.erase y ⊆ ((C ∩ X).erase x).erase y := by
    intro z hz
    simp only [mem_inter,mem_erase] at *
    exact ⟨hz.2.1,hz.1.2.1,hz.2.2,hz.1.1⟩
  apply lt_of_le_of_lt (card_le_card sub)
  rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm e,hy⟩),card_erase_of_mem hx']
  omega

theorem outsider (ht : 4 ≤ t) (hp : 0 < p) (hu : p ≤ 1/2) (ha : Allowed t p C a)
    {A B : Family n} (sa : A ⊆ omissions C a) (sb : B ⊆ omissions C a)
    (gap : μ p (omissions C a) - μ p A + (μ p (omissions C a) - μ p B) < p^(t+3))
    (meet : ∀ Y ∈ A, ∀ Z ∈ B, t ≤ (X ∩ Y ∩ Z).card) : X ∈ omissions C a := by
  by_contra hx
  obtain ⟨U,su,V,sv,hu',hv',bad⟩ := patterns ht ha hx
  let D := univ \ C
  let loss := fun (G : Family n) (Y : PointSet n) => ind (omissions C a) Y - ind G Y
  have cost (G : Family n) (s : G ⊆ omissions C a) (W : PointSet n) (sw : W ⊆ C) :
      p^C.card * avg p D (fun Y => loss G (W ∪ Y)) ≤ μ p (omissions C a) - μ p G := by
    have nn (Y) : 0 ≤ loss G Y := by
      by_cases e : Y ∈ G
      · simp [loss,ind,e,s e]
      simp only [loss,ind,if_neg e,sub_zero]
      split <;> norm_num
    have d : Disjoint C D := disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
    have e : C ∪ D = univ := by ext; simp [D]
    rw [mass,mass,← avg_sub,← e]
    exact force hp hu C D W d sw _ nn
  have extend (W : PointSet n) (hw : W ∈ omissions C a) (Y : PointSet n) :
      W ∪ Y ∈ omissions C a := by
    refine mem_filter.mpr ⟨mem_univ _,(card_le_card ?_).trans (mem_filter.mp hw).2⟩
    intro z hz
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,fun h =>
      (mem_sdiff.mp hz).2 (mem_union.mpr (.inl h))⟩
  have bound := pair_bound hp hu D (fun Y => loss A (U ∪ Y)) (fun Z => loss B (V ∪ Z))
  have one : 1 ≤ avg p D (fun Y => loss A (U ∪ Y)) + avg p D (fun Z => loss B (V ∪ Z)) := by
    apply bound
    intro Y hy Z hz d
    have no : ¬(U ∪ Y ∈ A ∧ V ∪ Z ∈ B) := by
      rintro ⟨h₁,h₂⟩
      apply bad.not_ge
      apply (meet _ h₁ _ h₂).trans
      apply card_le_card
      intro z h
      obtain ⟨hxy,hz'⟩ := mem_inter.mp h
      obtain ⟨hx',hy'⟩ := mem_inter.mp hxy
      rcases mem_union.mp hy' with u|y <;> rcases mem_union.mp hz' with v|z'
      · exact mem_inter.mpr ⟨mem_inter.mpr ⟨hx',u⟩,v⟩
      · exact False.elim ((mem_sdiff.mp (hz z')).2 (su u))
      · exact False.elim ((mem_sdiff.mp (hy y)).2 (sv v))
      · exact False.elim (disjoint_left.mp d y z')
    simp only [loss,ind,if_pos (extend _ hu' Y),if_pos (extend _ hv' Z)]
    split_ifs <;> first | norm_num; done | exact (no ⟨by assumption,by assumption⟩).elim
  have h := mul_le_mul_of_nonneg_left one (pow_nonneg hp.le C.card)
  rw [mul_one,mul_add] at h
  have hc : C.card ≤ t+3 := by rcases ha with e|e <;> omega
  exact gap.not_ge ((pow_le_pow_of_le_one hp.le (by linarith) hc).trans
    (h.trans (add_le_add (cost A sa U su) (cost B sb V sv))))
end Tokushige
