module

public import OrdinaryDiversity.DensityInput

@[expose] public section

open Finset Finset.Colex
namespace FranklWang
variable {n r m l t : ℕ} {F : Family n}

private theorem seg_sub {G : Family n} (hf : IsInitSeg F r) (hg : IsInitSeg G r)
    (h : #F ≤ #G) : F ⊆ G := by
  rcases hf.total hg with g | g
  · exact g
  exact (eq_of_subset_of_card_le g h).symm.subset

/-- The part of a colex segment between two consecutive Boolean blocks.
Counting only shadow sets containing the new coordinate gives slope one when
the two reduced ranks are complementary. -/
private theorem extra_shadow {U : Finset (Fin n)} {p : Fin n}
    (hl : 2 ≤ l) (hr : l ≤ r) (hc : r+l-2 ≤ #U)
    (hsize : #F ≤ (#U).choose r + (r+l-2).choose (r-1))
    (hp : p ∉ U) (h₁ : powersetCard r U ⊆ F)
    (h₂ : F ⊆ powersetCard r (insert p U)) :
    #F + (#U).choose l ≤ #(shadow^[r-l] F) + (#U).choose r := by
  let E := F \ powersetCard r U
  let D := E.image (fun A => A.erase p)
  have lift : ∀ A ∈ E, p ∈ A ∧ A.erase p ∈ powersetCard (r-1) U := by
    intro A h
    obtain ⟨hm,he⟩ := mem_sdiff.mp h
    obtain ⟨ha,hr'⟩ := mem_powersetCard.mp (h₂ hm)
    have g : p ∈ A := by
      by_contra h'
      exact he (mem_powersetCard.mpr ⟨fun i hi =>
        (mem_insert.mp (ha hi)).resolve_left (by rintro rfl; contradiction),hr'⟩)
    exact ⟨g,mem_powersetCard.mpr ⟨fun i hi => (mem_insert.mp
      (ha (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1,
      by rw [card_erase_of_mem g,hr']⟩⟩
  have hd : #D = #E := by
    apply card_image_of_injOn
    intro A ha B hb e
    change A.erase p = B.erase p at e
    exact (insert_erase (lift A ha).1).symm.trans
      ((congrArg (insert p) e).trans (insert_erase (lift B hb).1))
  have sub : D ⊆ powersetCard (r-1) U := by
    intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    exact (lift B hb).2
  have le : #D ≤ #(shadow^[r-l] D) := by
    have g := card_sdiff_add_card_eq_card h₁
    rw [card_powersetCard] at g
    change #E + _ = _ at g
    have cap : #D ≤ (r+l-2).choose (r-1) := by omega
    by_cases gt : (r+l-2).choose (r-1) ≤ #(shadow^[r-l] D)
    · exact cap.trans gt
    have sz : uniform D (r-1) := fun _ h => (mem_powersetCard.mp (sub h)).2
    have eq : (r+l-2).choose (l-1) = (r+l-2).choose (r-1) :=
      Nat.choose_symm_of_eq_add (by omega)
    have hn := card_le_univ U
    rw [Fintype.card_fin] at hn
    have q := shadow_ratio (l := l-1) (k := r+l-2) (by omega) (by omega)
      (by omega) (by omega) sz (by rw [eq,show r-1-(l-1)=r-l by omega]; omega)
    rw [eq,show r-1-(l-1)=r-l by omega] at q
    exact Nat.le_of_mul_le_mul_right q (Nat.choose_pos (by omega))
  have hsh : powersetCard l U ⊆ shadow^[r-l] F := by
    intro A ha
    obtain ⟨hs,he⟩ := mem_powersetCard.mp ha
    obtain ⟨B,hb,hg,hk⟩ := exists_subsuperset_card_eq (n := r) hs (by omega) (by omega)
    exact mem_shadow_iterate_iff_exists_mem_card_add.mpr
      ⟨B,h₁ (mem_powersetCard.mpr ⟨hg,hk⟩),hb,by omega⟩
  have inc : #(shadow^[r-l] D) ≤ #(shadow^[r-l] F \ powersetCard l U) := by
    have under : ∀ X ∈ shadow^[r-l] D, X ⊆ U := by
      intro X hx
      obtain ⟨A,ha,h,_⟩ := mem_shadow_iterate_iff_exists_mem_card_add.mp hx
      exact h.trans (mem_powersetCard.mp (sub ha)).1
    apply card_le_card_of_injOn (insert p)
    · intro X hx
      have hpx : p ∉ X := fun h => hp (under X hx h)
      obtain ⟨A,ha,h,e⟩ := mem_shadow_iterate_iff_exists_mem_card_add.mp hx
      obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
      have g := (lift B hb).1
      have m := (mem_sdiff.mp hb).1
      have k := (mem_powersetCard.mp (h₂ m)).2
      apply mem_sdiff.mpr
      refine ⟨mem_shadow_iterate_iff_exists_mem_card_add.mpr
        ⟨B,m,insert_subset g (h.trans (erase_subset _ _)),?_⟩,
        fun h => hp ((mem_powersetCard.mp h).1 (mem_insert_self _ _))⟩
      rw [card_insert_of_notMem hpx]
      rw [card_erase_of_mem g] at e
      omega
    intro A ha B hb e
    simpa [erase_insert (show p ∉ A from fun h => hp (under A ha h)),
      erase_insert (show p ∉ B from fun h => hp (under B hb h))] using congrArg (fun X => X.erase p) e
  have g := card_sdiff_add_card_eq_card h₁
  have f := card_sdiff_add_card_eq_card hsh
  rw [card_powersetCard] at f g
  unfold E at hd
  omega

/-- Integer interpolation of Kruskal–Katona over the entire gap relevant to
the parameters-three common-point theorem. Above the interval, truncate. -/
theorem fk_shadow (hl : 2 ≤ l) (hr : l ≤ r) (hm : r+l-2 ≤ m) (hn : m+1 ≤ n)
    (hf : uniform F r) (ha : m.choose r ≤ #F) :
    min #F (m.choose r + (r+l-2).choose (r-1)) + m.choose l ≤ #(shadow^[r-l] F) + m.choose r := by
  obtain ⟨U,hu,hi⟩ := colex_block (r := r) (show m ≤ n by omega)
  obtain ⟨V,hv,hj⟩ := colex_block (r := r) hn
  have inc : powersetCard r U ⊆ powersetCard r V := by
    apply seg_sub hi hj
    rw [card_powersetCard,card_powersetCard,hu,hv]
    exact Nat.choose_le_succ m r
  have sub : U ⊆ V := by
    intro x hx
    obtain ⟨A,hA,hs,hc⟩ := exists_subsuperset_card_eq (n := r) (singleton_subset_iff.mpr hx)
      (by rw [card_singleton]; omega) (by omega)
    exact (mem_powersetCard.mp (inc (mem_powersetCard.mpr ⟨hs,hc⟩))).1 (singleton_subset_iff.mp hA)
  obtain ⟨p,hp⟩ := card_eq_one.mp (show #(V \ U) = 1 by rw [card_sdiff_of_subset sub]; omega)
  have g := mem_sdiff.mp (show p ∈ V \ U by rw [hp]; simp)
  have e : V = insert p U := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (insert_subset g.1 sub)
    rw [card_insert_of_notMem g.2]; omega
  have cap : m.choose r + (r+l-2).choose (r-1) ≤ (m+1).choose r := by
    have h := Nat.choose_succ_succ m (r-1)
    rw [Nat.succ_eq_add_one m,show (r-1).succ=r by omega] at h
    have := Nat.choose_le_choose (r-1) hm
    omega
  obtain ⟨C,hc,hsize⟩ := segment (k := min #F (m.choose r + (r+l-2).choose (r-1))) hj
    (by rw [card_powersetCard,hv]; exact (min_le_right _ _).trans cap)
  have left := seg_sub hi hc (by rw [card_powersetCard,hu,hsize]; exact le_min ha (by omega))
  have right := seg_sub hc hj (by rw [card_powersetCard,hv,hsize]; exact (min_le_right _ _).trans cap)
  have kk : #(shadow^[r-l] C) ≤ #(shadow^[r-l] F) := iterated_kk hf
    (by rw [hsize]; exact min_le_left _ _) hc
  rw [e] at right
  have le := extra_shadow hl hr (by omega) (by rw [hu,hsize]; exact min_le_right _ _) g.2 left right
  rw [hu,hsize] at le
  exact le.trans (Nat.add_le_add_right kk _)

theorem two_block_shadow (hl : 2 ≤ l) (hr : l ≤ r) (hm : m = r+l-2) (hn : m+2 ≤ n)
    (hf : uniform F r) (ha : m.choose r ≤ #F) :
    min #F ((m+1).choose r + m.choose (r-1)) + m.choose l ≤ #(shadow^[r-l] F) + m.choose r := by
  have u := Nat.choose_succ_succ m (r-1)
  have v := Nat.choose_succ_succ m (l-1)
  rw [Nat.succ_eq_add_one m,show (r-1).succ=r by omega] at u
  rw [Nat.succ_eq_add_one m,show (l-1).succ=l by omega] at v
  have eq : m.choose (l-1) = m.choose (r-1) := Nat.choose_symm_of_eq_add (by omega)
  by_cases h : (m+1).choose r ≤ #F
  · have g := fk_shadow hl hr (m := m+1) (by omega) hn hf h
    rw [← hm] at g
    omega
  have g := fk_shadow hl hr (m := m) (by omega) (by omega) hf ha
  rw [← hm] at g
  omega

variable {a b c : Fin n}

/-- A point missed by at least C members on one side is missed on the
opposite side by strictly more members, up to the cut D. -/
theorem avoidance_jump (hu : uniform F t) (hf : intersecting F)
    (hk : 4 ≤ t) (hn : 2*t < n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₁ : bound n t + (n-6).choose (t-4) < #(exclusive F b a) + (n-6).choose (t-2))
    (hlo : (n-6).choose (t-4) ≤ #(avoiding (exclusive F a b) c)) :
    min #(avoiding (exclusive F a b) c) ((n-5).choose (t-3)+(n-6).choose (t-3)) < #(avoiding (exclusive F b a) c) := by
  let T : Finset (Fin n) := {a,b,c}
  have ht : #T = 3 := by simp [T,hab,hac,hbc]
  have ha : a ∈ T := by simp [T]
  have e : traceFam F T {a} = avoiding (exclusive F a b) c := by
    ext X
    simp only [mem_traceFam,avoiding,exclusive,mem_filter]
    constructor
    · rintro ⟨h,g⟩
      have m (x : Fin n) := Finset.ext_iff.mp g x
      simp [T] at m
      have := m a
      have := m b
      have := m c
      grind
    · rintro ⟨⟨h,hx,hy⟩,hz⟩
      refine ⟨h,?_⟩
      ext; simp [T]; grind
  have sub : exclusive F b a ⊆ traceFam F T (T.erase a) ∪ avoiding (exclusive F b a) c := by
    intro X hx
    obtain ⟨m,hb,ha'⟩ := mem_filter.mp hx
    by_cases hc : c ∈ X
    · apply mem_union_left
      apply mem_traceFam.mpr
      refine ⟨m,?_⟩
      have eq : T.erase a = {b,c} := by simp [T,hab,hac]
      rw [eq]
      ext; simp [T]; grind
    exact mem_union_right _ (mem_filter.mpr ⟨hx,hc⟩)
  have f := (card_le_card sub).trans (card_union_le _ _)
  have g := deficit_add hu ht ha (by omega) (F := F)
  obtain ⟨C,size,hcard,hs⟩ := opposite_shadow hu hf ht ha (Subset.refl {a}) hk hn
  rw [e] at hcard
  rw [card_singleton] at size hs
  let r := n-3-(t-1)
  have q : (n-6).choose r = (n-6).choose (t-4) := Nat.choose_symm_of_eq_add (by unfold r; omega)
  have u : (n-6+1).choose r = (n-5).choose (t-3) := by
    rw [show n-6+1=n-5 by omega]; exact Nat.choose_symm_of_eq_add (by unfold r; omega)
  change uniform C r at size
  change #(shadow^[r-(t-2)] C) ≤ _ at hs
  have h := two_block_shadow (l := t-2) (m := n-6) (by omega) (by unfold r; omega)
    (by unfold r; omega) (by omega) size (by rwa [q,hcard])
  have w : (n-6).choose (r-1) = (n-6).choose (t-3) := Nat.choose_symm_of_eq_add (by unfold r; omega)
  rw [hcard,u,q,w] at h
  omega

/-- It suffices to bound just one avoidance, in just one of the two links,
using the larger cutoff D. -/
def WeakCommonPoint (n t : ℕ) : Prop :=
  ∀ {F : Family n} {a b : Fin n}, uniform F t → intersecting F →
    4 ≤ t → 2*t < n → a ≠ b →
    bound n t + (n-6).choose (t-4) < #(exclusive F b a) + (n-6).choose (t-2) →
    bound n t + (n-6).choose (t-4) < #(exclusive F a b) + (n-6).choose (t-2) →
    ∃ c, a ≠ c ∧ b ≠ c ∧
      min #(avoiding (exclusive F b a) c) #(avoiding (exclusive F a b) c) ≤ (n-5).choose (t-3)+(n-6).choose (t-3)

theorem commonPoint_of_weak (hw : WeakCommonPoint n t) : CommonPoint n t := by
  intro F a b hu hf hk hn hab h₁ h₂
  obtain ⟨c,hac,hbc,hc⟩ := hw hu hf hk hn hab h₁ h₂
  have h := avoidance_jump hu hf hk hn hab hac hbc h₁
  have g := avoidance_jump hu hf hk hn hab.symm hbc hac h₂
  have ge : (n-6).choose (t-4) ≤ (n-5).choose (t-3) := by
    rw [show n-5=(n-6)+1 by omega, show t-3=t-4+1 by omega,Nat.choose_succ_succ]
    omega
  exact ⟨c,hac,hbc,by omega,by omega⟩

end FranklWang
