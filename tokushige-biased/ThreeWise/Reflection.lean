module

public import ThreeWise.Comparison

@[expose] public section

open Finset EMC
namespace ThreeWise
variable {n k j b u : ℕ} {E F G : Family n}

def suffix (n h : ℕ) : Finset (Fin n) := univ.filter fun i => n ≤ i.val + h

@[simp] theorem mem_suffix {h : ℕ} {i : Fin n} : i ∈ suffix n h ↔ n ≤ i.val + h := by
  simp [suffix]

theorem suffix_mono {i h : ℕ} (le : i ≤ h) : suffix n i ⊆ suffix n h := by
  intro x hx
  rw [mem_suffix] at hx ⊢
  omega

theorem card_suffix {h : ℕ} (hh : h ≤ n) : (suffix n h).card = h := by
  conv_rhs => rw [← card_range h]
  apply card_bij (fun i _ => n-1-i.val)
  · intro i hi
    rw [mem_suffix] at hi
    rw [mem_range]
    omega
  · intro i _ j _ he
    apply Fin.ext
    omega
  · intro i hi
    rw [mem_range] at hi
    refine ⟨⟨n-1-i,by omega⟩,mem_suffix.mpr ?_,?_⟩ <;> simp only <;> omega

def Sparse (d : ℕ) (X : Finset (Fin n)) : Prop :=
  ∀ h, 0 < h → h ≤ n → d*(X ∩ suffix n h).card < h

def Prefix (u : ℕ) (E F G : Family n) : Prop :=
  ∀ X ∈ E, ∀ Y ∈ F, ∀ Z ∈ G, ∃ h ≤ n,
    h + (X \ suffix n h).card + (Y \ suffix n h).card + (Z \ suffix n h).card ≤ u

private def flipAt (X : Finset (Fin n)) (h : ℕ) :=
  (X \ suffix n h) ∪ (suffix n h \ X)

private theorem flip_twice (X : Finset (Fin n)) (h : ℕ) : flipAt (flipAt X h) h = X := by
  ext
  simp only [flipAt,mem_union,mem_sdiff]
  tauto

private theorem flip_initial (X : Finset (Fin n)) {i h : ℕ} (le : i ≤ h) (hn : h ≤ n) :
    (flipAt X h ∩ suffix n i).card + (X ∩ suffix n i).card = i := by
  have eq : flipAt X h ∩ suffix n i = suffix n i \ X := by
    ext x
    have sub : x ∈ suffix n i → x ∈ suffix n h := fun hx => suffix_mono le hx
    simp only [flipAt,mem_inter,mem_union,mem_sdiff]
    tauto
  rw [eq,inter_comm X,card_sdiff_add_card_inter,card_suffix (by omega)]

private def Hit (X : Finset (Fin n)) (s h : ℕ) : Prop :=
  h ≤ n ∧ h + 2*s < 2*(X ∩ suffix n h).card

private theorem first_hit {X : Finset (Fin n)} {s : ℕ} (he : ∃ h, Hit X s h) :
    ∃ h, Hit X s h ∧ (∀ i < h, ¬Hit X s i) ∧
      (flipAt X h).card + 2*s+1 = X.card := by
  classical
  let h := Nat.find he
  have hh : Hit X s h := Nat.find_spec he
  have least : ∀ i < h, ¬Hit X s i := fun _ hi => Nat.find_min he hi
  refine ⟨h,hh,least,?_⟩
  obtain ⟨hn,ht⟩ := hh
  have hp : 0 < h := by
    have := card_le_card (show X ∩ suffix n h ⊆ suffix n h from inter_subset_right)
    rw [card_suffix hn] at this
    omega
  have prev := least (h-1) (by omega)
  unfold Hit at prev
  have inc : (X ∩ suffix n h).card ≤ (X ∩ suffix n (h-1)).card + 1 := by
    have sub : X ∩ suffix n h ⊆ (X ∩ suffix n (h-1)) ∪ (suffix n h \ suffix n (h-1)) := by
      intro x
      simp only [mem_inter,mem_union,mem_sdiff]
      tauto
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    rw [card_sdiff_of_subset (suffix_mono (by omega)),card_suffix hn,card_suffix (by omega)]
    omega
  unfold flipAt
  rw [card_union_of_disjoint (by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1)]
  have h1 := card_sdiff_add_card_inter X (suffix n h)
  have h2 := card_sdiff_add_card_inter (suffix n h) X
  rw [inter_comm,card_suffix hn] at h2
  omega

private theorem hit_of_witnesses {X Y Z : Finset (Fin n)} {s : ℕ}
    (hc : Prefix (k+j+b) E F G) (hx : X ∈ E) (hy : Y ∈ F) (hz : Z ∈ G)
    (cx : X.card = k+s) (cy : Y.card = j) (cz : Z.card = b)
    (sy : Sparse 4 Y) (sz : Sparse 4 Z) (hp : 0 < s) : ∃ h, Hit X s h := by
  obtain ⟨h,hn,hh⟩ := hc X hx Y hy Z hz
  have h1 := card_sdiff_add_card_inter X (suffix n h)
  have h2 := card_sdiff_add_card_inter Y (suffix n h)
  have h3 := card_sdiff_add_card_inter Z (suffix n h)
  have ht : 0 < h := by
    by_contra! h0
    have he := card_eq_zero.mp ((card_suffix hn).trans (by omega : h = 0))
    rw [he] at hh
    simp only [sdiff_empty] at hh
    omega
  have := sy h ht hn
  have := sz h ht hn
  exact ⟨h,hn,by omega⟩

theorem reflect {Y Z : Finset (Fin n)} (hc : Prefix (k+j+b) E F G)
    (hy : Y ∈ F) (hz : Z ∈ G) (cy : Y.card = j) (cz : Z.card = b)
    (sy : Sparse 4 Y) (sz : Sparse 4 Z) : Reflection E k := by
  intro s hp
  let L := layer (k+s) univ ∩ E
  have hits (X) (hx : X ∈ L) := first_hit (hit_of_witnesses hc (mem_inter.mp hx).2
    hy hz (mem_powersetCard.mp (mem_inter.mp hx).1).2 cy cz sy sz hp)
  constructor
  · intro hs
    choose h ht hl he using hits
    rw [show n.choose (k-s-1) = (layer (k-s-1) (univ : Finset (Fin n))).card by rw [card_powersetCard,card_fin]]
    unfold count
    apply card_le_card_of_injective (f := fun X : ↥L =>
      (⟨flipAt X.1 (h X.1 X.2),mem_powersetCard.mpr ⟨subset_univ _,by
        have := he X.1 X.2
        have := (mem_powersetCard.mp (mem_inter.mp X.2).1).2
        omega⟩⟩ : ↥(layer (k-s-1) (univ : Finset (Fin n)))))
    intro X Y eq
    have e : flipAt X.1 (h X.1 X.2) = flipAt Y.1 (h Y.1 Y.2) := congrArg Subtype.val eq
    have le (A B : ↥L) (e : flipAt A.1 (h A.1 A.2) = flipAt B.1 (h B.1 B.2)) :
        h B.1 B.2 ≤ h A.1 A.2 := by
      by_contra! lt
      obtain ⟨hn,hh⟩ := ht A.1 A.2
      have d := flip_initial A.1 (le_refl _) hn
      rw [e] at d
      have d' := flip_initial B.1 lt.le (ht B.1 B.2).1
      exact hl B.1 B.2 _ lt ⟨hn,by omega⟩
    have heq := le_antisymm (le X Y e) (le Y X e.symm)
    rw [heq] at e
    exact Subtype.ext (by simpa only [flip_twice] using congrArg (fun W => flipAt W (h X.1 X.2)) e)
  · intro hs
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro X hx
    obtain ⟨_,_,_,e⟩ := hits X hx
    have := (mem_powersetCard.mp (mem_inter.mp hx).1).2
    omega

end ThreeWise
