module
public import CrossMany.Coupling
@[expose] public section
noncomputable section
open EF Finset Unequal EMC Equiv.Perm
namespace CrossMany
variable {m a k d : ℕ} {c K : ℝ} {X : PointSet m} {E : Family m}

theorem late_zero (hm : 0 < m) (hd : d < m) (hk : 0 < K)
    (he : c = (1+1/K^2)*(1-(d:ℝ)/m))
    (hr : Right E) (down : Downward E) (hx : X ∈ E) (ha : a < X.card)
    (l : late a 0 c X) : 1 ≤ (K^2+1)*delta E a d := by
  have b := couple (a := a) (E := E) hm hd hk he (S := suffix m 0) (j := 0)
    (P := {∅}) (Nat.zero_le _) (by simp [layer]) (by
      intro Y hy
      exact ⟨∅,empty_subset _,rfl,fun π _ =>
        late_bad hr down hx ha l hy π (by intros; omega)⟩)
  simpa using b

theorem crossing (hm : 0 < m) (hd : d < m) (hk : 0 < K)
    (he : c = (1+1/K^2)*(1-(d:ℝ)/m))
    (hr : Right E) (down : Downward E) (hx : X ∈ E) (ha : a < X.card)
    (small : (K^2+1)*delta E a d < 1)
    (endpoint : ((a+1:ℕ):ℝ) < (1-c)*m) :
    ∃ k, 0 < k ∧ k < m ∧ late a k c X ∧
      (X ∩ suffix m k).card + (a+1) = ⌈(1-c)*k⌉₊+X.card := by
  classical
  let A := (Icc 1 m).filter fun s =>
    (1-c)*s + X.card ≤ ((X ∩ suffix m s).card:ℝ)+(a+1:ℕ)
  have ex : A.Nonempty := by
    by_contra u
    apply small.not_ge
    apply late_zero hm hd hk he hr down hx ha
    intro s hs sm
    exact lt_of_not_ge fun h => u ⟨s,mem_filter.mpr ⟨mem_Icc.mpr ⟨hs,sm⟩,h⟩⟩
  let k := A.max' ex
  obtain ⟨b,v⟩ := mem_filter.mp (show k ∈ A from max'_mem _ _)
  obtain ⟨kp,km⟩ := mem_Icc.mp b
  have l : late a k c X := by
    intro s hs sm
    exact lt_of_not_ge fun h => hs.not_ge (le_max' A s (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,sm⟩,h⟩))
  have u : k < m := by
    apply lt_of_le_of_ne km
    intro e
    rw [e] at v
    have sub : ((X ∩ suffix m m).card:ℝ) ≤ X.card := by
      exact_mod_cast card_le_card inter_subset_left
    linarith
  refine ⟨k,kp,u,l,?_⟩
  have pos : 0 < 1-c := pos_of_mul_pos_left (lt_trans
    (by positivity : (0:ℝ) < ((a+1:ℕ):ℝ)) endpoint) (by positivity)
  have nn : 0 ≤ c := by
    rw [he]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one
      (by positivity : (0:ℝ) < m)).mpr (by exact_mod_cast hd.le)))
  let j := (X ∩ suffix m k).card
  have g : X.card ≤ j + (a+1) := by
    change _ ≤ (j:ℝ) + _ at v
    have w := mul_pos pos (by positivity : (0:ℝ) < k)
    exact_mod_cast (show (X.card:ℝ) ≤ j+(a+1:ℕ) by linarith)
  have eq : ⌈(1-c)*k⌉₊ = j+(a+1)-X.card := by
    apply le_antisymm
    · apply Nat.ceil_le.mpr
      rw [Nat.cast_sub g,Nat.cast_add]
      change _ ≤ (j:ℝ) + _ at v
      linarith
    apply Nat.le_of_lt_succ
    have q := l (k+1) (by omega) u
    have sub : (j:ℝ) ≤ (X ∩ suffix m (k+1)).card := by
      unfold j
      exact_mod_cast card_le_card (inter_subset_inter (Subset.rfl) (suffix_mono (Nat.le_succ _)))
    have w := Nat.le_ceil ((1-c)*k)
    push_cast at q
    suffices ((j+(a+1)-X.card:ℕ):ℝ) < (⌈(1-c)*k⌉₊:ℝ)+1 by exact_mod_cast this
    rw [Nat.cast_sub g,Nat.cast_add]
    push_cast at *; linarith
  rw [eq,Nat.sub_add_cancel g]

theorem one_crossing (hm : 0 < m) (hd : d < m) (hk : 0 < K)
    (he : c = (1+1/K^2)*(1-(d:ℝ)/m))
    (hr : Right E) (down : Downward E) (hx : X ∈ E) (ha : a < X.card)
    (kp : 0 < k) (km : k ≤ m) (l : late a k c X)
    (pos : 0 < 1-c)
    (eq : (X ∩ suffix m k).card + (a+1) = 1+X.card) :
    1 ≤ (K^2+1)*delta E a d*k := by
  let p : Fin m := ⟨m-1,by omega⟩
  have mem (s : ℕ) (hs : 0 < s) : p ∈ suffix m s := by
    rw [mem_suffix]; change m ≤ m-1+s; omega
  have b := couple (a := a) (E := E) hm hd hk he (S := suffix m k) (j := 1)
    (P := {{p}}) (by rw [card_suffix km]; exact kp)
    (by simp [layer,mem k kp]) (by
      intro Y hy
      have u := (mul_pos pos (by positivity : (0:ℝ) < k)).trans (thin_lower hy kp km)
      obtain ⟨y,hy'⟩ := card_pos.mp (show 0 < (Y ∩ suffix m k).card by exact_mod_cast u)
      obtain ⟨yy,ys⟩ := mem_inter.mp hy'
      refine ⟨{y},singleton_subset_iff.mpr ys,card_singleton _,?_⟩
      intro π h
      apply late_bad hr down hx ha l hy π
      intro s hs sk
      have e := mem_singleton.mp h
      have py : p ∈ im (ofSubtype π) Y := by
        have z : p ∈ im (ofSubtype π) {y} := e.symm ▸ mem_singleton_self p
        exact mem_im.mpr ((mem_singleton.mp (mem_im.mp z)) ▸ yy)
      have w := card_pos.mpr (show (im (ofSubtype π) Y ∩ suffix m s).Nonempty from
        ⟨p,mem_inter.mpr ⟨py,mem s hs⟩⟩)
      have i := card_le_card (inter_subset_inter (Subset.rfl : X ⊆ X) (suffix_mono sk))
      omega)
  simpa [card_suffix km] using b

theorem crossing_bound (hm : 0 < m) (hd : d < m) (hk : 0 < K)
    (he : c = (1+1/K^2)*(1-(d:ℝ)/m))
    (hr : Right E) (down : Downward E) (hx : X ∈ E) (ha : a < X.card)
    (kp : 0 < k) (km : k ≤ m) (l : late a k c X)
    (eq : (X ∩ suffix m k).card + (a+1) = ⌈(1-c)*k⌉₊+X.card) :
    1 ≤ (K^2+1)*delta E a d*(k.choose (X ∩ suffix m k).card) := by
  classical
  have jk := card_le_card (inter_subset_right (s₁ := X) (s₂ := suffix m k))
  rw [card_suffix km] at jk
  apply le_trans _ (pattern_bound (a := a) hm hd hk he hr down kp km jk)
  have u : (X ∩ suffix m k) ∈ patterns E a k (X ∩ suffix m k).card c :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩,X,hx,ha,l,rfl,eq⟩
  exact_mod_cast (card_pos.mpr ⟨_,u⟩ : 0 < (patterns E a k (X ∩ suffix m k).card c).card)

end CrossMany
