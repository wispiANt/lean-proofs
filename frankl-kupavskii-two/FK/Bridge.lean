module
public import FK.Table

@[expose] public section
open Finset UniformEMC
namespace FK.Finite
variable {n k b x m : ℕ} {P : ℕ → ℕ} {mask : ℕ → ℕ → ℕ}

private theorem outside_prefix {X : Finset (Fin n)} (hc : X.card = k)
    (hd : Disjoint X (block n 2)) {t : ℕ} (ht : t < n) :
    «prefix» X t ≤ min k (t+1-2) := by
  apply le_min
  · exact (card_filter_le _ _).trans hc.le
  by_cases h : 2 ≤ t+1
  · have sub : X.filter (fun a => a.val ≤ t) ⊆ block n (t+1) \ block n 2 := by
      intro a ha
      obtain ⟨hx,he⟩ := mem_filter.mp ha
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_of_le he⟩,disjoint_left.mp hd hx⟩
    have hs : block n 2 ⊆ block n (t+1) := fun a ha =>
      mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp ha).2 h⟩
    exact (card_le_card sub).trans (by rw [card_sdiff_of_subset hs,card_block ht,
      card_block (by omega : 2 ≤ n)])
  · have he : X.filter (fun a => a.val ≤ t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hx,he⟩ := mem_filter.mp ha
      exact disjoint_left.mp hd hx (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    simp [«prefix»,he]

theorem transfer (hn : n ≤ 19) (hm : n.choose k ≤ 256*m)
    (he : codes n k = chunks P 0 m)
    (hmasks : ∀ t < n, ∀ d ≤ k, masks n k t d = mask t d)
    (hx : x < n.choose k) (hfirst : ∀ t : Fin n, pref P x t = min k (t.val+1-2))
    (cert : ∀ {G}, Context n k P x mask G → G.card ≤ b) :
    ShiftedUpper n k b := by
  classical
  intro F hs hu ht ho
  let A := (univ : Finset (Fin n)).powersetCard k
  have sub : F ⊆ A := fun X hX => mem_powersetCard.mpr ⟨subset_univ _,hu _ hX⟩
  have hex (X) (h : X ∈ A) := index_exists hn hm he X (mem_powersetCard.mp h).2
  choose! f hf using hex
  have hinj : Set.InjOn f A := by
    intro X hX Y hY e
    exact prefix_ext fun t h => by rw [← (hf X hX).1.2 t h,← (hf Y hY).1.2 t h,e]
  have allidx : A.image f = range (n.choose k) := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (hf X hX).1.1
    · rw [card_range,card_image_of_injOn hinj]
      simp [A]
  have get (i) (hi : i < n.choose k) : ∃ X ∈ A, f X = i :=
    mem_image.mp (by rw [allidx];exact mem_range.mpr hi : i ∈ A.image f)
  have liftidx (X) (hX : X ∈ F) (j) (hj : j < n.choose k)
      (hp : ∀ t < n, pref P (f X) t ≤ pref P j t) : j ∈ F.image f := by
    obtain ⟨Y,hY,rfl⟩ := get j hj
    refine mem_image.mpr ⟨Y,down hs hX ((hu _ hX).trans (mem_powersetCard.mp hY).2.symm) ?_,rfl⟩
    intro t he
    rw [← (hf X (sub hX)).1.2 t he,← (hf Y hY).1.2 t he]
    exact hp t he
  have hfF : Set.InjOn f (↑F : Set (Finset (Fin n))) := hinj.mono (fun _ hx => sub hx)
  rw [← card_image_of_injOn hfF]
  apply cert
  constructor
  · intro i hi
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hi
    exact (hf X (sub hX)).1.1
  · obtain ⟨X,hX,hd⟩ := ho
    apply liftidx X hX x hx
    intro t he
    rw [(hf X (sub hX)).1.2 t he,hfirst ⟨t,he⟩]
    exact outside_prefix (hu X hX) hd he
  · intro i hi t he
    obtain ⟨X,hX,rfl⟩ := get i hi
    rw [(hf X hX).1.2 t he,← (mem_powersetCard.mp hX).2]
    exact card_filter_le _ _
  · intro i hi j hj l hl
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hi
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hj
    obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hl
    obtain ⟨t,he,h⟩ := conflict hs ht hX hY hZ
    refine ⟨t,he,?_⟩
    rwa [(hf X (sub hX)).1.2 t he,(hf Y (sub hY)).1.2 t he,(hf Z (sub hZ)).1.2 t he]
  · intro i hi
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hi
    exact liftidx X hX
  · intro i hi t he d hd
    obtain ⟨X,hX,rfl⟩ := get i hi
    rw [← hmasks t he d hd,(hf X hX).1.2 t he]
    exact (hf X hX).2 t he d

end FK.Finite
