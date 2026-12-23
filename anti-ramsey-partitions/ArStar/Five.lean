module

public import ArStar.CZ
public import ArStar.Basic

@[expose] public section

/-! The bound for `r = 5`. -/

namespace ArStar

open Finset

lemma one_le_cZ {m : ℕ} (hm : 2 ≤ m) : 1 ≤ cZ m := by
  have h1 : ((1 : ℕ) : ZMod m) ≠ 0 := cast_ne_zero' (by norm_num) (by omega)
  have hfree : ¬ HasRainbowZeroSum (fun _ : ZMod m => 0) := by
    rintro ⟨t, x, ht, hx, hinj, hs⟩
    have h2 : t = 1 := by
      have : Subsingleton (Fin t) := ⟨fun a b => hinj rfl⟩
      have := Fintype.card_le_one_iff_subsingleton.2 this
      rw [Fintype.card_fin] at this; omega
    subst h2
    exact hx 0 (by simpa using hs)
  refine le_trans ?_ (le_cZ (by omega) hfree)
  have : (fun _ : ZMod m => 0) '' {x | x ≠ 0} = {0} := by
    ext i; simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨1, by simpa using h1, h.symm⟩⟩
  rw [this, Set.ncard_singleton]

lemma nm {a b c : Fin 5} (h1 : a ≠ b) (h2 : a ≠ c) : a ∉ ({b, c} : Finset (Fin 5)) := by
  rw [mem_insert, mem_singleton, not_or]; exact ⟨h1, h2⟩

lemma dj {a b c d : Fin 5} (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    Disjoint ({a, b} : Finset (Fin 5)) {c, d} := by
  rw [disjoint_insert_left, disjoint_singleton_left]; exact ⟨nm h1 h2, nm h3 h4⟩

/-- Pairwise intersecting pairs in a set of five points: a star or a triangle. -/
lemma pairs_five : ∀ F ∈ (powersetCard 2 (univ : Finset (Fin 5))).powerset,
    (∀ D ∈ F, ∀ E ∈ F, ¬ Disjoint D E) → (∃ v, ∀ D ∈ F, v ∈ D) ∨
      ∃ x y z u w : Fin 5, F = {{x, y}, {x, z}, {y, z}} ∧
        [x, y, z, u, w].Nodup ∧ ∀ t, t ∈ [x, y, z, u, w] := by
  decide +kernel

theorem bound_five : Bound 5 := by
  classical
  intro f hf
  have hW : Fintype.card (Fin 5) = 5 := Fintype.card_fin _
  have hc : 1 ≤ cZ 3 := one_le_cZ (by norm_num)
  rw [show Nat.choose (5 - 1) ((5 + 1) / 2) = 4 by decide, show (5 + 1) / 2 = 3 by norm_num]
  suffices h : (colours f).card ≤ 5 by omega
  have hne0 : ∀ D : Finset (Fin 5), 0 < D.card → D ≠ ∅ := by rintro D h rfl; simp at h
  have hneu : ∀ D : Finset (Fin 5), D.card < 5 → D ≠ univ := by
    rintro D h rfl; rw [card_univ, hW] at h; omega
  set L := (univ : Finset (Fin 5)).image fun x => f {x} with hL
  have hLm : ∀ x, f {x} ∈ L := fun x => mem_image_of_mem _ (mem_univ x)
  set P := (powersetCard 2 (univ : Finset (Fin 5))).filter fun D => f D ∉ L with hP
  have hP2 : ∀ D ∈ P, D.card = 2 ∧ f D ∉ L := fun D hD =>
    ⟨(mem_powersetCard.1 (mem_filter.1 hD).1).2, (mem_filter.1 hD).2⟩
  -- every colour is seen on a point or on a pair
  have hcol : colours f ⊆ L ∪ P.image f := by
    intro i hi
    obtain ⟨S, h0, h1, rfl⟩ := mem_colours.1 hi
    have small : ∀ S : Finset (Fin 5), S ≠ ∅ → S.card ≤ 2 → f S ∈ L ∪ P.image f := by
      intro S h0 h2
      have := card_pos.2 (nonempty_iff_ne_empty.2 h0)
      obtain h | h : S.card = 1 ∨ S.card = 2 := by omega
      · obtain ⟨x, rfl⟩ := card_eq_one.1 h
        exact mem_union_left _ (hLm x)
      · by_cases h' : f S ∈ L
        · exact mem_union_left _ h'
        · exact mem_union_right _ (mem_image_of_mem _
            (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, h⟩, h'⟩))
    rcases Nat.lt_or_ge 2 S.card with h | h
    · rw [← hf.compl S h0 h1]
      refine small _ (fun h' => h1 ((compl_eq_empty_iff _).1 h')) ?_
      rw [card_compl, hW]; omega
    · exact small S h0 h
  -- points of such a pair have the same colour
  have hsame : ∀ x y : Fin 5, {x, y} ∈ P → f {x} = f {y} := by
    intro x y h
    obtain ⟨h1, h2⟩ := hP2 _ h
    by_contra hne
    have hxy : x ≠ y := by rintro rfl; exact hne rfl
    have h3 := hf.tri {x} {y} (singleton_ne_empty x) (singleton_ne_empty y)
      (by rw [disjoint_singleton]; exact hxy)
      (by rw [show ({x} ∪ {y} : Finset (Fin 5)) = {x, y} from rfl]; exact hneu _ (by omega)) hne
    rw [show ({x} ∪ {y} : Finset (Fin 5)) = {x, y} from rfl] at h3
    rcases h3 with h3 | h3 <;> rw [h3] at h2 <;> exact h2 (hLm _)
  -- disjoint pairs with different colours
  have hdis : ∀ D E : Finset (Fin 5), D.card = 2 → E.card = 2 → Disjoint D E → f D ≠ f E →
      ∀ z, z ∉ D → z ∉ E → f {z} = f D ∨ f {z} = f E := by
    intro D E hD hE hd hne z hz hz'
    have hc4 : (D ∪ E).card = 4 := by rw [card_union_of_disjoint hd, hD, hE]
    have h1 := hf.tri D E (hne0 _ (by omega)) (hne0 _ (by omega)) hd (hneu _ (by omega)) hne
    have h2 : (D ∪ E)ᶜ = {z} := by
      symm
      refine eq_of_subset_of_card_le ?_ ?_
      · rw [singleton_subset_iff, mem_compl, mem_union]; tauto
      · rw [card_compl, hW, hc4, card_singleton]
    rwa [← hf.compl _ (hne0 _ (by omega)) (hneu _ (by omega)), h2] at h1
  obtain ⟨F, hFP, hinj, himg⟩ : ∃ F ⊆ P, Set.InjOn f (F : Set (Finset (Fin 5))) ∧ F.image f = P.image f := by
    have hex : ∀ i ∈ P.image f, ∃ D ∈ P, f D = i := fun i hi => by simpa using hi
    choose! g hg1 hg2 using hex
    refine ⟨(P.image f).image g, ?_, ?_, ?_⟩
    · intro D hD
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hD
      exact hg1 i hi
    · intro D hD E hE h
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hD)
      obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_coe.1 hE)
      rw [hg2 i hi, hg2 j hj] at h; rw [h]
    · rw [image_image]
      conv_rhs => rw [← image_id (s := P.image f)]
      exact image_congr fun i hi => hg2 i hi
  have hint : ∀ D ∈ F, ∀ E ∈ F, ¬ Disjoint D E := by
    intro D hD E hE hd
    obtain ⟨a1, a2⟩ := hP2 D (hFP hD)
    obtain ⟨b1, b2⟩ := hP2 E (hFP hE)
    have hDE : D ≠ E := by
      rintro rfl; rw [disjoint_self_iff_empty] at hd; rw [hd] at a1; simp at a1
    have hc4 : (D ∪ E).card = 4 := by rw [card_union_of_disjoint hd, a1, b1]
    obtain ⟨z, hz⟩ : ∃ z, z ∉ D ∪ E := by
      by_contra h; push Not at h
      have : D ∪ E = univ := eq_univ_of_forall h
      rw [this, card_univ, hW] at hc4; omega
    rw [mem_union, not_or] at hz
    rcases hdis D E a1 b1 hd (fun h => hDE (hinj hD hE h)) z hz.1 hz.2 with h | h
    · exact a2 (h ▸ hLm z)
    · exact b2 (h ▸ hLm z)
  have htot : (colours f).card ≤ L.card + F.card := by
    refine (card_le_card hcol).trans ((card_union_le _ _).trans ?_)
    rw [← himg]; exact Nat.add_le_add_left card_image_le _
  refine htot.trans ?_
  rcases pairs_five F (mem_powerset.2 fun D hD => (mem_filter.1 (hFP hD)).1) hint with
    ⟨v, hv⟩ | ⟨x, y, z, u, w, hF, hnd, hall⟩
  · -- a star
    let W := (univ : Finset (Fin 5)).filter fun y => y ≠ v ∧ {v, y} ∈ F
    have hvW : v ∉ W := by simp [W]
    have h1 : F ⊆ W.image fun y => {v, y} := by
      intro D hD
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (hP2 D (hFP hD)).1
      have := hv _ hD
      rw [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact mem_image.2 ⟨b, mem_filter.2 ⟨mem_univ _, hab.symm, hD⟩, rfl⟩
      · refine mem_image.2 ⟨a, mem_filter.2 ⟨mem_univ _, hab, ?_⟩, pair_comm _ _⟩
        rw [pair_comm]; exact hD
    have h2 : L ⊆ insert (f {v}) ((insert v W)ᶜ.image fun x => f {x}) := by
      intro i hi
      obtain ⟨x, -, rfl⟩ := mem_image.1 hi
      by_cases hx : x ∈ insert v W
      · rw [mem_insert] at hx
        rcases hx with rfl | hx
        · exact mem_insert_self _ _
        · rw [← hsame v x (hFP (mem_filter.1 hx).2.2)]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_image_of_mem _ (mem_compl.2 hx))
    have h3 := (card_le_card h1).trans card_image_le
    have h4 := (card_le_card h2).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))
    have h5 := card_le_univ (insert v W)
    rw [card_compl, hW, card_insert_of_notMem hvW] at h4
    rw [hW, card_insert_of_notMem hvW] at h5
    omega
  · -- a triangle
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_iff,
      List.nodup_nil, and_true] at hnd
    obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hnd
    have hxy : ({x, y} : Finset (Fin 5)) ∈ F := by rw [hF]; simp
    have hxz : ({x, z} : Finset (Fin 5)) ∈ F := by rw [hF]; simp
    have e1 := hsame _ _ (hFP hxy)
    have e2 := hsame _ _ (hFP hxz)
    have hFc : F.card ≤ 3 := by rw [hF]; exact card_le_three
    have hne : f {x, y} ≠ f {x, z} := by
      intro h
      have := hinj hxy hxz h
      have h' : y ∈ ({x, z} : Finset (Fin 5)) := by rw [← this]; simp
      rw [mem_insert, mem_singleton] at h'
      rcases h' with h' | h'
      · exact n1 h'.symm
      · exact n5 h'
    -- the pair outside has the colour of the triangle
    have huw : f {u, w} = f {x} := by
      by_cases h : f {x, y} = f {u, w}
      · have h' : f {x, z} ≠ f {u, w} := fun h' => hne (h.trans h'.symm)
        have := hdis {x, z} {u, w} (card_pair n2) (card_pair n10) (dj n3 n4 n8 n9) h' y
          (nm (Ne.symm n1) n5) (nm n6 n7)
        rcases this with h3 | h3
        · exact absurd (h3 ▸ hLm y) (hP2 _ (hFP hxz)).2
        · rw [← h3, e1]
      · have := hdis {x, y} {u, w} (card_pair n1) (card_pair n10) (dj n3 n4 n6 n7) h z
          (nm (Ne.symm n2) (Ne.symm n5)) (nm n8 n9)
        rcases this with h3 | h3
        · exact absurd (h3 ▸ hLm z) (hP2 _ (hFP hxy)).2
        · rw [← h3, e2]
    have h2 : ∃ i j, L ⊆ {i, j} := by
      by_cases h : f {u} = f {w}
      · refine ⟨f {x}, f {u}, fun i hi => ?_⟩
        obtain ⟨t, -, rfl⟩ := mem_image.1 hi
        have := hall t
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rw [mem_insert, mem_singleton]
        rcases this with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inl e1.symm
        · exact Or.inl e2.symm
        · exact Or.inr rfl
        · exact Or.inr h.symm
      · have h3 := hf.tri {u} {w} (singleton_ne_empty _) (singleton_ne_empty _)
          (by rw [disjoint_singleton]; exact n10)
          (by rw [show ({u} ∪ {w} : Finset (Fin 5)) = {u, w} from rfl]
              exact hneu _ (by rw [card_pair n10]; norm_num)) h
        rw [show ({u} ∪ {w} : Finset (Fin 5)) = {u, w} from rfl, huw] at h3
        refine ⟨f {u}, f {w}, fun i hi => ?_⟩
        obtain ⟨t, -, rfl⟩ := mem_image.1 hi
        have := hall t
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rw [mem_insert, mem_singleton]
        rcases this with rfl | rfl | rfl | rfl | rfl
        · exact h3
        · rw [← e1]; exact h3
        · rw [← e2]; exact h3
        · exact Or.inl rfl
        · exact Or.inr rfl
    obtain ⟨i, j, h2⟩ := h2
    have := (card_le_card h2).trans card_le_two
    omega

end ArStar
