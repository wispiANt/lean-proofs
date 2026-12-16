module

public import FK.Basic

@[expose] public section

open Finset
namespace FK

variable {n : ℕ} {F G : Finset (Finset (Fin n))}

private def through (G : Finset (Finset (Fin n))) (a : Fin n) :=
  G.filter fun X => a ∈ X

/-- A star meeting a set away from its center has at most one edge per point. -/
private theorem star_bound (h : Admissible 2 F) (sub : G ⊆ F)
    (a : Fin n) (S : Finset (Fin n)) (ha : a ∉ S)
    (hit : ∀ X ∈ G, ¬ Disjoint X S) : (through G a).card ≤ S.card := by
  refine le_trans (card_le_card (t := S.image fun b => ({a,b} : Finset (Fin n))) ?_) card_image_le
  intro X hX
  obtain ⟨hG, hx⟩ := mem_filter.mp hX
  obtain ⟨b, hb, hs⟩ := not_disjoint_iff.mp (hit X hG)
  have hab : a ≠ b := by grind
  refine mem_image.mpr ⟨b, hs, eq_of_subset_of_card_le ?_ ?_⟩
  · simp [insert_subset_iff, hx, hb]
  · simp [h.uniform X (sub hG), hab]

private theorem split_edge (h : Admissible 2 F) (sub : G ⊆ F)
    (e : Finset (Fin n)) (he : e ∈ G) (d : ℕ)
    (deg : ∀ a, (through G a).card ≤ d) :
    G.card + 1 ≤ d + d + (G.filter fun X => Disjoint X e).card := by
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (h.uniform e (sub he))
  let A := through G a
  let B := through G b
  have ov : 0 < (A ∩ B).card :=
    card_pos.mpr ⟨{a,b}, by simp [A, B, through, he]⟩
  have cov : G ⊆ (A ∪ B) ∪ (G.filter fun X => Disjoint X {a,b}) := by
    intro X hX
    simp [A, B, through, hX, disjoint_insert_right]
    tauto
  have ub := (card_le_card cov).trans (card_union_le _ _)
  have eq := card_union_add_card_inter A B
  have da : A.card ≤ d := deg a
  have db : B.card ≤ d := deg b
  omega

private theorem common_center (h : Admissible 2 F) (sub : G ⊆ F)
    (meet : ∀ X ∈ G, ∀ Y ∈ G, ¬ Disjoint X Y) (big : 4 ≤ G.card) :
    ∃ a, ∀ X ∈ G, a ∈ X := by
  by_contra! no
  have deg : ∀ a, (through G a).card ≤ 2 := by
    intro a
    obtain ⟨Y,hY,ha⟩ := no a
    exact (star_bound h sub a Y ha (fun X hx => meet X hx Y hY)).trans_eq (h.uniform Y (sub hY))
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < G.card by omega)
  have b := split_edge h sub e he 2 deg
  have empty : (G.filter fun X => Disjoint X e) = ∅ :=
    filter_eq_empty_iff.mpr fun X hx => meet X hx e he
  rw [empty, card_empty] at b
  omega

/-- Above the second bound every vertex can be avoided by a matching of size two. -/
private theorem avoiding_pair (h : Admissible 2 F) (large : n + 2 < F.card) (a : Fin n) :
    ∃ X ∈ F, ∃ Y ∈ F, Disjoint X Y ∧ a ∉ X ∧ a ∉ Y := by
  let G := F.filter fun X => a ∉ X
  have sub : G ⊆ F := filter_subset _ _
  have degree : (through F a).card ≤ (univ.erase a).card := by
    apply star_bound h (Subset.refl _) a _ (by simp)
    intro X hx
    obtain ⟨b,c,hbc,rfl⟩ := card_eq_two.mp (h.uniform X hx)
    rw [not_disjoint_iff]
    by_cases ab : b = a
    · exact ⟨c, by simp, by simp [← ab, Ne.symm hbc]⟩
    · exact ⟨b, by simp, by simp [ab]⟩
  rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin] at degree
  have eq : (through F a).card + G.card = F.card :=
    card_filter_add_card_filter_not (fun X => a ∈ X)
  have pos := a.isLt
  by_contra! no
  have meet : ∀ X ∈ G, ∀ Y ∈ G, ¬ Disjoint X Y := by
    intro X hx Y hy d
    exact (mem_filter.mp hy).2 (no X (sub hx) Y (sub hy) d (mem_filter.mp hx).2)
  obtain ⟨b,hb⟩ := common_center h sub meet (by omega)
  obtain ⟨X,hx,hd⟩ := h.escape {a,b} (by exact card_insert_le _ _ |>.trans (by simp))
  exact disjoint_left.mp hd (hb X (mem_filter.mpr ⟨hx, fun ha =>
    disjoint_left.mp hd ha (by simp)⟩)) (by simp)

private theorem pair_hits (h : Admissible 2 F) {X Y : Finset (Fin n)}
    (hx : X ∈ F) (hy : Y ∈ F) (hd : Disjoint X Y) (Z : Finset (Fin n)) (hz : Z ∈ F) :
    ¬ Disjoint Z (X ∪ Y) := by
  rw [disjoint_union_right]
  exact fun h' => h.noThree ⟨Z,hz,X,hx,Y,hy,h'.1,h'.2,hd⟩

theorem graph_upper (h : Admissible 2 F) (_hn : 6 ≤ n) : F.card ≤ max 10 (n+2) := by
  by_contra! large
  have big : n + 2 < F.card := by omega
  have deg : ∀ a, (through F a).card ≤ 4 := by
    intro a
    obtain ⟨X,hx,Y,hy,d,ax,ay⟩ := avoiding_pair h big a
    apply (star_bound h (Subset.refl _) a (X ∪ Y) (by simp [ax,ay]) (pair_hits h hx hy d)).trans
    rw [card_union_of_disjoint d, h.uniform X hx, h.uniform Y hy]
  obtain ⟨e,he,_⟩ := h.two
  let G := F.filter fun Z => Disjoint Z e
  have sub : G ⊆ F := filter_subset _ _
  have count : F.card + 1 ≤ 4 + 4 + G.card := split_edge h (Subset.refl _) e he 4 deg
  have meet : ∀ X ∈ G, ∀ Y ∈ G, ¬ Disjoint X Y := by
    intro X hx Y hy d
    exact h.noThree ⟨X,sub hx,Y,sub hy,e,he,d,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩
  obtain ⟨a,ha⟩ := common_center h sub meet (by omega)
  obtain ⟨X,hx,Y,hy,d,ax,ay⟩ := avoiding_pair h big a
  have hit : ¬ Disjoint X e := fun he' => ax (ha X (mem_filter.mpr ⟨hx,he'⟩))
  obtain ⟨b,bx,be⟩ := not_disjoint_iff.mp hit
  have bound : (through G a).card ≤ ((X ∪ Y).erase b).card := by
    apply star_bound h sub a _ (by simp [ax,ay])
    intro Z hz
    obtain ⟨c,cz,cu⟩ := not_disjoint_iff.mp (pair_hits h hx hy d Z (sub hz))
    have cb : c ≠ b := fun eq => disjoint_left.mp (mem_filter.mp hz).2 cz (eq.symm ▸ be)
    exact not_disjoint_iff.mpr ⟨c,cz,mem_erase.mpr ⟨cb,cu⟩⟩
  have allG : through G a = G := filter_true_of_mem ha
  rw [allG, card_erase_of_mem (mem_union_left _ bx), card_union_of_disjoint d,
    h.uniform X hx, h.uniform Y hy] at bound
  omega

end FK
