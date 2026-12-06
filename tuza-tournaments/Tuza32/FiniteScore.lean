module

public import Tuza32.FiniteCore

@[expose] public section

open Finset
open scoped Classical

namespace Tuza32.Finite

noncomputable section
variable {n : ℕ} {adj : Fin n → Fin n → Prop}

/-- An enumeration of a vertex subset of the tournament. -/
def enum (S : Finset (Fin n)) : Fin S.card ≃ ↥S :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm

def emb (S : Finset (Fin n)) : Fin S.card ↪ Fin n :=
  (enum S).toEmbedding.trans (Function.Embedding.subtype _)

lemma mem_range_emb (S : Finset (Fin n)) (v : Fin n) : v ∈ Set.range (emb S) ↔ v ∈ S := by
  constructor
  · rintro ⟨i, rfl⟩
    exact (enum S i).property
  · intro h
    exact ⟨(enum S).symm ⟨v, h⟩, by simp [emb]⟩

def induced (S : Finset (Fin n)) (adj : Fin n → Fin n → Prop) : Fin S.card → Fin S.card → Prop :=
  fun i j => adj (emb S i) (emb S j)

lemma induced_tour (hT : IsTournament adj) (S : Finset (Fin n)) : IsTournament (induced S adj) :=
  ⟨fun i => hT.irrefl (emb S i), fun i j h => hT.tour (emb S i) (emb S j) ((emb S).injective.ne h)⟩

lemma induced_deg (S : Finset (Fin n)) (i : Fin S.card) :
    outdeg (induced S adj) i = (S.filter fun v => adj (emb S i) v).card := by
  rw [outdeg, ← card_map (emb S)]
  congr 1
  ext v
  simp only [mem_map, mem_filter, induced]
  constructor
  · rintro ⟨j, h, rfl⟩
    change j ∈ (univ : Finset (Fin S.card)).filter (fun w => adj (emb S i) (emb S w)) at h
    exact ⟨(enum S j).property, (mem_filter.1 h).2⟩
  · rintro ⟨hv, h⟩
    obtain ⟨j, rfl⟩ := (mem_range_emb S v).2 hv
    refine ⟨j, ?_, rfl⟩
    change j ∈ (univ : Finset (Fin S.card)).filter (fun w => adj (emb S i) (emb S w))
    exact mem_filter.2 ⟨mem_univ _, h⟩

lemma map_trans_iff (S : Finset (Fin n)) (U : Finset (Fin S.card)) :
    U.map (emb S) ∈ transSets adj ↔ U ∈ transSets (induced S adj) := by
  let e := emb S
  have hv (i j k : Fin S.card) : (verts (i,j,k)).map e = verts (e i,e j,e k) := by
    simp [verts]
  constructor
  · intro h
    obtain ⟨⟨a,b,c⟩, ht, he⟩ := mem_image.1 h
    have hmem (w : Fin n) (hw : w ∈ verts (a,b,c)) : w ∈ Set.range e := by
      rw [he] at hw
      obtain ⟨j, -, rfl⟩ := mem_map.1 hw
      exact ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := hmem a (by simp [verts])
    obtain ⟨j, rfl⟩ := hmem b (by simp [verts])
    obtain ⟨k, rfl⟩ := hmem c (by simp [verts])
    refine mem_image.2 ⟨(i,j,k), mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2⟩, ?_⟩
    exact map_injective e ((hv i j k).trans he)
  · intro h
    obtain ⟨⟨i,j,k⟩, ht, rfl⟩ := mem_image.1 h
    exact mem_image.2 ⟨(e i,e j,e k), mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2⟩, (hv i j k).symm⟩

lemma map_cyc (S : Finset (Fin n)) :
    (cycSets (induced S adj)).image (Finset.map (emb S)) =
      (cycSets adj).filter (· ⊆ S) := by
  ext U
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨V, hv, rfl⟩
    have hV := mem_filter.1 hv
    refine ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by simpa using (mem_powersetCard.1 hV.1).2⟩,
      fun h => hV.2 ((map_trans_iff S V).1 h)⟩, ?_⟩
    intro x hx
    obtain ⟨j, -, rfl⟩ := mem_map.1 hx
    exact (enum S j).2
  · rintro ⟨hU, hUS⟩
    let e := emb S
    have hR (v : Fin n) (hv : v ∈ U) : v ∈ Set.range e := (mem_range_emb S v).2 (hUS hv)
    let V := U.preimage e e.injective.injOn
    have hV : V.map e = U := by
      rw [map_eq_image]
      exact image_preimage_of_bij (e : Fin S.card → Fin n) U ⟨fun _ h => h, e.injective.injOn, fun w hw => by
        obtain ⟨i, hi⟩ := hR w hw
        refine ⟨i, ?_, hi⟩
        change e i ∈ U
        rw [hi]
        exact mem_coe.1 hw⟩
    have hUc := mem_filter.1 hU
    refine ⟨V, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩, hV⟩
    · rw [← card_map e, hV]; exact (mem_powersetCard.1 hUc.1).2
    · intro h
      exact hUc.2 (hV ▸ (map_trans_iff S V).2 h)

/-- Sum of the four cycle classes is the number of cyclic triples after deleting `x`. -/
lemma sum_y_eq_induced (x : Fin n) :
    let S := (univ : Finset (Fin n)).erase x
    ∑ j : Fin 4, yA adj x j = (cycSets (induced S adj)).card := by
  dsimp only
  let S := (univ : Finset (Fin n)).erase x
  have hS : (cycSets adj).filter (· ⊆ S) = (cycSets adj).filter (fun U => x ∉ U) := by
    ext U
    simp only [mem_filter, and_congr_right_iff]
    intro _
    constructor
    · intro hs hxU
      exact (mem_erase.1 (hs hxU)).1 rfl
    · intro hxU v hv
      exact mem_erase.2 ⟨fun h => hxU (h ▸ hv), mem_univ _⟩
  have hright : (cycSets (induced S adj)).card = ((cycSets adj).filter fun U => x ∉ U).card := by
    rw [← hS, ← map_cyc (adj := adj) S, card_image_of_injective _ (map_injective _)]
  have hsplit := card_filter_add_card_filter_not (s := cycSets adj) (p := fun U => x ∈ U)
  change (cycAt adj x).card + ((cycSets adj).filter fun U => x ∉ U).card = (cycSets adj).card at hsplit
  rw [← hright] at hsplit
  have ht := sum_yA (adj := adj) x
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change yA adj x 0 + (yA adj x 1 + (yA adj x 2 + yA adj x 3)) = (cycSets (induced S adj)).card
  omega

/-- For the even-order anchor, every score is at least as far from the half-integral
mean as the anchor's score. This integer form is unchanged by arc reversal. -/
def balancedAnchor (adj : Fin n → Fin n → Prop) (x : Fin n) : Prop :=
  ∀ z, max (outdeg adj x) (n - 1 - outdeg adj x) ≤
    max (outdeg adj z) (n - 1 - outdeg adj z)

lemma balancedAnchor_rev (hT : IsTournament adj) {x : Fin n} (h : balancedAnchor adj x) :
    balancedAnchor (rev adj) x := by
  have e (z : Fin n) : outdeg (rev adj) z = n - 1 - outdeg adj z := by
    have := outdeg_rev hT z
    omega
  intro z
  have ex := e x
  have ez := e z
  have dx : n - 1 - outdeg (rev adj) x = outdeg adj x := by have := outdeg_rev hT x; omega
  have dz : n - 1 - outdeg (rev adj) z = outdeg adj z := by have := outdeg_rev hT z; omega
  rw [dx, dz, ex, ez, max_comm _ (outdeg adj x), max_comm _ (outdeg adj z)]
  exact h z

lemma even_y_score (hT : IsTournament adj) {q a : ℕ} (hn : n = q + q) {x : Fin n}
    (hx : outdeg adj x = a) (ha : q ≤ a) (hmin : balancedAnchor adj x) :
    (∑ j : Fin 4, (yA adj x j : ℚ)) ≤ ((n - 1).choose 3 : ℚ) - tMin (n - 1) -
      ((n - 1 : ℕ) : ℚ) * ((a : ℚ) - q)^2 / 2 := by
  let S := (univ : Finset (Fin n)).erase x
  have hSc : S.card = n - 1 := by simp [S]
  have hnpos : 0 < n := Fin.pos x
  have hqn : (n : ℚ) = (q : ℚ) + q := by exact_mod_cast hn
  have hcardq : (S.card : ℚ) = (q : ℚ) + q - 1 := by
    have e : S.card + 1 = n := by omega
    have eq : (S.card : ℚ) + 1 = n := by exact_mod_cast e
    linarith
  have hm : scoreMean S.card = (q : ℚ) - 1 := by unfold scoreMean; linarith
  have ho : Odd S.card := ⟨q - 1, by omega⟩
  have hvar (i : Fin S.card) : ((a : ℚ) - q)^2 ≤ ((outdeg (induced S adj) i : ℚ) - scoreMean S.card)^2 := by
    let v := emb S i
    have hd : (outdeg (induced S adj) i : ℚ) + (if adj v x then 1 else 0) = outdeg adj v := by
      have e : ((S.filter fun w => adj v w).card : ℕ) + (if adj v x then 1 else 0) = outdeg adj v := by
        by_cases h : adj v x
        · have hm : x ∈ (univ : Finset (Fin n)).filter (adj v) := by simpa using h
          have he : S.filter (adj v) = ((univ : Finset (Fin n)).filter (adj v)).erase x := by ext w; simp [S, and_comm]
          rw [he, card_erase_of_mem hm, ite_eq_left h, outdeg]
          exact Nat.sub_add_cancel (card_pos.2 ⟨x, hm⟩)
        · have he : S.filter (adj v) = (univ : Finset (Fin n)).filter (adj v) := by
            ext w
            by_cases hw : w = x <;> simp [S, hw, h]
          simp [he, h, outdeg]
      rw [induced_deg]
      by_cases h : adj v x <;> simp only [h, ite_true, ite_false] at e ⊢ <;> exact_mod_cast e
    have hs : a ≤ outdeg adj v ∨ outdeg adj v ≤ n - 1 - a := by
      have h := hmin v
      rw [hx] at h
      have e : n - 1 - a ≤ a := by omega
      rw [max_eq_left e, le_max_iff] at h
      omega
    have haq : (q : ℚ) ≤ a := by exact_mod_cast ha
    rw [hm]
    rcases hs with hs | hs
    · have hsq : (a : ℚ) ≤ outdeg adj v := by exact_mod_cast hs
      have hi : (a : ℚ) - q ≤ (outdeg (induced S adj) i : ℚ) - (q - 1) := by
        split_ifs at hd <;> linarith
      exact sq_le_sq' (by linarith) hi
    · have hax : a + 1 ≤ n := by have := outdeg_rev hT x; omega
      have hsq : outdeg adj v + a + 1 ≤ n := by omega
      have hsq' : (outdeg adj v : ℚ) + a + 1 ≤ n := by exact_mod_cast hsq
      have hi : (outdeg (induced S adj) i : ℚ) - (q - 1) ≤ -((a : ℚ) - q) := by
        split_ifs at hd <;> linarith
      have hb : ((a : ℚ) - q)^2 ≤ (-((outdeg (induced S adj) i : ℚ) - (q - 1)))^2 :=
        sq_le_sq' (by linarith) (by linarith)
      simpa only [neg_sq] using hb
  have hvarSum := sum_le_sum (s := (univ : Finset (Fin S.card))) (fun i _ => hvar i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hvarSum
  have hscore := ttCount_score (induced_tour hT S)
  have ht : tMin S.card = (S.card : ℚ) * scoreMean S.card * (scoreMean S.card - 1) / 2 := by
    rw [tMin_odd ho, scoreMean]; ring
  have hc : ((cycSets (induced S adj)).card : ℚ) + ttCount (induced S adj) = S.card.choose 3 := by
    exact_mod_cast card_cycSets (induced_tour hT S)
  have hy : (∑ j : Fin 4, (yA adj x j : ℚ)) = (cycSets (induced S adj)).card := by
    exact_mod_cast sum_y_eq_induced (adj := adj) x
  rw [hy, ← hSc, ht]
  linarith

/-- Most-balanced vertex selection, with reversal choosing the larger side. -/
theorem even_reduce (n g : ℕ) (hn : 0 < n) (he : n % 2 = 0)
    (h : ∀ (adj : Fin n → Fin n → Prop), IsTournament adj → ∀ x,
      balancedAnchor adj x → n / 2 ≤ outdeg adj x → ∃ P, IsPacking adj P ∧ g ≤ P.card) :
    NuLB n g := by
  intro adj hT
  have hn' : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  obtain ⟨x, -, hx⟩ := exists_min_image univ (fun z => max (outdeg adj z) (n - 1 - outdeg adj z)) hn'
  have hb : balancedAnchor adj x := fun z => hx z (mem_univ _)
  by_cases ha : n / 2 ≤ outdeg adj x
  · exact h adj hT x hb ha
  · have hr := outdeg_rev hT x
    obtain ⟨P, hp, hc⟩ := h (rev adj) hT.rev x (balancedAnchor_rev hT hb) (by omega)
    obtain ⟨hp', hc'⟩ := packing_of_rev hp
    exact ⟨_, hp', by omega⟩

end
end Tuza32.Finite
