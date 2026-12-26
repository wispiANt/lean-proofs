module

public import CrossUniform.Density
public import CrossUniform.Exchange

@[expose] public section

open Finset
namespace CrossUniform.Orders
variable {α : Type} [DecidableEq α] {m : ℕ} {L : ℕ → α}

theorem ground_card (hl : Distinct m L) : (ground m L).card = m := by
  induction m generalizing L with
  | zero => simp [ground]
  | succ m ih =>
    rw [ground_succ,card_insert_of_notMem (head_out hl),ih hl.rest']

theorem realize (hl : Distinct m L) (X Y : Finset α) (hxy : X ⊆ Y) (hy : Y ⊆ ground m L) :
    ∃ o ∈ space m, pref m L o X.card = X ∧ pref m L o Y.card = Y := by
  induction m generalizing L X Y with
  | zero =>
    have he : ground 0 L = ∅ := by simp [ground]
    rw [he] at hy
    have ey := subset_empty.mp hy
    have ex := subset_empty.mp (hxy.trans hy)
    subst X Y
    exact ⟨(),mem_singleton_self _,rfl,rfl⟩
  | succ m ih =>
    rw [ground_succ] at hy
    have hy' : Y.erase (L 0) ⊆ ground m (rest L) :=
      fun _ h => (mem_insert.mp (hy (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
    obtain ⟨o,ho,h1,h2⟩ := ih hl.rest' _ _ (erase_subset_erase _ hxy) hy'
    have hcard := (card_le_card hy').trans_eq (ground_card hl.rest')
    have hsub := card_le_card hxy
    have aux (p : ℕ) (hp : p ≤ m) (ex : p < X.card ↔ L 0 ∈ X)
        (ey : p < Y.card ↔ L 0 ∈ Y) :
        ∃ q ∈ space (m+1), pref (m+1) L q X.card = X ∧ pref (m+1) L q Y.card = Y := by
      have he (U : Finset α) (h : p < U.card ↔ L 0 ∈ U)
          (hu : pref m (rest L) o (U.erase (L 0)).card = U.erase (L 0)) :
          pref (m+1) L (o,p) U.card = U := by
        rw [pref]
        split
        · rename_i e
          rw [card_erase_of_mem (h.mp e)] at hu
          rw [hu,insert_erase (h.mp e)]
        · rename_i e
          rwa [erase_eq_of_notMem (mt h.mpr e)] at hu
      exact ⟨(o,p),mem_product.mpr ⟨ho,mem_range.mpr (by omega : p < m+1)⟩,
        he X ex h1,he Y ey h2⟩
    by_cases hx : L 0 ∈ X
    · exact aux 0 (Nat.zero_le _) (iff_of_true (card_pos.mpr ⟨_,hx⟩) hx)
        (iff_of_true (card_pos.mpr ⟨_,hxy hx⟩) (hxy hx))
    by_cases he : L 0 ∈ Y
    · have hlt := card_lt_card (show X ⊂ Y from ⟨hxy,fun h => hx (h he)⟩)
      rw [card_erase_of_mem he] at hcard
      exact aux X.card (by omega) (by simp [hx]) (iff_of_true hlt he)
    rw [erase_eq_of_notMem he] at hcard
    exact aux m le_rfl (iff_of_false (by omega) hx) (iff_of_false (by omega) he)

/-- All inclusion edges occur as two consecutive prefixes. -/
theorem constant_faces {n a : ℕ} {L : ℕ → Fin n} (hl : Distinct (m+1) L)
    (ha : a+1 ≤ m) (T : Finset (Fin n) → Prop)
    (he : ∀ o ∈ space m, test m (rest L) T (a+1) o = test m (rest L) (incl L T) a o) :
    ∀ X Y, Seed (ground (m+1) L) (a+1) X → Seed (ground (m+1) L) (a+1) Y → T X → T Y := by
  let J := ground m (rest L)
  have agree (F G) (hf : Seed J a F) (hg : Seed J (a+1) G) (hsub : F ⊆ G) :
      incl L T F ↔ T G := by
    obtain ⟨o,ho,h1,h2⟩ := realize hl.rest' F G hsub hg.1
    rw [hf.2] at h1
    rw [hg.2] at h2
    have hh := he o ho
    unfold test at hh
    rw [h1,h2] at hh
    unfold hit at hh
    split at hh <;> split at hh <;> simp_all only [zero_ne_one,one_ne_zero]
  have rep (X) (hx : Seed (ground (m+1) L) (a+1) X) :
      ∃ G, Seed J (a+1) G ∧ (T X ↔ T G) := by
    obtain ⟨hs,hc⟩ := hx
    rw [ground_succ] at hs
    by_cases h : L 0 ∈ X
    · have hf : Seed J a (X.erase (L 0)) :=
        ⟨fun _ e => (mem_insert.mp (hs (mem_erase.mp e).2)).resolve_left (mem_erase.mp e).1,
         by rw [card_erase_of_mem h,hc]; omega⟩
      obtain ⟨G,hg,hs',hc'⟩ := exists_subsuperset_card_eq hf.1
        (show (X.erase (L 0)).card ≤ a+1 by rw [hf.2];omega)
        (by unfold J; rw [ground_card hl.rest']; exact ha)
      have hh := agree _ _ hf ⟨hs',hc'⟩ hg
      rw [incl,insert_erase h] at hh
      exact ⟨G,⟨hs',hc'⟩,hh⟩
    · exact ⟨X,⟨fun _ e => (mem_insert.mp (hs e)).resolve_left (fun eq => h (eq ▸ e)),hc⟩,Iff.rfl⟩
  intro X Y hx hy hh
  obtain ⟨U,hu,he⟩ := rep X hx
  obtain ⟨V,hv,he'⟩ := rep Y hy
  exact he'.mpr (section_constant _ T agree hu hv (he.mp hh))

end CrossUniform.Orders
