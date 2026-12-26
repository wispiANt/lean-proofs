module

public import CrossUniform.Shadow

@[expose] public section

open Finset
namespace CrossUniform.Orders
variable {α : Type} [DecidableEq α] {m : ℕ} {L : ℕ → α} {T : Finset α → Prop}

def ground (m : ℕ) (L : ℕ → α) := (range m).image L

open Classical in
noncomputable def count (m : ℕ) (L : ℕ → α) (T : Finset α → Prop) (b : ℕ) :=
  (((ground m L).powersetCard b).filter T).card

theorem ground_succ (m : ℕ) (L : ℕ → α) :
    ground (m+1) L = insert (L 0) (ground m (rest L)) := by
  ext x
  simp only [ground,mem_insert,mem_image,mem_range,rest]
  constructor
  · rintro ⟨_|i,hi,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i,by omega,rfl⟩
  · rintro (rfl|⟨i,hi,rfl⟩)
    · exact ⟨0,by omega,rfl⟩
    · exact ⟨i+1,by omega,rfl⟩

theorem head_out (hl : Distinct (m+1) L) : L 0 ∉ ground m (rest L) := by
  intro h
  obtain ⟨i,hi,e⟩ := mem_image.mp h
  rw [mem_range] at hi
  have := hl (i+1) (by omega) 0 (by omega) e
  omega

theorem count_insert (hl : Distinct (m+1) L) (T : Finset α → Prop) (b : ℕ) :
    count (m+1) L T (b+1) = count m (rest L) T (b+1) + count m (rest L) (incl L T) b := by
  classical
  have hn := head_out hl
  unfold count
  rw [ground_succ,powersetCard_succ_insert hn,filter_union,filter_image,card_union_of_disjoint]
  · congr 1
    apply card_image_of_injOn
    intro X hx Y hy he
    have hu : L 0 ∉ X := fun h => hn ((mem_powersetCard.mp (mem_filter.mp hx).1).1 h)
    have hv : L 0 ∉ Y := fun h => hn ((mem_powersetCard.mp (mem_filter.mp hy).1).1 h)
    simpa [hu,hv] using congrArg (fun Z : Finset α => Z.erase (L 0)) he
  · apply disjoint_left.mpr
    intro X hx hy
    obtain ⟨Y,_,rfl⟩ := mem_image.mp hy
    exact hn ((mem_powersetCard.mp (mem_filter.mp hx).1).1 (mem_insert_self _ _))

theorem density_count (hl : Distinct m L) (T : Finset α → Prop) (b : ℕ) :
    density m L T b * m.choose b = count m L T b := by
  classical
  induction m generalizing L T b with
  | zero =>
    cases b with
    | zero => by_cases h : T ∅ <;> simp [density,count,ground,hit,filter_singleton,h]
    | succ b => simp [count,ground,powersetCard_eq_empty.mpr (show (∅ : Finset α).card < b+1 by simp)]
  | succ m ih =>
    cases b with
    | zero =>
      rw [density]
      simpa [count] using ih hl.rest' T 0
    | succ b =>
      by_cases he : m < b
      · have hcard : (ground (m+1) L).card < b+1 :=
          lt_of_le_of_lt card_image_le (by rw [card_range];omega)
        have hh : (ground (m+1) L).powersetCard (b+1) = ∅ :=
          powersetCard_eq_empty.mpr hcard
        simp [Nat.choose_eq_zero_of_lt (by omega : m+1 < b+1),count,hh]
      have e1 := (binomial_steps (show b ≤ m by omega)).2
      have e2 := congrArg (fun x : ℕ => (x:ℚ)) (Nat.choose_succ_succ' m b)
      push_cast at e2
      have hp : (m:ℚ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      rw [density,count_insert hl,Nat.add_sub_cancel,Nat.cast_add (count _ _ _ _),← ih hl.rest' T (b+1),
        ← ih hl.rest' (incl L T) b]
      let c := ((b+1:ℕ):ℚ)/(m+1)
      have ec : c * (m+1).choose (b+1) = (m.choose b:ℚ) := by
        unfold c
        rw [div_mul_eq_mul_div,div_eq_iff hp]; push_cast; linarith
      have ed : (1-c)*(m+1).choose (b+1) = (m.choose (b+1):ℚ) := by linarith
      unfold c at ec ed
      linarith only [congrArg (fun z => z*density m (rest L) (incl L T) b) ec,
        congrArg (fun z => z*density m (rest L) T (b+1)) ed]

def shadow (T : Finset α → Prop) (X : Finset α) := ∃ Y ⊆ X, T Y

omit [DecidableEq α] in
theorem shadow_up (T : Finset α → Prop) : Up (shadow T) := by
  rintro X Y h ⟨Z,hz,ht⟩
  exact ⟨Z,hz.trans h,ht⟩

theorem shadow_favors (hf : Favors m L T) : Favors m L (shadow T) := by
  rintro i j hij hj X hi hx ⟨Y,hy,ht⟩
  by_cases e : L j ∈ Y
  · have hs : Y.erase (L j) ⊆ X := by
      intro x h
      obtain ⟨hne,hm⟩ := mem_erase.mp h
      exact (mem_insert.mp (hy hm)).resolve_left hne
    refine ⟨_,insert_subset_insert (L i) hs,hf i j hij hj _ (fun h => hi (hs h))
      (notMem_erase _ _) ?_⟩
    rwa [insert_erase e]
  · refine ⟨Y,?_,ht⟩
    intro x h
    exact mem_insert_of_mem ((mem_insert.mp (hy h)).resolve_left (fun he => e (he ▸ h)))

theorem shadow_test {a : ℕ} (ha : a ≤ m) (hl : Distinct m L)
    (ht : ∀ X, T X → X.card = a) (o : Code m) (ho : o ∈ space m) :
    test m L (shadow T) a o = test m L T a o := by
  have he : shadow T (pref m L o a) ↔ T (pref m L o a) := by
    constructor
    · rintro ⟨Y,hy,h⟩
      rwa [← eq_of_subset_of_card_le hy ((pref_card hl o ho a ha).le.trans (ht Y h).ge)]
    · exact fun h => ⟨_,Subset.rfl,h⟩
  unfold test hit; split <;> split <;> grind

/-- Random-order comparison. Each insertion code represents one order.
The left side of the slack compares the actual test at a to the density
of its upper shadow at a+h. -/
theorem random_order {a h : ℕ} {D : Finset α → Prop} {W d : ℕ → ℚ}
    (hh : 0 < h) (ha : a+h ≤ m) (hl : Distinct m L)
    (hd : Down D) (hf : Favors m L D) (ht : ∀ X, T X → X.card = a)
    (hg : Favors m L T) (hw : Weights m h W d) :
    0 ≤ slack (space m) (weight m L D W) (test m L T a)
      (count m L (shadow T) (a+h) / (m.choose (a+h):ℚ)) := by
  rw [← density_count hl, mul_div_cancel_right₀ _ (by exact_mod_cast (Nat.choose_pos ha).ne')]
  apply le_trans (domination hh ha hl hd hf (shadow_up T) (shadow_favors hg) hw)
  apply le_of_eq
  exact sum_congr rfl fun o ho => by rw [shadow_test (by omega) hl ht o ho]

end CrossUniform.Orders
