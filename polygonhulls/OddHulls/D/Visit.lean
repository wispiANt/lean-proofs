module

public import OddHulls.D.Sound

/-! Soundness of the search, second part: the to-do list is complete. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.D
open MeasureTheory Real Set
open Search
open scoped Pointwise

/-- Every nonempty part of `X` that is closed under neighbours is all of `X`. -/
def Conn (X : Finset Cell) : Prop :=
  ∀ S : Finset Cell, S ⊆ X → S.Nonempty → (∀ c ∈ S, ∀ i, nb c i ∈ X → nb c i ∈ S) → S = X

/-! ### Growing one cell at a time -/

theorem grow {X : Finset Cell} (hX : Conn X) (h : ℤ) {K : List Cell} (hK : ∀ c ∈ K, c ∈ X) (hn : K ≠ []) (hd : K.Nodup)
    {j : ℕ} (hj : K.length + j = X.card) : Grow h (pts h K) j (pt h '' (X : Set Cell)) := by
  have hc : K.toFinset.card = K.length := List.toFinset_card_of_nodup hd
  have key : ∀ i ≤ j, ∃ S : Finset Cell, K.toFinset ⊆ S ∧ S ⊆ X ∧ S.card = K.length + i ∧
      Grow h (pts h K) i (pt h '' (S : Set Cell)) := by
    intro i
    induction i with
    | zero =>
      refine fun _ => ⟨K.toFinset, le_rfl, fun c hc => hK c (List.mem_toFinset.1 hc), hc, ?_⟩
      have : (K.toFinset : Set Cell) = {c | c ∈ K} := by ext; simp
      rw [this]; exact .start
    | succ i ih =>
      intro hi
      obtain ⟨S, h1, h2, h3, h4⟩ := ih (by omega)
      have hne : S ≠ X := by rintro rfl; omega
      have hS : S.Nonempty := by
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil K hn
        exact ⟨c, h1 (List.mem_toFinset.2 hc)⟩
      have : ∃ c ∈ S, ∃ i, nb c i ∈ X ∧ nb c i ∉ S := by
        by_contra hcon
        push Not at hcon
        exact hne (hX S h2 hS hcon)
      obtain ⟨c, hc, b, hb, hb'⟩ := this
      refine ⟨insert (nb c b) S, h1.trans (Finset.subset_insert _ _), Finset.insert_subset hb h2, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hb', h3]; rfl
      · rw [Finset.coe_insert, image_insert_eq, pt_nb]
        exact h4.add _ ⟨c, hc, rfl⟩
  obtain ⟨S, -, h2, h3, h4⟩ := key j le_rfl
  rwa [Finset.eq_of_subset_of_card_le h2 (by omega)] at h4

/-- If the bound holds for `K`, it holds for the shape. -/
theorem shape_le_big (h : ℤ) (X : Finset Cell) : 2 * volume.real (shape h (X : Set Cell)) ≤ big h (pt h '' (X : Set Cell)) := by
  have c1 := (X.finite_toSet.image (pt h)).isCompact_convexHull ℝ
  have := measureReal_mono (μ := volume) (shape_deca h X) (c1.add (deca_basic h).1).measure_lt_top.ne
  unfold big; linarith

/-! ### Fresh neighbours -/

/-- The test in `fresh`. -/
def skip (thin : Bool) (K seen : List Cell) (c : Cell) (i : Fin 5) : Bool :=
  Search.mem (code (nb c i)) (seen.map code) ||
    (thin && (Search.mem (code (nb c (i - 1))) (K.map code) || Search.mem (code (nb c (i + 1))) (K.map code)))

def freshC (thin : Bool) (K seen : List Cell) (c : Cell) : List Cell :=
  ((List.finRange 5).filter fun i => !skip thin K seen c i).map (nb c)

theorem fresh_code (thin : Bool) (K seen : List Cell) {c : Cell} (hc : Small 30 c) :
    fresh thin (K.map code) (seen.map code) (code c) = (freshC thin K seen c).map code := by
  have e : ∀ (b : Bool) (x : ℕ) (l : List ℕ), cond b l (x :: l) = (if b then [] else [x]) ++ l := by intro b x l; cases b <;> rfl
  have s : ∀ i : Fin 5, skip thin K seen c i = cond (Search.mem (code (nb c i)) (seen.map code)) true
      (cond thin (cond (Search.mem (code (nb c (i - 1))) (K.map code)) true (Search.mem (code (nb c (i + 1))) (K.map code))) false) := by
    intro i; unfold skip
    cases Search.mem (code (nb c i)) (seen.map code) <;> cases thin <;> cases Search.mem (code (nb c (i - 1))) (K.map code) <;> rfl
  have s0 := s 0; have s1 := s 1; have s2 := s 2; have s3 := s 3; have s4 := s 4
  rw [fresh, nbr_code hc]
  simp only [force_eq]
  rw [show ((0 : Fin 5) - 1) = 4 by rfl, show ((0 : Fin 5) + 1) = 1 by rfl] at s0
  rw [show ((1 : Fin 5) - 1) = 0 by rfl, show ((1 : Fin 5) + 1) = 2 by rfl] at s1
  rw [show ((2 : Fin 5) - 1) = 1 by rfl, show ((2 : Fin 5) + 1) = 3 by rfl] at s2
  rw [show ((3 : Fin 5) - 1) = 2 by rfl, show ((3 : Fin 5) + 1) = 4 by rfl] at s3
  rw [show ((4 : Fin 5) - 1) = 3 by rfl, show ((4 : Fin 5) + 1) = 0 by rfl] at s4
  rw [← s0, ← s1, ← s2, ← s3, ← s4, freshC, show List.finRange 5 = [0, 1, 2, 3, 4] by rfl]
  simp only [List.filter_cons, List.filter_nil]
  cases skip thin K seen c 0 <;> cases skip thin K seen c 1 <;> cases skip thin K seen c 2 <;>
    cases skip thin K seen c 3 <;> cases skip thin K seen c 4 <;> rfl

theorem fresh_nodup (thin : Bool) (K seen : List Cell) (c : Cell) : (freshC thin K seen c).Nodup :=
  ((List.nodup_finRange 5).filter _).map (nb_inj c)

theorem mem_fresh {thin : Bool} {K seen : List Cell} {c x : Cell} :
    x ∈ freshC thin K seen c ↔ ∃ i, skip thin K seen c i = false ∧ nb c i = x := by
  simp [freshC]

/-! ### The search -/

/-- No two neighbours of a cell are next to each other in the cyclic order. -/
def Thin (X : Finset Cell) : Prop := ∀ c ∈ X, ∀ i, nb c i ∈ X → nb c (i + 1) ∉ X

theorem visit_cons (thin : Bool) (T j a : ℕ) (K H rest seen : List ℕ) : visit thin T (j + 1) K H (a :: rest) seen =
    cond (app (Search.insert a H) [] fun H => cond (ok T j (a :: K) H) true
      (app (fresh thin (a :: K) seen a) [] fun new => app rest new fun todo => app new seen fun seen =>
        visit thin T j (a :: K) H todo seen)) (visit thin T (j + 1) K H rest seen) false := rfl

theorem visit_sound {thin : Bool} {T : ℕ × ℕ} (hT : T.2 ≤ 1000) {X : Finset Cell} (hX : Conn X) (ht : thin = true → Thin X)
    (h : ℤ) : ∀ (j : ℕ) (K H todo seen : List Cell),
    visit thin (L T.1 T.2) j (K.map code) (H.map code) (todo.map code) (seen.map code) = true → j ≤ 14 →
    (∀ c ∈ K, Small (20 - j) c) → (∀ c ∈ H, Small 31 c) → (∀ c ∈ seen, Small (20 - j) c) →
    K ≠ [] → K.Nodup → K.length + j = X.card → (∀ c ∈ K, c ∈ X) → todo.Nodup → (∀ c ∈ todo, c ∉ K ∧ c ∈ seen) →
    (∀ c ∈ K, c ∈ seen) → (∀ c ∈ X, c ∈ seen → c ∈ K ∨ c ∈ todo) → (∀ c ∈ K, ∀ i, nb c i ∈ X → nb c i ∈ seen) →
    2 * volume.real (shape h (X : Set Cell)) ≤ val T := by
  intro j
  induction j with
  | zero =>
    intro K H todo seen S _ hK _ _ _ hd hj hKX _ _ _ _ _
    have e : K.toFinset = X := Finset.eq_of_subset_of_card_le (fun c hc => hKX c (List.mem_toFinset.1 hc))
      (by rw [List.toFinset_card_of_nodup hd]; omega)
    have : (X : Set Cell) = {c | c ∈ K} := by rw [← e]; ext; simp
    rw [this]
    exact full_sound hT (fun c hc => (hK c hc).mono (by norm_num)) h S
  | succ j ih =>
    intro K H todo
    induction todo with
    | nil =>
      intro seen _ _ _ _ _ hn hd hj hKX _ _ _ h1 h2
      -- nothing is open, so `K` is closed under neighbours and the count is wrong
      have e : K.toFinset = X := by
        refine hX _ (fun c hc => hKX c (List.mem_toFinset.1 hc)) ?_ fun c hc i hi => ?_
        · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil K hn
          exact ⟨c, List.mem_toFinset.2 hc⟩
        · have := h1 _ hi (h2 c (List.mem_toFinset.1 hc) i hi)
          simpa using this
      have := List.toFinset_card_of_nodup hd
      rw [e] at this; omega
    | cons a rest ihr =>
      intro seen S hj14 hK hH hs hn hd hj hKX hdt htK hKs h1 h2
      rw [List.map_cons, visit_cons] at S
      simp only [Bool.cond_false_right, Bool.and_eq_true] at S
      obtain ⟨S1, S2⟩ := S
      rw [List.nodup_cons] at hdt
      by_cases ha : a ∈ X
      · have hsa := hs a (htK a (by simp)).2
        have h30 : (20 : ℤ) - (j + 1 : ℕ) ≤ 30 := by omega
        have hK2 : ∀ c ∈ a :: K, Small (20 - (j + 1 : ℕ)) c := by
          intro c hc; rcases List.mem_cons.1 hc with rfl | hc
          exacts [hsa, hK c hc]
        have hd2 : (a :: K).Nodup := List.nodup_cons.2 ⟨(htK a (by simp)).1, hd⟩
        have hX2 : ∀ c ∈ a :: K, c ∈ X := by
          intro c hc; rcases List.mem_cons.1 hc with rfl | hc
          exacts [ha, hKX c hc]
        have hl : (a :: K).length + j = X.card := by rw [List.length_cons]; omega
        have hs31 : ∀ c ∈ seen, Small 31 c := fun c hc => (hs c hc).mono (by omega)
        rw [app_eq, List.append_nil] at S1
        obtain ⟨H', hH', eH⟩ := insert_codes (hsa.mono (by omega)) hH
        rw [← eH] at S1
        change cond (ok _ j ((a :: K).map code) (H'.map code)) true (app (fresh thin ((a :: K).map code) _ _) [] _) = true at S1
        cases ho : ok (L T.1 T.2) j ((a :: K).map code) (H'.map code)
        · rw [ho, fresh_code thin _ _ (hsa.mono h30)] at S1
          simp only [Bool.cond_false, app_eq, List.append_nil, ← List.map_append, ← List.map_cons] at S1
          have hsk : ∀ i, skip thin (a :: K) seen a i = true → nb a i ∈ X → nb a i ∈ seen := by
            intro i hi hiX
            simp only [skip, Bool.or_eq_true, Bool.and_eq_true] at hi
            have sm : ∀ i, Small 31 (nb a i) := fun i => (nb_small hsa i).mono (by omega)
            have hK31 : ∀ c ∈ a :: K, Small 31 c := fun c hc => (hK2 c hc).mono (by omega)
            rw [mem_codes hs31 (sm _), mem_codes hK31 (sm _), mem_codes hK31 (sm _)] at hi
            rcases hi with hi | ⟨hth, hi | hi⟩
            · exact hi
            · have := ht hth a ha (i - 1) (hX2 _ hi)
              rw [sub_add_cancel] at this; exact absurd hiX this
            · exact absurd (hX2 _ hi) (ht hth a ha i hiX)
          have hnew : ∀ x ∈ freshC thin (a :: K) seen a, x ∉ seen := by
            intro x hx hxs
            obtain ⟨i, hi, rfl⟩ := mem_fresh.1 hx
            simp only [skip, Bool.or_eq_false_iff] at hi
            have := (mem_codes hs31 (hs31 _ hxs)).2 hxs
            rw [hi.1] at this; exact absurd this (by simp)
          have hKs2 : ∀ c ∈ a :: K, c ∈ seen := by
            intro c hc; rcases List.mem_cons.1 hc with rfl | hc
            exacts [(htK c (by simp)).2, hKs c hc]
          refine ih (a :: K) H' _ _ S1 (by omega) (fun c hc => (hK2 c hc).mono (by push_cast; omega)) hH' ?_ (by simp) hd2 hl hX2 ?_ ?_ ?_ ?_ ?_
          · intro c hc
            rcases List.mem_append.1 hc with hc | hc
            · obtain ⟨i, -, rfl⟩ := mem_fresh.1 hc
              exact (nb_small hsa i).mono (by push_cast; omega)
            · exact (hs c hc).mono (by push_cast; omega)
          · refine List.nodup_append.2 ⟨hdt.2, fresh_nodup .., fun x hx y hy e => hnew y hy (e ▸ (htK x (by simp [hx])).2)⟩
          · intro c hc
            rcases List.mem_append.1 hc with hr | hc
            · have := htK c (by simp [hr])
              refine ⟨fun h => ?_, by simp [this.2]⟩
              rcases List.mem_cons.1 h with e | h
              exacts [hdt.1 (e ▸ hr), this.1 h]
            · exact ⟨fun h => hnew c hc (hKs2 c h), by simp [hc]⟩
          · exact fun c hc => List.mem_append.2 (.inr (hKs2 c hc))
          · intro c hc hcs
            rcases List.mem_append.1 hcs with hcs | hcs
            · exact .inr (by simp [hcs])
            · rcases h1 c hc hcs with h | h
              · exact .inl (by simp [h])
              · rcases List.mem_cons.1 h with rfl | h
                · exact .inl (by simp)
                · exact .inr (by simp [h])
          · intro c hc i hi
            rcases List.mem_cons.1 hc with rfl | hc
            · by_cases hk : skip thin (c :: K) seen c i = true
              · exact List.mem_append.2 (.inr (hsk i hk hi))
              · exact List.mem_append.2 (.inl (mem_fresh.2 ⟨i, by simpa using hk, rfl⟩))
            · exact List.mem_append.2 (.inr (h2 c hc i hi))
        · exact (shape_le_big h X).trans (ok_sound hT (by omega) (fun c hc => (hK2 c hc).mono (by omega)) hH' (by simp) ho
            (grow hX h hX2 (by simp) hd2 hl))
      · refine ihr seen S2 hj14 hK hH hs hn hd hj hKX hdt.2 (fun c hc => htK c (by simp [hc])) hKs (fun c hc hcs => ?_) h2
        rcases h1 c hc hcs with h | h
        · exact .inl h
        · rcases List.mem_cons.1 h with rfl | h
          exacts [absurd hc ha, .inr h]

end OddHulls.D
