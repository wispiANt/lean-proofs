module

public import YS.Host
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-! # Covers are large

Fix a cover `U` of the digraph. A vertex robustly starts a word if many retained arcs of the
first letter lead to vertices that robustly start the rest. Few vertices robustly start a closed
word, since each closed path outside `U` has its closing arc in `U`. After cleaning, the sets of
robustly started words form a pattern, and mixing with the density bound limits the retained
arcs. -/

namespace YusterSharp

open Finset
open scoped Classical

namespace Host

variable {n m K : ℕ} {w : Fin (n + 1) → ℕ} {ε : ℝ} {H : Host m w ε}

/-! ## Paths outside `U` -/

/-- Generator lists of the paths from `v` that spell `u` and avoid `U`. -/
noncomputable def paths (H : Host m w ε) (U : Finset (H.X × H.X)) :
    List (Fin (n + 1)) → H.X → Finset (List H.X)
  | [], _ => {[]}
  | t :: u, v => ((H.Gen t).filter fun g => (v, v + g) ∉ U).biUnion fun g =>
      (paths H U u (v + g)).image (List.cons g)

lemma mem_paths {U : Finset (H.X × H.X)} {u : List (Fin (n + 1))} : ∀ {v : H.X} {l : List H.X},
    l ∈ paths H U u v → H.Spells u l ∧
      ∀ i (hi : i < l.length), (v + (l.take i).sum, v + (l.take i).sum + l[i]) ∉ U := by
  induction u with
  | nil =>
    intro v l h
    rw [paths, mem_singleton] at h
    subst h
    exact ⟨.nil, fun i hi => absurd hi (by simp)⟩
  | cons t u ih =>
    intro v l h
    obtain ⟨g, hg, h⟩ := mem_biUnion.1 h
    obtain ⟨l, hl, rfl⟩ := mem_image.1 h
    obtain ⟨hg, hgU⟩ := mem_filter.1 hg
    obtain ⟨h1, h2⟩ := ih hl
    refine ⟨.cons hg h1, fun i hi => ?_⟩
    rcases i with _ | i
    · simpa using hgU
    · have := h2 i (by simpa using hi)
      simpa [add_assoc] using this

/-- A closed path outside a cover has its closing arc in the cover. -/
lemma closing_mem {U : Finset (H.X × H.X)} (hU : VCover (m + 1) (H.digraph K) U)
    {u : List (Fin (n + 1))} (hu : Closed m K u) {v : H.X} {l : List H.X} (hl : l ∈ paths H U u v) :
    (v + l.sum, v) ∈ U := by
  obtain ⟨hs, hr⟩ := mem_paths hl
  have hlen : l.length = m := hs.length_eq ▸ hu.1
  let x : Fin (m + 1) → H.X := fun i => v + (l.take i).sum
  have hinj : Function.Injective x := by
    have key : ∀ i j : ℕ, i < j → j ≤ m → (l.take i).sum ≠ (l.take j).sum := by
      intro i j hij hj h
      have h1 : (l.take j).sum = (l.take i).sum + ((l.take j).drop i).sum := by
        rw [← List.sum_append]
        congr 1
        conv_lhs => rw [← List.take_append_drop i (l.take j)]
        rw [List.take_take, min_eq_left hij.le]
      rw [h, left_eq_add] at h1
      refine sum_ne_zero (H := H) (l := (l.take j).drop i) (fun g hg => ?_) ?_ ?_ h1
      · exact hs.mem g (List.mem_of_mem_take (List.mem_of_mem_drop hg))
      · intro h2
        have := congrArg List.length h2
        simp only [List.length_drop, List.length_take, List.length_nil] at this
        omega
      · simp only [List.length_drop, List.length_take]
        nlinarith [Nat.sub_le (min j l.length) i, min_le_right j l.length]
    intro i j h
    have h : (l.take i).sum = (l.take j).sum := add_left_cancel h
    rcases lt_trichotomy i.val j.val with h1 | h1 | h1
    · exact absurd h (key _ _ h1 (by omega))
    · exact Fin.ext h1
    · exact absurd h.symm (key _ _ h1 (by omega))
  have hstep : ∀ i : Fin (m + 1), (hi : i.val < l.length) →
      x (finRotate (m + 1) i) = v + (l.take i).sum + l[i.val] := by
    intro i hi
    have h1 : (finRotate (m + 1) i).val = i.val + 1 := by
      rw [coe_finRotate_of_ne_last]
      intro h
      rw [h] at hi
      simp only [Fin.val_last] at hi
      omega
    simp only [x, h1]
    rw [List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton, add_assoc]
  have hlast : ∀ i : Fin (m + 1), ¬ i.val < l.length → x i = v + l.sum ∧
      x (finRotate (m + 1) i) = v := by
    intro i hi
    have h1 : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
    subst h1
    rw [finRotate_last]
    simp only [x, Fin.val_last, Fin.val_zero, List.take_zero, List.sum_nil, add_zero, and_true]
    rw [List.take_of_length_le hlen.le]
  have hcyc : VCycle (H.digraph K) x := by
    refine ⟨hinj, fun i => ?_⟩
    by_cases hi : i.val < l.length
    · refine Or.inl ?_
      rw [hstep i hi, add_sub_cancel_left]
      exact hs.mem _ (List.getElem_mem hi)
    · obtain ⟨h1, h2⟩ := hlast i hi
      exact Or.inr ⟨u, l, hu, hs, by rw [h1, h2]⟩
  obtain ⟨i, hi⟩ := hU x hcyc
  by_cases h : i.val < l.length
  · rw [hstep i h] at hi
    exact absurd hi (hr i h)
  · obtain ⟨h1, h2⟩ := hlast i h
    rwa [h1, h2] at hi

/-- Few closed paths of a given word avoid a cover. -/
lemma sum_paths_le {U : Finset (H.X × H.X)} (hU : VCover (m + 1) (H.digraph K) U)
    {u : List (Fin (n + 1))} (hu : Closed m K u) :
    ∑ v, (#(paths H U u v) : ℝ) ≤ #U * (ε * H.d ^ (m - 1)) := by
  have h1 : #(univ.sigma fun v => paths H U u v) = ∑ v, #(paths H U u v) := card_sigma _ _
  rw [← Nat.cast_sum, ← h1, card_eq_sum_card_fiberwise
    (f := fun z : (_ : H.X) × List H.X => (z.1 + z.2.sum, z.1)) (t := U)
    (fun z hz => closing_mem hU hu (mem_sigma.1 hz).2), Nat.cast_sum]
  refine (sum_le_card_nsmul U _ (ε * H.d ^ (m - 1)) fun e _ => ?_).trans_eq (nsmul_eq_mul _ _)
  have h2 : #((univ.sigma fun v => paths H U u v).filter
      fun z : (_ : H.X) × List H.X => (z.1 + z.2.sum, z.1) = e) ≤
      #((paths H U u e.2).filter fun l => l.sum = e.1 - e.2) := by
    refine card_le_card_of_injOn (fun z => z.2) ?_ ?_
    · rintro ⟨v, l⟩ hz
      obtain ⟨hz', rfl⟩ := mem_filter.1 hz
      have h3 := (mem_sigma.1 hz').2
      exact mem_filter.2 ⟨h3, by simp⟩
    · rintro ⟨v, l⟩ hz ⟨v', l'⟩ hz' h
      have h3 := (mem_filter.1 hz).2
      have h4 := (mem_filter.1 hz').2
      simp only at h
      subst h
      have : v = v' := congrArg Prod.snd (h3.trans h4.symm)
      rw [this]
  refine le_trans (by exact_mod_cast h2) (H.mult (e.1 - e.2) _ fun l hl => ?_)
  obtain ⟨hl, hs⟩ := mem_filter.1 hl
  have := (mem_paths hl).1
  exact ⟨this.length_eq ▸ hu.1, this.mem, hs⟩

/-! ## Robust words -/

/-- `v` robustly starts `u` at threshold `θ`. -/
def Rob (H : Host m w ε) (U : Finset (H.X × H.X)) (θ : ℝ) : List (Fin (n + 1)) → H.X → Prop
  | [], _ => True
  | t :: u, v => θ ≤ #((H.Gen t).filter fun g => (v, v + g) ∉ U ∧ Rob H U θ u (v + g))

lemma Rob.paths_ge {U : Finset (H.X × H.X)} {θ : ℝ} (hθ : 0 ≤ θ) {u : List (Fin (n + 1))} :
    ∀ {v : H.X}, Rob H U θ u v → θ ^ u.length ≤ #(paths H U u v) := by
  induction u with
  | nil => intro v _; simp [paths]
  | cons t u ih =>
    intro v h
    rw [paths, card_biUnion]
    · rw [Nat.cast_sum]
      have h1 : (H.Gen t).filter (fun g => (v, v + g) ∉ U ∧ Rob H U θ u (v + g)) ⊆
          (H.Gen t).filter (fun g => (v, v + g) ∉ U) :=
        monotone_filter_right _ fun _ _ h => h.1
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => Nat.cast_nonneg _)
      refine le_trans ?_ (card_nsmul_le_sum _ _ (θ ^ u.length) fun g hg => ?_)
      · rw [nsmul_eq_mul, List.length_cons, pow_succ']
        exact mul_le_mul_of_nonneg_right h (pow_nonneg hθ _)
      · rw [card_image_of_injective _ List.cons_injective]
        exact ih (mem_filter.1 hg).2.2
    · intro g _ g' _ hne
      refine disjoint_left.2 fun l hl hl' => hne ?_
      obtain ⟨a, _, rfl⟩ := mem_image.1 hl
      obtain ⟨b, _, h⟩ := mem_image.1 hl'
      exact (List.cons.inj h).1.symm

/-- All words of length at most `m`. -/
noncomputable def words (n m : ℕ) : Finset (List (Fin (n + 1))) := (List.finite_length_le (Fin (n + 1)) m).toFinset

lemma mem_words {u : List (Fin (n + 1))} : u ∈ words n m ↔ u.length ≤ m := by simp [words]

/-- States: sets of words that contain the empty word. -/
abbrev St (n m : ℕ) : Type := ↥((words n m).powerset.filter fun s => [] ∈ s)

/-- The pattern on the states. -/
def Rel (m K : ℕ) (t : Fin (n + 1)) (s s' : St n m) : Prop :=
  (∀ u ∈ s'.1, u.length < m → t :: u ∈ s.1) ∧ ∀ u ∈ s.1, ¬ Closed m K u

lemma rel_noClosed (hm : 1 ≤ m) : NoClosed m K (Rel (n := n) m K) := by
  have key : ∀ (u : List (Fin (n + 1))) (s s' : St n m), u.length ≤ m → Walk (Rel (n := n) m K) u s s' → u ∈ s.1 := by
    intro u
    induction u with
    | nil => exact fun s _ _ _ => (mem_filter.1 s.2).2
    | cons t u ih =>
      rintro s s' hl ⟨r, h1, h2⟩
      rw [List.length_cons] at hl
      exact h1.1 u (ih r s' (by omega) h2) (by omega)
  intro u s s' hu hw
  have h1 := key u s s' hu.1.le hw
  obtain ⟨t, u, rfl⟩ : ∃ t u', u = t :: u' := by
    cases u with
    | nil => exact absurd hu.1 (by simp; omega)
    | cons t u => exact ⟨t, u, rfl⟩
  obtain ⟨r, h2, _⟩ := hw
  exact h2.2 _ h1 hu

/-- Words robustly started by `v`. -/
noncomputable def state (H : Host m w ε) (U : Finset (H.X × H.X)) (θ : ℝ) (v : H.X) : St n m :=
  ⟨(words n m).filter fun u => Rob H U θ u v, mem_filter.2
    ⟨mem_powerset.2 (filter_subset _ _), mem_filter.2 ⟨mem_words.2 (by simp), trivial⟩⟩⟩

/-- Vertices that robustly start a closed word. -/
noncomputable def bad (K : ℕ) (H : Host m w ε) (U : Finset (H.X × H.X)) (θ : ℝ) : Finset H.X :=
  univ.filter fun v => ∃ u, Closed m K u ∧ Rob H U θ u v

lemma card_bad {U : Finset (H.X × H.X)} (hU : VCover (m + 1) (H.digraph K) U)
    {θ : ℝ} (hθ : 0 ≤ θ) (hε : 0 ≤ ε) :
    #(bad K H U θ) * θ ^ m ≤ #(words n m) * (#U * (ε * H.d ^ (m - 1))) := by
  have h1 : #(bad K H U θ) • θ ^ m ≤ ∑ v ∈ bad K H U θ, ∑ u ∈ (words n m).filter (Closed m K),
      (#(paths H U u v) : ℝ) := card_nsmul_le_sum _ _ _ fun v hv => by
    obtain ⟨u, hu, hr⟩ := (mem_filter.1 hv).2
    have h2 := hr.paths_ge hθ
    rw [hu.1] at h2
    exact h2.trans (single_le_sum (f := fun u => (#(paths H U u v) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (mem_filter.2 ⟨mem_words.2 hu.1.le, hu⟩))
  rw [nsmul_eq_mul] at h1
  refine h1.trans ?_
  have h0 : 0 ≤ #U * (ε * (H.d : ℝ) ^ (m - 1)) := by positivity
  calc _ ≤ ∑ v, ∑ u ∈ (words n m).filter (Closed m K), (#(paths H U u v) : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
          sum_nonneg fun _ _ => Nat.cast_nonneg _
    _ = ∑ u ∈ (words n m).filter (Closed m K), ∑ v, (#(paths H U u v) : ℝ) := sum_comm
    _ ≤ #((words n m).filter (Closed m K)) • (#U * (ε * (H.d : ℝ) ^ (m - 1))) :=
        sum_le_card_nsmul _ _ _ fun u hu => sum_paths_le hU (mem_filter.1 hu).2
    _ ≤ _ := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset _ _)) h0

/-! ## Retained arcs -/

/-- Retained arcs of type `t`, as pairs of a vertex and a generator. -/
noncomputable def ret (H : Host m w ε) (U : Finset (H.X × H.X)) (t : Fin (n + 1)) : Finset (H.X × H.X) :=
  (univ ×ˢ H.Gen t).filter fun z => (z.1, z.1 + z.2) ∉ U

lemma card_host_le (hm : 1 ≤ m) (U : Finset (H.X × H.X)) :
    Fintype.card H.X * H.d * ∑ t, w t ≤ #U + ∑ t, #(ret H U t) := by
  have h1 : ∀ t, Fintype.card H.X * (w t * H.d) =
      #((univ ×ˢ H.Gen t).filter fun z : H.X × H.X => (z.1, z.1 + z.2) ∈ U) + #(ret H U t) := by
    intro t
    rw [ret, card_filter_add_card_filter_not, card_product, card_univ, H.card_gen]
  have h2 : ∑ t, #((univ ×ˢ H.Gen t).filter fun z : H.X × H.X => (z.1, z.1 + z.2) ∈ U) ≤ #U := by
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun z => (z.2.1, z.2.1 + z.2.2)) ?_ ?_
    · rintro ⟨t, z⟩ hz
      exact (mem_filter.1 (mem_sigma.1 hz).2).2
    · rintro ⟨t, a, g⟩ hz ⟨t', a', g'⟩ hz' h
      have h3 := (mem_product.1 (mem_filter.1 (mem_sigma.1 hz).2).1).2
      have h4 := (mem_product.1 (mem_filter.1 (mem_sigma.1 hz').2).1).2
      simp only [Prod.mk.injEq] at h h3 h4
      obtain ⟨rfl, h⟩ := h
      obtain rfl := add_left_cancel h
      obtain rfl := gen_disjoint hm h3 h4
      rfl
  calc _ = ∑ t, Fintype.card H.X * (w t * H.d) := by
        rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
    _ = _ := by rw [sum_congr rfl fun t _ => h1 t, sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right h2 _

/-- Retained arcs that respect the pattern. -/
noncomputable def clean (K : ℕ) (H : Host m w ε) (U : Finset (H.X × H.X)) (θ : ℝ) (t : Fin (n + 1)) :
    Finset (H.X × H.X) :=
  (univ ×ˢ H.Gen t).filter fun z => Rel m K t (state H U θ z.1) (state H U θ (z.1 + z.2))

lemma card_ret_le {U : Finset (H.X × H.X)} {θ : ℝ} (hθ : 0 ≤ θ) (t : Fin (n + 1)) :
    (#(ret H U t) : ℝ) ≤ #(clean K H U θ t) + #(words n m) * (Fintype.card H.X * θ) +
      #(bad K H U θ) * (w t * H.d) := by
  let D : List (Fin (n + 1)) → Finset (H.X × H.X) := fun u =>
    (ret H U t).filter fun z => Rob H U θ u (z.1 + z.2) ∧ ¬ Rob H U θ (t :: u) z.1
  have hsub : ret H U t ⊆ clean K H U θ t ∪ (words n m).biUnion D ∪ bad K H U θ ×ˢ H.Gen t := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    by_cases hb : z.1 ∈ bad K H U θ
    · exact mem_union_right _ (mem_product.2 ⟨hb, (mem_product.1 hz1).2⟩)
    refine mem_union_left _ ?_
    by_cases hD : z ∈ (words n m).biUnion D
    · exact mem_union_right _ hD
    refine mem_union_left _ (mem_filter.2 ⟨hz1, fun u hu hl => ?_, fun u hu hc => ?_⟩)
    · obtain ⟨h1, h2⟩ := mem_filter.1 hu
      refine mem_filter.2 ⟨mem_words.2 (by rw [List.length_cons]; omega), ?_⟩
      by_contra h3
      exact hD (mem_biUnion.2 ⟨u, h1, mem_filter.2 ⟨hz, h2, h3⟩⟩)
    · exact hb (mem_filter.2 ⟨mem_univ _, u, hc, (mem_filter.1 hu).2⟩)
  have hDc : ∀ u, (#(D u) : ℝ) ≤ Fintype.card H.X * θ := by
    intro u
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := (univ : Finset H.X))
      (fun _ _ => mem_univ _), Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ θ fun v _ => ?_).trans_eq (by rw [nsmul_eq_mul, card_univ])
    by_cases hv : Rob H U θ (t :: u) v
    · have : (D u).filter (fun z => z.1 = v) = ∅ := by
        refine filter_eq_empty_iff.2 fun z hz h => ?_
        exact (mem_filter.1 hz).2.2 (h ▸ hv)
      rw [this]; simpa using hθ
    · rw [Rob, not_le] at hv
      refine le_trans ?_ hv.le
      have : #((D u).filter fun z => z.1 = v) ≤
          #((H.Gen t).filter fun g => (v, v + g) ∉ U ∧ Rob H U θ u (v + g)) := by
        refine card_le_card_of_injOn Prod.snd ?_ ?_
        · rintro ⟨a, g⟩ hz
          have h1 := mem_filter.1 hz
          have h2 := mem_filter.1 h1.1
          have h3 := mem_filter.1 h2.1
          obtain rfl : a = v := h1.2
          exact mem_filter.2 ⟨(mem_product.1 h3.1).2, h3.2, h2.2.1⟩
        · intro z hz z' hz' h
          exact Prod.ext ((mem_filter.1 hz).2.trans (mem_filter.1 hz').2.symm) h
      exact_mod_cast this
  have h1 : #(ret H U t) ≤ #(clean K H U θ t) + ∑ u ∈ words n m, #(D u) + #(bad K H U θ) * (w t * H.d) := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    rw [card_product, H.card_gen]
    exact Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)) _
  have h2 : (∑ u ∈ words n m, (#(D u) : ℝ)) ≤ #(words n m) * (Fintype.card H.X * θ) :=
    (sum_le_card_nsmul _ _ _ fun u _ => hDc u).trans_eq (nsmul_eq_mul _ _)
  have h3 : (#(ret H U t) : ℝ) ≤ #(clean K H U θ t) + ∑ u ∈ words n m, (#(D u) : ℝ) +
      #(bad K H U θ) * (w t * H.d) := by exact_mod_cast h1
  linarith

/-- Fraction of the vertices in a state. -/
noncomputable def prob (H : Host m w ε) (U : Finset (H.X × H.X)) (θ : ℝ) (s : St n m) : ℝ :=
  #(univ.filter fun v => state H U θ v = s) / Fintype.card H.X

lemma card_clean_le (hε : 0 ≤ ε) (U : Finset (H.X × H.X)) (θ : ℝ) (t : Fin (n + 1)) :
    (#(clean K H U θ t) : ℝ) ≤ Fintype.card H.X * H.d * (w t * dens (Rel m K t) (prob H U θ)) +
      Fintype.card (St n m) ^ 2 * (ε * Fintype.card H.X * H.d) := by
  have hn : (0 : ℝ) < Fintype.card H.X := by exact_mod_cast Fintype.card_pos
  let P : St n m → Finset H.X := fun s => univ.filter fun v => state H U θ v = s
  have h1 : #(clean K H U θ t) = ∑ e : St n m × St n m, #((clean K H U θ t).filter
      fun z => (state H U θ z.1, state H U θ (z.1 + z.2)) = e) :=
    card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  have h2 : ∀ s s', (#((clean K H U θ t).filter
      fun z => (state H U θ z.1, state H U θ (z.1 + z.2)) = (s, s')) : ℝ) ≤
      Fintype.card H.X * H.d * w t * (ind (Rel m K t s s') * (prob H U θ s * prob H U θ s')) +
        ε * Fintype.card H.X * H.d := by
    intro s s'
    by_cases hR : Rel m K t s s'
    · have h3 : #((clean K H U θ t).filter
          fun z => (state H U θ z.1, state H U θ (z.1 + z.2)) = (s, s')) ≤
          #((P s ×ˢ H.Gen t).filter fun z => z.1 + z.2 ∈ P s') := by
        refine card_le_card fun z hz => ?_
        obtain ⟨hz, h⟩ := mem_filter.1 hz
        obtain ⟨hz, _⟩ := mem_filter.1 hz
        obtain ⟨h4, h5⟩ := Prod.mk.inj h
        exact mem_filter.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h4⟩, (mem_product.1 hz).2⟩,
          mem_filter.2 ⟨mem_univ _, h5⟩⟩
      refine le_trans (by exact_mod_cast h3) ((H.mixing t (P s) (P s')).trans_eq ?_)
      rw [ind_of hR, prob, prob]
      simp only [P]
      field_simp
    · have h3 : (clean K H U θ t).filter
          (fun z => (state H U θ z.1, state H U θ (z.1 + z.2)) = (s, s')) = ∅ := by
        refine filter_eq_empty_iff.2 fun z hz h => hR ?_
        obtain ⟨h4, h5⟩ := Prod.mk.inj h
        exact h4 ▸ h5 ▸ (mem_filter.1 hz).2
      rw [h3, ind_not hR]
      simp only [card_empty, Nat.cast_zero, zero_mul, mul_zero, zero_add]
      positivity
  rw [h1, Nat.cast_sum, Fintype.sum_prod_type]
  refine (sum_le_sum fun s _ => sum_le_sum fun s' _ => h2 s s').trans_eq ?_
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, dens]
  ring

lemma prob_sum (U : Finset (H.X × H.X)) (θ : ℝ) : ∑ s, prob H U θ s = 1 := by
  have hn : (Fintype.card H.X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [prob]
  rw [← sum_div, div_eq_one_iff_eq hn, ← Nat.cast_sum, ← card_univ,
    ← card_eq_sum_card_fiberwise fun _ _ => mem_univ _]

/-- The covering bound, with explicit error terms. `B` bounds the weighted density of the pattern of
robust words. -/
theorem cover_bound (hm : 1 ≤ m) {B : ℝ} (hB : ∀ p : St n m → ℝ, (∀ s, 0 ≤ p s) → ∑ s, p s = 1 →
      ∑ t, (w t : ℝ) * dens (Rel m K t) p ≤ B) (U : Finset (H.X × H.X))
    {θ : ℝ} (hθ : 0 ≤ θ) (hε : 0 ≤ ε) :
    (Fintype.card H.X : ℝ) * H.d * ((∑ t, (w t : ℝ)) - B) ≤
      #U + (n + 1) * (#(words n m) * (Fintype.card H.X * θ)) +
        #(bad K H U θ) * ((∑ t, (w t : ℝ)) * H.d) +
        (n + 1) * (Fintype.card (St n m) ^ 2 * (ε * Fintype.card H.X * H.d)) := by
  have h1 : (Fintype.card H.X : ℝ) * H.d * ∑ t, (w t : ℝ) ≤ #U + ∑ t, (#(ret H U t) : ℝ) := by
    exact_mod_cast card_host_le (by omega) U
  have h2 := hB (prob H U θ) (fun s => by unfold prob; positivity) (prob_sum U θ)
  have h3 := sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin (n + 1)))) =>
    (card_ret_le (K := K) (H := H) (U := U) hθ t).trans
      (add_le_add_left (add_le_add_left (card_clean_le hε U θ t) _) _)
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h3
  have h4 : (0 : ℝ) ≤ Fintype.card H.X * H.d := by positivity
  have h5 := mul_le_mul_of_nonneg_left h2 h4
  push_cast at h3
  linarith

end Host

end YusterSharp
