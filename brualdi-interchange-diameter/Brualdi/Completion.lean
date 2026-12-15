module

public import Brualdi.Basic

@[expose] public section

namespace BipartiteFeedback

variable {V : Type*} {A : V → V → Prop} {L : V → V → ℝ}

/-- A repeat before the final vertex gives a strictly shorter closed subwalk. -/
theorem closed_walk_bound (hloop : ∀ u, ¬ A u u)
    (hL : ∀ u v, A u v → 0 ≤ L u v)
    (hcycle : ∀ (n : ℕ) (v : ℕ → V),
      2 ≤ n → v n = v 0 → Set.InjOn v (Set.Iio n) →
      (∀ k < n, A (v k) (v (k + 1))) →
      1 ≤ ∑ k ∈ Finset.range n, L (v k) (v (k + 1)))
    (n : ℕ) (v : ℕ → V) (hn : 0 < n) (hclose : v n = v 0)
    (ha : ∀ k < n, A (v k) (v (k + 1))) :
    1 ≤ ∑ k ∈ Finset.range n, L (v k) (v (k + 1)) := by
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hinj : Set.InjOn v (Set.Iio n)
    · have hn2 : 2 ≤ n := by
        by_contra! h
        have he : n = 1 := by omega
        subst n
        have ha₀ : A (v 0) (v 1) := ha 0 hn
        rw [hclose] at ha₀
        exact hloop (v 0) ha₀
      exact hcycle n v hn2 hclose hinj ha
    obtain ⟨i, j, hij, hj, he⟩ : ∃ i j, i < j ∧ j < n ∧ v i = v j := by
      unfold Set.InjOn at hinj
      push Not at hinj
      obtain ⟨a, ha', b, hb', he, hn'⟩ := hinj
      rcases lt_or_gt_of_ne hn' with hab | hba
      · exact ⟨a, b, hab, hb', he⟩
      · exact ⟨b, a, hba, ha', he.symm⟩
    let f := fun k => L (v k) (v (k + 1))
    have hf (k : ℕ) (hk : k < n) : 0 ≤ f k := hL _ _ (ha k hk)
    have hsub := ih (j - i) (by omega) (fun k => v (i + k)) (by omega)
      (by simpa only [Nat.add_sub_of_le hij.le, Nat.add_zero] using he.symm)
      (by
        intro k hk
        simpa only [Nat.add_assoc] using ha (i + k) (by omega))
    calc
      1 ≤ ∑ k ∈ Finset.range (j - i), f (i + k) := by
        simpa only [f, Nat.add_assoc] using hsub
      _ ≤ (∑ k ∈ Finset.range i, f k) + ∑ k ∈ Finset.range (j - i), f (i + k) :=
        le_add_of_nonneg_left (Finset.sum_nonneg fun k hk =>
          hf k (lt_trans (Finset.mem_range.mp hk) (hij.trans hj)))
      _ = ∑ k ∈ Finset.range j, f k := by
        rw [← Finset.sum_range_add, Nat.add_sub_of_le hij.le]
      _ ≤ ∑ k ∈ Finset.range n, f k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj.le)
          (fun k hk _ => hf k (Finset.mem_range.mp hk))

/-- Only positive-length walks enter the infimum, even on the diagonal. -/
def walkCosts (A : V → V → Prop) (L : V → V → ℝ) (u v : V) : Set ℝ :=
  {a | ∃ (n : ℕ) (f : ℕ → V), 0 < n ∧ f 0 = u ∧ f n = v ∧
    (∀ k < n, A (f k) (f (k + 1))) ∧
    (∑ k ∈ Finset.range n, L (f k) (f (k + 1))) = a}

theorem walkCosts_add {u v w : V} {a b : ℝ}
    (ha : a ∈ walkCosts A L u v) (hb : b ∈ walkCosts A L v w) :
    a + b ∈ walkCosts A L u w := by
  obtain ⟨n, f, hn, hf0, hfn, hf, rfl⟩ := ha
  obtain ⟨m, g, hm, hg0, hgm, hg, rfl⟩ := hb
  let h := fun k => if k < n then f k else g (k - n)
  have h₁ (k : ℕ) (hk : k ≤ n) : h k = f k := by
    rcases hk.eq_or_lt with rfl | hlt
    · simp [h, hg0, hfn]
    · simp [h, hlt]
  have h₂ (k : ℕ) : h (n + k) = g k := by simp [h]
  refine ⟨n + m, h, by omega, (h₁ 0 hn.le).trans hf0, (h₂ m).trans hgm, ?_, ?_⟩
  · intro k hk
    by_cases hkn : k < n
    · rw [h₁ k hkn.le, h₁ (k+1) hkn]
      exact hf k hkn
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hkn)
      rw [h₂, Nat.add_assoc, h₂]
      exact hg j (by omega)
  · rw [Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      have hkn := Finset.mem_range.mp hk
      rw [h₁ k hkn.le, h₁ (k+1) hkn]
    · apply Finset.sum_congr rfl
      intro k _
      rw [h₂, Nat.add_assoc, h₂]

/-- The infimum is capped at one by including one even for unreachable pairs. -/
theorem walk_distance (hloop : ∀ u, ¬ A u u)
    (hL : ∀ u v, A u v → 0 ≤ L u v)
    (hcycle : ∀ (n : ℕ) (v : ℕ → V),
      2 ≤ n → v n = v 0 → Set.InjOn v (Set.Iio n) →
      (∀ k < n, A (v k) (v (k + 1))) →
      1 ≤ ∑ k ∈ Finset.range n, L (v k) (v (k + 1))) :
    ∃ d : V → V → ℝ, (∀ u v, 0 ≤ d u v) ∧ (∀ u, d u u = 1) ∧
      (∀ u v w, d u w ≤ d u v + d v w) ∧ (∀ u v, A u v → d u v ≤ L u v) := by
  let S := fun u v => insert (1 : ℝ) (walkCosts A L u v)
  let d := fun u v => sInf (S u v)
  have hone (u v : V) : (1 : ℝ) ∈ S u v := Set.mem_insert _ _
  have hnonneg (u v : V) : (0 : ℝ) ∈ lowerBounds (S u v) := by
    intro a ha
    rcases ha with rfl | ⟨n, f, _, _, _, hf, rfl⟩
    · exact zero_le_one
    · exact Finset.sum_nonneg fun k hk => hL _ _ (hf k (Finset.mem_range.mp hk))
  have hle (u v : V) (a : ℝ) (ha : a ∈ S u v) : d u v ≤ a :=
    csInf_le ⟨0, hnonneg u v⟩ ha
  have hge (u v : V) (a : ℝ) (ha : ∀ b ∈ S u v, a ≤ b) : a ≤ d u v :=
    le_csInf ⟨1, hone u v⟩ ha
  have hd (u v : V) : 0 ≤ d u v :=
    hge u v 0 (fun _ ha => hnonneg u v ha)
  refine ⟨d, hd, ?_, ?_, ?_⟩
  · intro u
    refine le_antisymm (hle u u 1 (hone u u)) (hge u u 1 ?_)
    intro a ha
    rcases ha with rfl | ⟨n, f, hn, hf0, hfn, hf, rfl⟩
    · exact le_rfl
    · exact closed_walk_bound hloop hL hcycle n f hn (hfn.trans hf0.symm) hf
  · intro u v w
    have hone' := hle u w 1 (hone u w)
    apply sub_le_iff_le_add.mp
    apply hge
    intro a ha
    rcases ha with rfl | ha
    · linarith only [hone', hd v w]
    apply sub_le_comm.mp
    apply hge
    intro b hb
    rcases hb with rfl | hb
    · linarith only [hone', hnonneg u v (Set.mem_insert_of_mem 1 ha)]
    · exact sub_le_iff_le_add'.mpr
        (hle u w _ (Set.mem_insert_of_mem 1 (walkCosts_add ha hb)))
  · intro u v huv
    apply hle
    apply Set.mem_insert_of_mem
    refine ⟨1, (fun k => if k = 0 then u else v), Nat.one_pos, rfl, rfl, ?_, ?_⟩
    · intro k hk
      obtain rfl : k = 0 := by omega
      exact huv
    · simp

/-- Complete the arc lengths to complementary directed distances. The diagonal
of the completed function is one half, as required by the slack count. -/
theorem complete_lengths (hloop : ∀ u, ¬ A u u)
    (hL : ∀ u v, A u v → 0 ≤ L u v)
    (hcycle : ∀ (n : ℕ) (v : ℕ → V),
      2 ≤ n → v n = v 0 → Set.InjOn v (Set.Iio n) →
      (∀ k < n, A (v k) (v (k + 1))) →
      1 ≤ ∑ k ∈ Finset.range n, L (v k) (v (k + 1))) :
    ∃ p : V → V → ℝ, (∀ u v, 0 ≤ p u v ∧ p u v ≤ 1) ∧
      (∀ u v, p u v + p v u = 1) ∧ (∀ u v w, p u w ≤ p u v + p v w) ∧
      (∀ u v, A u v → p u v ≤ L u v) := by
  obtain ⟨d, hd, hdiag, htri, harc⟩ := walk_distance hloop hL hcycle
  let t := fun u v => min (1 / 2 : ℝ) (d u v)
  let p := fun u v => 1 / 2 + t u v - t v u
  have ht₀ (u v : V) : 0 ≤ t u v := le_min (by norm_num) (hd u v)
  have ht₁ (u v : V) : t u v ≤ 1 / 2 := min_le_left _ _
  have htd (u v : V) : t u v ≤ d u v := min_le_right _ _
  have hteq (u v : V) (h : t u v < 1 / 2) : t u v = d u v := by
    apply min_eq_right
    by_contra! hlt
    exact h.not_ge (le_min le_rfl hlt.le)
  have htt (u v w : V) : t u w ≤ t u v + t v w := by
    by_cases huv : t u v < 1 / 2
    · by_cases hvw : t v w < 1 / 2
      · rw [hteq u v huv, hteq v w hvw]
        exact (htd u w).trans (htri u v w)
      · linarith only [ht₁ u w, ht₀ u v, hvw]
    · linarith only [ht₁ u w, ht₀ v w, huv]
  have hpair (u v : V) : p u v + p v u = 1 := by unfold p; ring
  have hcyc (u v w : V) : 1 / 2 + t u v ≤ p u v + p v w + p w u := by
    unfold p
    linarith only [htt v w u, ht₁ w v, ht₁ u w]
  refine ⟨p, ?_, hpair, ?_, ?_⟩
  · intro u v
    unfold p
    constructor
    · linarith only [ht₀ u v, ht₁ v u]
    · linarith only [ht₁ u v, ht₀ v u]
  · intro u v w
    by_contra! h
    have hlt : p u v + p v w + p w u < 1 := by linarith only [h, hpair u w]
    have h₁ := hteq u v (by linarith only [hlt, hcyc u v w])
    have h₂ := hteq v w (by linarith only [hlt, hcyc v w u])
    have h₃ := hteq w u (by linarith only [hlt, hcyc w u v])
    unfold p at hlt
    linarith only [hlt, h₁, h₂, h₃, ht₁ v u, ht₁ w v, ht₁ u w,
      hdiag u, htri u v w, htri u w u]
  · intro u v huv
    apply le_trans _ (harc u v huv)
    unfold p
    by_cases h : t v u < 1 / 2
    · linarith only [hteq v u h, ht₁ u v, hdiag u, htri u v u]
    · linarith only [h, htd u v]

end BipartiteFeedback
