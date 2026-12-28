module

public import FixedProof.Corner.MainFin
public import FixedProof.Corner.CubeUndo
public import FixedProof.Corner.CubeRec

@[expose] public section

/-! Theorem 1′ in omission form, on `Fin n`. -/
set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT LargeK
variable {r n t d : ℕ}

/-- shifted families give rows -/
theorem rows_vals_all {G : Fin r → Family n} (ht : t ≤ n) (hE : ∀ i, ∀ S ∈ G i, S.card = d) (hR : ∀ i, Right (G i))
    (hu : UnionBound (n - t) G) : Rows n t d fun i => (G i).image vals := by
  refine ⟨fun i A hA => ?_, fun A hA => ?_⟩
  · obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
    exact mem_Cn.mpr ⟨vals_range S, by rw [vals, card_map, hE i S hS]⟩
  · choose X hX hXA using fun i => mem_image.mp (hA i)
    obtain ⟨h, hh, hc⟩ := prefix_of_right hR hu X hX
    have e : ∀ i, sz (n - h) (A i) = (X i \ suffix n h).card := fun i => by
      rw [← hXA i, sz_vals]; congr 1; ext x
      simp only [mem_filter, mem_sdiff, mem_suffix]
      have := x.2
      exact and_congr_right fun _ => by omega
    refine ⟨n - h, Nat.sub_le _ _, ?_⟩
    rw [sum_congr rfl fun i _ => e i]; omega

/-- rows give families with small unions -/
theorem rows_union {D : Fin r → Finset (Finset ℕ)} (hD : Rows n t d D) :
    ∃ E : Fin r → Family n, (∀ i, ∀ S ∈ E i, S.card = d) ∧ UnionBound (n - t) E ∧ ∀ i, (E i).card = (D i).card := by
  classical
  refine ⟨fun i => univ.filter fun S => vals S ∈ D i, fun i S hS => ?_, fun X hX => ?_, fun i => ?_⟩
  · have := (mem_Cn.mp (hD.1 i (mem_filter.mp hS).2)).2
    rwa [vals, card_map] at this
  · obtain ⟨j, hj, h⟩ := hD.2 (fun i => vals (X i)) fun i => (mem_filter.mp (hX i)).2
    have h1 : univ.biUnion X ⊆ (univ.biUnion fun i => (X i).filter fun x => x.val < j) ∪ univ.filter fun x : Fin n => ¬ x.val < j := fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      by_cases h : x.val < j
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hxi, h⟩⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    have h2 : (univ.filter fun x : Fin n => ¬ x.val < j).card = n - j := by
      have h3 : (univ.filter fun x : Fin n => x.val < j).card = j := by
        rw [← card_map Fin.valEmbedding]
        have : (univ.filter fun x : Fin n => x.val < j).map Fin.valEmbedding = range j := by
          ext z; simp only [mem_map, mem_filter, mem_univ, true_and, mem_range]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hz; exact ⟨⟨z, by omega⟩, hz, rfl⟩
        rw [this, card_range]
      have h4 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun x : Fin n => x.val < j)
      rw [card_univ, Fintype.card_fin] at h4; omega
    have h3 := (card_le_card h1).trans ((card_union_le _ _).trans (add_le_add card_biUnion_le le_rfl))
    rw [h2] at h3
    have h4 : ∑ i, ((X i).filter fun x => x.val < j).card = ∑ i, sz j (vals (X i)) := sum_congr rfl fun i _ => (sz_vals _ _).symm
    rw [h4] at h3
    omega
  · rw [← card_image_of_injective _ vals_inj]; congr 1
    ext A; rw [mem_image]
    constructor
    · rintro ⟨S, hS, rfl⟩; exact (mem_filter.mp hS).2
    · intro hA
      obtain ⟨S, rfl⟩ := vals_surj (mem_Cn.mp (hD.1 i hA)).1
      exact ⟨S, mem_filter.mpr ⟨mem_univ _, hA⟩, rfl⟩

/-- the `d`-sets in every `E i` are those with at most `K` labels in `V`, the same `V` for all `i` -/
def AllBall (t d K : ℕ) (E : Fin r → Family n) : Prop :=
  ∃ V : PointSet n, V.card = t + r * K ∧ ∀ i, ∀ S : PointSet n, S.card = d → (S ∈ E i ↔ (S ∩ V).card ≤ K)

/-- a chain of shifts can be undone, see `LargeT.chain_back` -/
theorem chain_all (hr : 3 ≤ r) (ht : 2 ≤ t) (hrd : n + r ≤ r * d + t) {E : Fin r → Family n} (hE : ∀ i, ∀ S ∈ E i, S.card = d)
    (hu : UnionBound (n - t) E) {G : Fin r → Family n} (h : Reachable E G) :
    (∀ i, ∀ S ∈ G i, S.card = d) ∧ UnionBound (n - t) G ∧ (∀ i, (G i).card = (E i).card) ∧
      ∀ K, K + 1 ≤ d → d + (t + r * K) ≤ n + K → AllBall t d K G → AllBall t d K E := by
  induction h with
  | refl => exact ⟨hE, hu, fun _ => rfl, fun _ _ _ h => h⟩
  | @next G x y _ hxy ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨fun i S hS => ?_, h2.shift_all hxy, fun i => ?_, fun K hK hdn hB => ?_⟩
    · obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
      rw [card_step]; exact h1 i A hA
    · rw [← h3]; exact card_image_of_injOn (step_inj x y (G i))
    · obtain ⟨M, hM, hG⟩ := hB
      obtain ⟨V, hV, hE'⟩ := undo_all hxy.ne hr ht hM hK hdn hrd h2 hG
      exact h4 K hK hdn ⟨V, hV.trans hM, hE'⟩

/-- inequalities needed to undo the shifts -/
theorem undo_facts (r : ℕ) (hr : 3 ≤ r) : Ev r fun P => r ≤ P.t ∧ ∀ m K : ℕ, m = P.t + r * K → |(m : ℝ) - P.w| ≤ P.et * P.w →
    K + 1 ≤ P.d ∧ P.d + m ≤ P.n + K := by
  obtain ⟨C, hC, henv⟩ := env r hr
  have hr3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  refine ((henv (1 / (1000 * r * C)) (by positivity) (by field_simp; rfl)).and (ev_t r r)).imp fun P ⟨E, ht⟩ => ?_
  refine ⟨by exact_mod_cast ht, fun m K hm hw => ?_⟩
  have hwin : P.Win m P.d := E.win_d (hw.trans (by have := mul_pos E.N.et0 E.N.w0; linarith))
  have hx : P.x m = K := by
    unfold Dat.x; rw [hm]; push_cast; have := P.r0; field_simp; ring
  have h1 := E.x_le hwin
  have h2 := E.room hwin
  rw [hx] at h1
  have ett := E.ett
  have h3 : (K:ℝ) + 1 ≤ P.d := by linarith
  have h4 : (P.d:ℝ) + m ≤ P.n + K := by have : (0:ℝ) ≤ K := Nat.cast_nonneg _; linarith
  exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩

/-- the shifted form -/
theorem shifted (r : ℕ) (hr : 3 ≤ r) : Ev r fun P => ∀ D : Fin r → Finset (Finset ℕ), Rows P.n P.t P.d D → (∀ i j, Out P.n j (D i)) →
    ∏ i, (D i).card = Om r P.n P.t P.d → ∃ m K : ℕ, m = P.t + r * K ∧ |(m : ℝ) - P.w| ≤ P.et * P.w ∧ m ≤ P.n ∧
      ∀ i, D i = ball P.n P.d m K := by
  obtain ⟨ζ, hζ, -, hrec⟩ := recovery r
  refine ((full_rank r hr hζ).and hrec).imp fun P ⟨h1, h2⟩ D hD hs hO => ?_
  obtain ⟨m, K, hm, hw, hmn, hmiss⟩ := h1 D hD hO
  refine ⟨m, K, hm, hw, hmn, h2 m K hm hw D hD hs ?_ hmiss⟩
  have h3 := (ball_rows (r := r) (d := P.d) (t := P.t) hmn (K := fun _ => K) (by simp; omega)).le
  rwa [prod_const, card_univ, Fintype.card_fin, ← hO] at h3

/-- **Theorem 1′** for families of omitted sets -/
theorem corner_core (r : ℕ) (hr : 3 ≤ r) : ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ n d t : ℕ, 3 ≤ t → t ≤ n → d ≤ n → n ≤ r * d → sigma r n d t ≤ σ₀ →
    ∀ E : Fin r → Family n, (∀ i, ∀ S ∈ E i, S.card = d) → UnionBound (n - t) E → (∀ i, (E i).Nonempty) →
    (∀ E' : Fin r → Family n, (∀ i, ∀ S ∈ E' i, S.card = d) → UnionBound (n - t) E' → (∀ i, (E' i).Nonempty) →
      ∏ i, (E' i).card ≤ ∏ i, (E i).card) → ∃ K, AllBall t d K E := by
  obtain ⟨s₁, h1, hdat⟩ := dat_exists r hr
  obtain ⟨s₂, h2, hev⟩ := (shifted r hr).and (undo_facts r hr)
  refine ⟨min s₁ s₂, lt_min h1 h2, fun n d t ht htn hdn hnd hσ E hE hu hne hmax => ?_⟩
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; omega
    · exact h
  obtain ⟨P, rfl, rfl, rfl⟩ := hdat n d t ht hd1 hdn hnd (hσ.trans (min_le_left _ _))
  obtain ⟨hsh, hrt, hund⟩ := hev P (hσ.trans (min_le_right _ _))
  obtain ⟨G, hreach, hR⟩ := shift_exists E
  obtain ⟨g1, g2, g3, g4⟩ := chain_all hr (by omega) (by omega) hE hu hreach
  have hrows := rows_vals_all htn g1 hR g2
  have hcard : ∀ i, ((G i).image vals).card = (E i).card := fun i => by rw [card_image_of_injective _ vals_inj, g3]
  have hO : ∏ i, ((G i).image vals).card = Om r P.n P.t P.d := by
    refine le_antisymm hrows.le ?_
    obtain ⟨D, hD, hDO⟩ := Om_attained (n := P.n) (t := P.t) (d := P.d) (r := r) (by omega)
    obtain ⟨E', e1, e2, e3⟩ := rows_union hD
    have hpos : 0 < ∏ i, ((G i).image vals).card := prod_pos fun i _ => by rw [hcard]; exact card_pos.mpr (hne i)
    have hpos' : 0 < ∏ i, (D i).card := by rw [hDO]; exact lt_of_lt_of_le hpos hrows.le
    have hne' : ∀ i, (E' i).Nonempty := fun i => card_pos.mp (by
      rw [e3]; exact Nat.pos_of_ne_zero (prod_ne_zero_iff.mp hpos'.ne' i (mem_univ _)))
    have := hmax E' e1 e2 hne'
    rw [prod_congr rfl fun i _ => e3 i, hDO] at this
    rwa [prod_congr rfl fun i _ => hcard i]
  obtain ⟨m, K, hm, hw, hmn, hball⟩ := hsh _ hrows (fun i j => out_vals (hR i) j) hO
  obtain ⟨k1, k2⟩ := hund m K hm hw
  refine ⟨K, g4 K k1 (by omega) ⟨univ.filter fun x => x.val < m, ?_, fun i S hS => ?_⟩⟩
  · rw [← card_map Fin.valEmbedding]
    have : (univ.filter fun x : Fin P.n => x.val < m).map Fin.valEmbedding = range m := by
      ext z; simp only [mem_map, mem_filter, mem_univ, true_and, mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hz; exact ⟨⟨z, by omega⟩, hz, rfl⟩
    rw [this, card_range, hm]
  · rw [← vals_mem_ball hS, ← hball i]
    exact ⟨fun h => mem_image_of_mem _ h, fun h => by
      obtain ⟨S', h1, h2⟩ := mem_image.mp h
      rwa [← vals_inj h2]⟩

end Corner
