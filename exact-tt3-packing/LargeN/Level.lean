module

public import LargeN.CoverDefs

@[expose] public section

/-!
# Step 8, the invariants and the count: the Level Lemma from its steps
-/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type} {adj : V → V → Prop}

/-! ## The packing `M₂` -/

/-- The triples `{v} ∪ e` with `v ∈ I`, `e ∈ N v`. -/
def lvM (I : Finset V) (N : V → Finset (Finset V)) : Finset (Finset V) :=
  I.biUnion fun v => (N v).image (insert v)

/-- What is used about the pairs `N v`; `T v` is the set of neighbours that they cover. -/
structure LvN (adj : V → V → Prop) (I W : Finset V) (H : V → V → Prop) (T : V → Finset V)
    (N : V → Finset (Finset V)) : Prop where
  dis : ∀ v ∈ I, v ∉ W
  sub : ∀ v ∈ I, T v ⊆ W
  pr : ∀ v ∈ I, ∀ e ∈ N v, ∃ w w', w ≠ w' ∧ e = {w, w'} ∧ ¬ H w w' ∧ w ∈ T v ∧ w' ∈ T v ∧
    Tr adj {v, w, w'}
  uni : ∀ v ∈ I, ∀ w ∈ T v, ∃! e, e ∈ N v ∧ w ∈ e
  dj : ∀ v ∈ I, ∀ v' ∈ I, v ≠ v' → Disjoint (N v) (N v')

namespace LvN

variable {I W : Finset V} {H : V → V → Prop} {T : V → Finset V} {N : V → Finset (Finset V)}

/-- The pairs covered by `M₂`. -/
lemma cov (h : LvN adj I W H T N) {x y : V} (c : Cov (lvM I N) x y) :
    (x ∈ W ∧ y ∈ W ∧ ∃ v ∈ I, {x, y} ∈ N v) ∨ (x ∈ I ∧ y ∈ T x) ∨ (y ∈ I ∧ x ∈ T y) := by
  obtain ⟨n, A, hA, hx, hy⟩ := c
  obtain ⟨v, hv, hA⟩ := mem_biUnion.1 hA
  obtain ⟨e, he, rfl⟩ := mem_image.1 hA
  obtain ⟨w, w', nw, rfl, -, hw, hw', -⟩ := h.pr v hv e he
  have a := h.sub v hv hw
  have b := h.sub v hv hw'
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl n
  · exact Or.inr (Or.inl ⟨hv, hw⟩)
  · exact Or.inr (Or.inl ⟨hv, hw'⟩)
  · exact Or.inr (Or.inr ⟨hv, hw⟩)
  · exact absurd rfl n
  · exact Or.inl ⟨a, b, v, hv, he⟩
  · exact Or.inr (Or.inr ⟨hv, hw'⟩)
  · exact Or.inl ⟨b, a, v, hv, by rwa [pair_comm]⟩
  · exact absurd rfl n

/-- Every pair `v, w` with `w ∈ T v` is covered. -/
lemma cov_of (h : LvN adj I W H T N) {v w : V} (hv : v ∈ I) (hw : w ∈ T v) :
    Cov (lvM I N) v w := by
  obtain ⟨e, ⟨he, hwe⟩, -⟩ := h.uni v hv w hw
  exact ⟨fun c => h.dis v hv (c ▸ h.sub v hv hw), insert v e,
    mem_biUnion.2 ⟨v, hv, mem_image_of_mem _ he⟩, mem_insert_self _ _, mem_insert_of_mem hwe⟩

/-- A pair in `N v` is not in `H`. -/
lemma nH (h : LvN adj I W H T N) (hs : ∀ x y, H x y → H y x) {v x y : V} (hv : v ∈ I)
    (n : x ≠ y) (he : {x, y} ∈ N v) : ¬ H x y := by
  obtain ⟨w, w', nw, e, hH, -⟩ := h.pr v hv _ he
  have hx : x ∈ ({w, w'} : Finset V) := e ▸ mem_insert_self _ _
  have hy : y ∈ ({w, w'} : Finset V) := e ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl n
  · exact hH
  · exact fun c => hH (hs _ _ c)
  · exact absurd rfl n

/-- `M₂` is a packing. -/
lemma pack (h : LvN adj I W H T N) {U : Finset V} (hI : I ⊆ U) (hW : W ⊆ U) :
    IsPack adj U (lvM I N) := by
  constructor
  · intro A hA
    obtain ⟨v, hv, hA⟩ := mem_biUnion.1 hA
    obtain ⟨e, he, rfl⟩ := mem_image.1 hA
    obtain ⟨w, w', nw, rfl, -, hw, hw', ht⟩ := h.pr v hv e he
    refine ⟨?_, ht⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hI hv
    · exact hW (h.sub v hv hw)
    · exact hW (h.sub v hv hw')
  · intro A hA A' hA' n
    obtain ⟨v, hv, hA⟩ := mem_biUnion.1 hA
    obtain ⟨e, he, rfl⟩ := mem_image.1 hA
    obtain ⟨v', hv', hA'⟩ := mem_biUnion.1 hA'
    obtain ⟨e', he', rfl⟩ := mem_image.1 hA'
    have sT : ∀ u ∈ I, ∀ f ∈ N u, f ⊆ T u ∧ #f = 2 := by
      intro u hu f hf
      obtain ⟨w, w', nw, rfl, -, hw, hw', -⟩ := h.pr u hu f hf
      refine ⟨?_, card_pair nw⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hw
      · exact hw'
    obtain ⟨s1, c1⟩ := sT v hv e he
    obtain ⟨s2, c2⟩ := sT v' hv' e' he'
    have ne : e ≠ e' := by
      rintro rfl
      by_cases q : v = v'
      · exact n (by rw [q])
      · exact disjoint_left.1 (h.dj v hv v' hv' q) he he'
    by_cases q : v = v'
    · subst q
      have : insert v e ∩ insert v e' ⊆ {v} := by
        intro x hx
        rw [mem_inter, mem_insert, mem_insert] at hx
        rw [mem_singleton]
        by_contra nx
        have a := hx.1.resolve_left nx
        have b := hx.2.resolve_left nx
        obtain ⟨f, -, hf⟩ := h.uni v hv x (s1 a)
        exact ne ((hf e ⟨he, a⟩).trans (hf e' ⟨he', b⟩).symm)
      simpa using card_le_card this
    · have : insert v e ∩ insert v' e' ⊆ e ∩ e' := by
        intro x hx
        rw [mem_inter, mem_insert, mem_insert] at hx
        rw [mem_inter]
        rcases hx with ⟨rfl | a, rfl | b⟩
        · exact absurd rfl q
        · exact absurd (h.sub _ hv' (s2 b)) (h.dis _ hv)
        · exact absurd (h.sub _ hv (s1 a)) (h.dis _ hv')
        · exact ⟨a, b⟩
      refine (card_le_card this).trans ?_
      by_contra hc
      have e1 : e ∩ e' = e := eq_of_subset_of_card_le inter_subset_left (by omega)
      have e2 : e ∩ e' = e' := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact ne (e1.symm.trans e2)

end LvN

/-! ## Neighbourhoods and the sets `S` -/

lemma lv_nb_sub (U : Finset V) (s : Bool) (v : V) : nb adj U s v ⊆ U := by
  unfold nb; split_ifs <;> exact filter_subset _ _

lemma lv_nb_mono {U W : Finset V} (h : W ⊆ U) (s : Bool) (v : V) : nb adj W s v ⊆ nb adj U s v := by
  unfold nb; split_ifs <;> exact filter_subset_filter _ h

lemma lv_mem_t {U : Finset V} {v w : V} : w ∈ nb adj U true v ↔ w ∈ U ∧ adj v w := by simp [nb]
lemma lv_mem_f {U : Finset V} {v w : V} : w ∈ nb adj U false v ↔ w ∈ U ∧ adj w v := by simp [nb]

lemma lv_mem_SS {U W : Finset V} {G : V → V → Prop} {τ : ℝ} {M M₁ : Finset (Finset V)} {v w : V}
    {s : Bool} : w ∈ SS adj U W G τ M M₁ v s ↔ τ ≤ #(nb adj U s v) ∧ w ∈ nb adj W s v ∧
      G v w ∧ ¬ Cov M v w ∧ ¬ Cov M₁ v w := by
  unfold SS; split_ifs with h <;> simp [h]

/-- At most `2τ + 1` vertices have fewer than `τ` neighbours of one kind. -/
lemma lv_small (h : IsTour adj) (U : Finset V) {τ : ℝ} (hτ : 0 ≤ τ) (s : Bool) :
    (#{v ∈ U | (#(nb adj U s v) : ℝ) < τ} : ℝ) ≤ 2 * τ + 1 := by
  have k : #{v ∈ U | (#(nb adj U s v) : ℝ) < τ} ≤ 2 * ⌊τ⌋₊ + 1 := by
    cases s
    · refine (card_le_card ?_).trans (small_in h U ⌊τ⌋₊)
      intro v hv
      rw [mem_filter] at hv ⊢
      refine ⟨hv.1, Nat.le_floor ?_⟩
      simpa [nb] using hv.2.le
    · refine (card_le_card ?_).trans (small_out h U ⌊τ⌋₊)
      intro v hv
      rw [mem_filter] at hv ⊢
      refine ⟨hv.1, Nat.le_floor ?_⟩
      simpa [nb] using hv.2.le
  have k' : (#{v ∈ U | (#(nb adj U s v) : ℝ) < τ} : ℝ) ≤ 2 * (⌊τ⌋₊ : ℝ) + 1 := by exact_mod_cast k
  linarith [Nat.floor_le hτ]

/-! ## The count -/

/-- The pairs `(v, w)` with `v ∈ I`, `w ∈ f v`. -/
def lvE (I : Finset V) (f : V → Finset V) : Finset (V × V) :=
  I.biUnion fun v => (f v).image (Prod.mk v)

lemma lv_mem_E {I : Finset V} {f : V → Finset V} {v w : V} :
    (v, w) ∈ lvE I f ↔ v ∈ I ∧ w ∈ f v := by
  simp [lvE]

lemma lv_card_E (I : Finset V) (f : V → Finset V) : #(lvE I f) ≤ ∑ v ∈ I, #(f v) :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

/-- The uncovered pairs of one orientation, without those of `F`. -/
def lvB (adj : V → V → Prop) (U W : Finset V) (τ : ℝ) (S S' : V → Bool → Finset V) :
    Finset (V × V) :=
  ({v ∈ U | (#(nb adj U true v) : ℝ) < τ} ×ˢ {v ∈ U | (#(nb adj U false v) : ℝ) < τ}) ∪
    ((lvE {v ∈ U | (#(nb adj U true v) : ℝ) < τ} (nb adj U true) ∪
      lvE {v ∈ U | (#(nb adj U false v) : ℝ) < τ} (nb adj U false)) ∪
    (lvE (U \ W) (fun v => S v true \ S' v true) ∪ lvE (U \ W) (fun v => S v false \ S' v false)))

lemma lv_card_B (h : IsTour adj) (U W : Finset V) {τ : ℝ} (hτ : 0 ≤ τ)
    (S S' : V → Bool → Finset V) {d : ℝ}
    (hd : (∑ v ∈ U \ W, ∑ s : Bool, #(S v s \ S' v s) : ℝ) ≤ d) :
    (#(lvB adj U W τ S S') : ℝ) ≤ (2 * τ + 1) ^ 2 + 2 * ((2 * τ + 1) * τ) + d := by
  have a := lv_small h U hτ true
  have b := lv_small h U hτ false
  have st : ∀ s, (#(lvE {v ∈ U | (#(nb adj U s v) : ℝ) < τ} (nb adj U s)) : ℝ) ≤
      (2 * τ + 1) * τ := by
    intro s
    calc (#(lvE {v ∈ U | (#(nb adj U s v) : ℝ) < τ} (nb adj U s)) : ℝ)
        ≤ ∑ v ∈ U with (#(nb adj U s v) : ℝ) < τ, (#(nb adj U s v) : ℝ) := by
          exact_mod_cast lv_card_E _ _
      _ ≤ #{v ∈ U | (#(nb adj U s v) : ℝ) < τ} • τ :=
          sum_le_card_nsmul _ _ _ fun v hv => (mem_filter.1 hv).2.le
      _ ≤ _ := by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (lv_small h U hτ s) hτ
  have dr : (#(lvE (U \ W) (fun v => S v true \ S' v true)) : ℝ) +
      #(lvE (U \ W) (fun v => S v false \ S' v false)) ≤ d := by
    refine le_trans ?_ hd
    simp only [Fintype.sum_bool, sum_add_distrib]
    exact add_le_add (by exact_mod_cast lv_card_E _ _) (by exact_mod_cast lv_card_E _ _)
  have pr : (#({v ∈ U | (#(nb adj U true v) : ℝ) < τ} ×ˢ
      {v ∈ U | (#(nb adj U false v) : ℝ) < τ}) : ℝ) ≤ (2 * τ + 1) ^ 2 := by
    rw [card_product, Nat.cast_mul, sq]
    exact mul_le_mul a b (Nat.cast_nonneg _) (by linarith)
  have un : #(lvB adj U W τ S S') ≤ _ := (card_union_le _ _).trans (add_le_add le_rfl
    ((card_union_le _ _).trans (add_le_add (card_union_le _ _) (card_union_le _ _))))
  have un' := (Nat.cast_le (α := ℝ)).2 un
  push_cast at un'
  have := st true
  have := st false
  linarith

/-- The number of uncovered pairs outside `W`. -/
lemma lv_count (h : IsTour adj) {U W : Finset V} {H G R : V → V → Prop} {τ : ℝ} {k₀ : ℕ}
    {M M₁ M₂ : Finset (Finset V)} (hτ : 0 ≤ τ) (hG : GOK U H G k₀)
    (hsH : ∀ x y, H x y → H y x) (h1 : M1OK adj U W G R τ M M₁) (S' : V → Bool → Finset V)
    (hc : ∀ v ∈ U \ W, ∀ s, ∀ w ∈ S' v s, Cov M₂ v w) {d : ℝ}
    (hd : (∑ v ∈ U \ W, ∑ s : Bool, #(SS adj U W G τ M M₁ v s \ S' v s) : ℝ) ≤ d) :
    (#{p ∈ U ×ˢ U | p.1 ≠ p.2 ∧ ¬ (p.1 ∈ W ∧ p.2 ∈ W) ∧ ¬ H p.1 p.2 ∧
      ¬ Cov (M ∪ M₁ ∪ M₂) p.1 p.2} : ℝ) ≤
      #U + 2 * ((2 * τ + 1) ^ 2 + 2 * ((2 * τ + 1) * τ) + d) := by
  set B := lvB adj U W τ (SS adj U W G τ M M₁) S' with hB
  have cB := lv_card_B h U W hτ (SS adj U W G τ M M₁) S' hd
  have star : ∀ v ∈ U, v ∉ W → ∀ w ∈ W, w ∈ U → v ≠ w → G v w → ¬ Cov (M ∪ M₁ ∪ M₂) v w →
      (v, w) ∈ B := by
    intro v hv hvW w hw hwU n g c
    rw [cov_union, cov_union, not_or, not_or] at c
    have hvI : v ∈ U \ W := mem_sdiff.2 ⟨hv, hvW⟩
    have aux : ∀ s, w ∈ nb adj W s v → w ∈ nb adj U s v →
        (v, w) ∈ lvE {v ∈ U | (#(nb adj U s v) : ℝ) < τ} (nb adj U s) ∨
        (v, w) ∈ lvE (U \ W) (fun v => SS adj U W G τ M M₁ v s \ S' v s) := by
      intro s a b
      rw [lv_mem_E, lv_mem_E]
      rcases lt_or_ge (#(nb adj U s v) : ℝ) τ with l | l
      · exact Or.inl ⟨mem_filter.2 ⟨hv, l⟩, b⟩
      · exact Or.inr ⟨hvI, mem_sdiff.2 ⟨lv_mem_SS.2 ⟨l, a, g, c.1.1, c.1.2⟩,
          fun q => c.2 (hc v hvI s w q)⟩⟩
    simp only [hB, lvB, mem_union]
    rcases h.total n with e | e
    · have := aux true (lv_mem_t.2 ⟨hw, e⟩) (lv_mem_t.2 ⟨hwU, e⟩); tauto
    · have := aux false (lv_mem_f.2 ⟨hw, e⟩) (lv_mem_f.2 ⟨hwU, e⟩); tauto
  have two : ∀ v ∈ U \ W, ∀ w ∈ U \ W, adj v w → G v w → ¬ Cov (M ∪ M₁ ∪ M₂) v w →
      (v, w) ∈ B := by
    intro v hv w hw e g c
    rw [cov_union, cov_union, not_or, not_or] at c
    obtain ⟨a, b⟩ := (h1.all v hv w hw e g c.1.1).resolve_left c.1.2
    exact mem_union_left _ (mem_product.2 ⟨mem_filter.2 ⟨(mem_sdiff.1 hv).1, a⟩,
      mem_filter.2 ⟨(mem_sdiff.1 hw).1, b⟩⟩)
  have cF : #(lvE U fun v => {u ∈ U | u ≠ v ∧ ¬ H v u ∧ ¬ G v u}) ≤ #U := by
    refine (lv_card_E _ _).trans ?_
    simpa using sum_le_card_nsmul U _ 1 fun v hv => hG.mat v hv
  have sub : {p ∈ U ×ˢ U | p.1 ≠ p.2 ∧ ¬ (p.1 ∈ W ∧ p.2 ∈ W) ∧ ¬ H p.1 p.2 ∧
      ¬ Cov (M ∪ M₁ ∪ M₂) p.1 p.2} ⊆
      lvE U (fun v => {u ∈ U | u ≠ v ∧ ¬ H v u ∧ ¬ G v u}) ∪ (B ∪ B.image Prod.swap) := by
    rintro ⟨x, y⟩ hp
    simp only [mem_filter, mem_product] at hp
    obtain ⟨⟨hx, hy⟩, n, nW, nH, c⟩ := hp
    have c' : ¬ Cov (M ∪ M₁ ∪ M₂) y x := fun q => c q.symm
    by_cases g : G x y
    · have g' := hG.symm _ _ g
      have sw : (y, x) ∈ B → (x, y) ∈ B.image Prod.swap := fun q => mem_image.2 ⟨_, q, rfl⟩
      refine mem_union_right _ (mem_union.2 ?_)
      by_cases xW : x ∈ W
      · exact Or.inr (sw (star y hy (fun q => nW ⟨xW, q⟩) x xW hx n.symm g' c'))
      · by_cases yW : y ∈ W
        · exact Or.inl (star x hx xW y yW hy n g c)
        · rcases h.total n with e | e
          · exact Or.inl (two x (mem_sdiff.2 ⟨hx, xW⟩) y (mem_sdiff.2 ⟨hy, yW⟩) e g c)
          · exact Or.inr (sw (two y (mem_sdiff.2 ⟨hy, yW⟩) x (mem_sdiff.2 ⟨hx, xW⟩) e g' c'))
    · exact mem_union_left _ (lv_mem_E.2 ⟨hx, mem_filter.2 ⟨hy, n.symm, nH, g⟩⟩)
  have c1 := (card_le_card sub).trans ((card_union_le _ _).trans
    (add_le_add cF ((card_union_le _ _).trans (add_le_add le_rfl card_image_le))))
  have c2 := (Nat.cast_le (α := ℝ)).2 c1
  push_cast at c2
  linarith

/-! ## Large `m` -/

/-- The lower bounds on `m` used in this file. -/
structure LvBig (ε z z' : ℝ) (k₀ : ℕ) (x : ℝ) : Prop where
  one : 1 ≤ x
  b1 : x ^ (2 / 5 : ℝ) + 1 ≤ x ^ (-2 * ea) * x ^ (-ea) * x ^ (0.48 : ℝ) / 3
  b2 : x ^ (9 / 10 : ℝ) + 1 ≤ x ^ (-2 * ea) * x ^ (-ea) * (ε * x) / 3
  b3 : x ^ (0.985 : ℝ) ≤ ε * x
  b4 : 12 / ((ε ^ 2 / 16) ^ 2 / 200) ≤ x ^ (-ea) * x ^ (-2 * ea) * x
  b5 : x ^ (-(1 / 10) : ℝ) * (1 + z + z' / 2) ≤ z' / 2
  b6 : x ^ (-ea / 4) ≤ z' / 4
  b7 : x ^ (1 / 10 : ℝ) ≤ z' / 4 * x ^ (0.48 : ℝ)
  b8 : (k₀ : ℝ) + 1 ≤ x ^ (0.48 : ℝ)

open Filter in
/-- `x^p` is eventually at most `c x^q` for `p < q`. -/
lemma lv_ev {p q c : ℝ} (h : p < q) (hc : 0 < c) : ∀ᶠ x : ℝ in atTop, x ^ p ≤ c * x ^ q := by
  have t := (tendsto_rpow_atTop (sub_pos.2 h)).eventually_ge_atTop (1 / c)
  filter_upwards [t, eventually_gt_atTop 0] with x hx h0
  have e : x ^ q = x ^ (q - p) * x ^ p := by rw [← Real.rpow_add h0]; congr 1; ring
  have : 1 ≤ c * x ^ (q - p) := by rw [div_le_iff₀ hc] at hx; linarith
  rw [e, ← mul_assoc]
  exact le_mul_of_one_le_left (Real.rpow_nonneg h0.le _) this

open Filter in
lemma lv_big {ε z z' : ℝ} (k₀ : ℕ) (hε : 0 < ε) (hz : 0 < z) (hz' : 0 < z') :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → LvBig ε z z' k₀ (m : ℝ) := by
  have ev : ∀ᶠ x : ℝ in atTop, LvBig ε z z' k₀ x := by
    have q1 : (2 / 5 : ℝ) < -2 * ea + -ea + 0.48 := by norm_num [ea]
    have q0 : (0 : ℝ) < -2 * ea + -ea + 0.48 := by norm_num [ea]
    have q2 : (9 / 10 : ℝ) < -2 * ea + -ea + 1 := by norm_num [ea]
    have q3 : (0 : ℝ) < -2 * ea + -ea + 1 := by norm_num [ea]
    have q6 : -ea / 4 < 0 := by norm_num [ea]
    have k4 : 0 < ((ε ^ 2 / 16) ^ 2 / 200) / 12 := by positivity
    filter_upwards [eventually_ge_atTop 1, lv_ev q1 (c := 1 / 6) (by norm_num),
      lv_ev q0 (c := 1 / 6) (by norm_num), lv_ev q2 (c := ε / 6) (by positivity),
      lv_ev q3 (c := ε / 6) (by positivity),
      lv_ev (p := 0.985) (q := 1) (by norm_num) hε, lv_ev q3 k4,
      lv_ev (p := -(1 / 10)) (q := 0) (c := z' / 2 / (1 + z + z' / 2)) (by norm_num)
        (by positivity),
      lv_ev q6 (c := z' / 4) (by positivity),
      lv_ev (p := 1 / 10) (q := 0.48) (c := z' / 4) (by norm_num) (by positivity),
      lv_ev (p := 0) (q := 0.48) (c := 1 / ((k₀ : ℝ) + 1)) (by norm_num) (by positivity)]
      with x one a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have h0 : 0 < x := by linarith
    have e1 : x ^ (-2 * ea + -ea + 0.48) = x ^ (-2 * ea) * x ^ (-ea) * x ^ (0.48 : ℝ) := by
      rw [Real.rpow_add h0, Real.rpow_add h0]
    have e2 : x ^ (-2 * ea + -ea + 1) = x ^ (-2 * ea) * x ^ (-ea) * x := by
      rw [Real.rpow_add h0, Real.rpow_add h0, Real.rpow_one]
    rw [e1] at a1 a2
    rw [e2] at a3 a4 a6
    rw [Real.rpow_zero] at a2 a4 a6 a7 a8 a10
    rw [Real.rpow_one] at a5
    refine ⟨one, by linarith, by linarith, a5, ?_, ?_, by linarith, a9, ?_⟩
    · rw [div_le_iff₀ (by positivity)]; linarith
    · rw [mul_one, le_div_iff₀ (by positivity)] at a7; exact a7
    · rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at a10; linarith
  obtain ⟨X, hX⟩ := eventually_atTop.1 ev
  exact ⟨⌈X⌉₊, fun m hm => hX _ ((Nat.le_ceil X).trans (by exact_mod_cast hm))⟩

/-! ## The hypotheses of `InsideStmt` -/

/-- At most `#A + #B` pairs are lost if at most one element is removed from each side. -/
lemma lv_loss {A B A' B' : Finset V} (P : V × V → Prop) (hA : #(A \ A') ≤ 1) (hB : #(B \ B') ≤ 1) :
    #{p ∈ A ×ˢ B | P p} ≤ #{p ∈ A' ×ˢ B' | P p} + (#A + #B) := by
  have s : {p ∈ A ×ˢ B | P p} ⊆ {p ∈ A' ×ˢ B' | P p} ∪ ((A \ A') ×ˢ B ∪ A ×ˢ (B \ B')) := by
    rintro ⟨x, y⟩ h
    simp only [mem_union, mem_filter, mem_product, mem_sdiff] at h ⊢
    tauto
  refine (card_le_card s).trans ((card_union_le _ _).trans (add_le_add le_rfl
    ((card_union_le _ _).trans ?_)))
  rw [card_product, card_product]
  nlinarith

/-- Sizes after dropping. -/
lemma lv_sizes {U W : Finset V} {H : V → V → Prop} {τ ε z z' : ℝ} {k₀ : ℕ}
    {S S' : V → Bool → Finset V} (hb : LvBig ε z z' k₀ (#U : ℝ)) (hτ : TauOK #U τ)
    (hS : SOK adj U W H τ ε S) (he : ∀ v s, ¬ τ ≤ #(nb adj U s v) → S v s = ∅)
    (hs : ∀ v s, S' v s ⊆ S v s) (h1 : ∀ v s, #(S v s \ S' v s) ≤ 1) {v : V} (hv : v ∈ U \ W)
    (s : Bool) : S' v s = ∅ ∨
      ((#U : ℝ) ^ (2 / 5 : ℝ) ≤ #(S' v s) ∧ (#(S v s) : ℝ) ≤ 2 * #(S' v s)) := by
  by_cases d : τ ≤ #(nb adj U s v)
  · right
    have a := (hS.size v hv s d).1
    have p : 0 ≤ (#U : ℝ) ^ (-2 * ea) * (#U : ℝ) ^ (-ea) := by positivity
    have b := mul_le_mul_of_nonneg_left (hτ.1.trans d) p
    have c := hb.b1
    have e : (#(S v s) : ℝ) ≤ #(S' v s) + 1 := by
      have := card_sdiff_add_card_eq_card (hs v s)
      have := h1 v s
      exact_mod_cast (by omega : #(S v s) ≤ #(S' v s) + 1)
    have o : 1 ≤ (#U : ℝ) ^ (2 / 5 : ℝ) := Real.one_le_rpow hb.one (by norm_num)
    unfold rr rho at a
    constructor <;> linarith
  · left
    have := hs v s
    rwa [he v s d, subset_empty] at this

/-- The overlap condition for `S'`. -/
lemma lv_ovl {U W : Finset V} {H : V → V → Prop} {τ ε : ℝ} {S S' : V → Bool → Finset V}
    (hS : SOK adj U W H τ ε S) (hs : ∀ v s, S' v s ⊆ S v s)
    (h2 : ∀ v ∈ U \ W, ∀ s, S' v s = ∅ ∨ (#(S v s) : ℝ) ≤ 2 * #(S' v s)) :
    ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ∑ v ∈ U \ W, ∑ s : Bool,
      (if w ∈ S' v s ∧ w' ∈ S' v s then 1 / (#(S' v s) : ℝ) else 0) ≤
        2 * (#U : ℝ) ^ (-ea / 2) := by
  intro w hw w' hw' n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hS.ovl w hw w' hw' n) (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  by_cases c : w ∈ S' v s ∧ w' ∈ S' v s
  · rw [if_pos c, if_pos ⟨hs v s c.1, hs v s c.2⟩]
    have p : (0 : ℝ) < #(S' v s) := by exact_mod_cast card_pos.2 ⟨w, c.1⟩
    have p' : (0 : ℝ) < #(S v s) := by exact_mod_cast card_pos.2 ⟨w, hs v s c.1⟩
    have := (h2 v hv s).resolve_left (ne_empty_of_mem c.1)
    rw [mul_one_div, div_le_div_iff₀ p p']; linarith
  · rw [if_neg c]; split_ifs <;> positivity

/-- The `H`-degree condition for `S'`. -/
lemma lv_hdeg {U W : Finset V} {H : V → V → Prop} {τ ε : ℝ} {S S' : V → Bool → Finset V}
    (hS : SOK adj U W H τ ε S) (hs : ∀ v s, S' v s ⊆ S v s)
    (h2 : ∀ v ∈ U \ W, ∀ s, S' v s = ∅ ∨ (#(S v s) : ℝ) ≤ 2 * #(S' v s)) :
    ∀ v ∈ U \ W, ∀ s, ∀ w ∈ W, (#{w' ∈ S' v s | H w w'} : ℝ) ≤ 0.02 * #(S' v s) := by
  intro v hv s w hw
  rcases h2 v hv s with e | e
  · simp [e]
  · have a := hS.hdeg v hv s w hw
    have b : (#{w' ∈ S' v s | H w w'} : ℝ) ≤ #{w' ∈ S v s | H w w'} := by
      exact_mod_cast card_le_card (filter_subset_filter _ (hs v s))
    linarith

/-- The conditions for a vertex with a cross pair. -/
lemma lv_cross {U W : Finset V} {H : V → V → Prop} {τ ε z z' : ℝ} {k₀ : ℕ}
    {S S' : V → Bool → Finset V} (hε : 0 < ε) (hb : LvBig ε z z' k₀ (#U : ℝ)) (hτ : TauOK #U τ)
    (hS : SOK adj U W H τ ε S)
    (hs : ∀ v s, S' v s ⊆ S v s) (h1 : ∀ v s, #(S v s \ S' v s) ≤ 1) {v : V} (hv : v ∈ U \ W)
    (hc : CrossV adj U ε v) :
    (∀ s, (#U : ℝ) ^ (9 / 10 : ℝ) ≤ #(S' v s)) ∧
      (ε ^ 2 / 16) ^ 2 / 200 / 18 * #(S' v false) * #(S' v true) ≤
        #{p ∈ S' v false ×ˢ S' v true | adj p.1 p.2 ∧ ¬ H p.1 p.2} := by
  have d : ∀ s, ε * #U ≤ #(nb adj U s v) := by
    intro s; cases s
    · exact hc.2.1
    · exact hc.1
  have d' : ∀ s, τ ≤ #(nb adj U s v) := fun s => (hτ.2.trans hb.b3).trans (d s)
  have p : 0 ≤ (#U : ℝ) ^ (-2 * ea) * (#U : ℝ) ^ (-ea) := by positivity
  constructor
  · intro s
    have a := (hS.size v hv s (d' s)).1
    have b := mul_le_mul_of_nonneg_left (d s) p
    have c := hb.b2
    have e : (#(S v s) : ℝ) ≤ #(S' v s) + 1 := by
      have := card_sdiff_add_card_eq_card (hs v s)
      have := h1 v s
      exact_mod_cast (by omega : #(S v s) ≤ #(S' v s) + 1)
    unfold rr rho at a
    linarith
  · have k0 : 0 < (ε ^ 2 / 16) ^ 2 / 200 := by positivity
    have cr := hS.cross v hv hc
    set κ := (ε ^ 2 / 16) ^ 2 / 200 with hκ
    set t := rho #U * rr #U * (#U : ℝ) with ht
    have t0 : 0 ≤ t := by rw [ht]; unfold rho rr; positivity
    have t1 : 12 ≤ κ * t := by
      have := hb.b4
      rw [← hκ, div_le_iff₀ k0] at this
      rw [ht]; unfold rho rr
      linarith
    have up : ∀ s, (#(S v s) : ℝ) ≤ 3 * t := by
      intro s
      have a := (hS.size v hv s (d' s)).2
      have b : (#(nb adj U s v) : ℝ) ≤ #U := by exact_mod_cast card_le_card (lv_nb_sub U s v)
      have c := mul_le_mul_of_nonneg_left b p
      unfold rr rho at a
      rw [ht]; unfold rho rr; linarith
    have up' : ∀ s, (#(S' v s) : ℝ) ≤ 3 * t := fun s =>
      (by exact_mod_cast card_le_card (hs v s) : (#(S' v s) : ℝ) ≤ #(S v s)).trans (up s)
    have l : (#{p ∈ S v false ×ˢ S v true | adj p.1 p.2 ∧ ¬ H p.1 p.2} : ℝ) ≤
        #{p ∈ S' v false ×ˢ S' v true | adj p.1 p.2 ∧ ¬ H p.1 p.2} +
          ((#(S v false) : ℝ) + #(S v true)) := by
      have := lv_loss (fun p : V × V => adj p.1 p.2 ∧ ¬ H p.1 p.2) (h1 v false) (h1 v true)
      exact_mod_cast (by convert this : #{p ∈ S v false ×ˢ S v true | adj p.1 p.2 ∧ ¬ H p.1 p.2} ≤
        #{p ∈ S' v false ×ˢ S' v true | adj p.1 p.2 ∧ ¬ H p.1 p.2} + (#(S v false) + #(S v true)))
    have m := mul_le_mul (up' false) (up' true) (Nat.cast_nonneg _) (by positivity)
    have m' := mul_le_mul_of_nonneg_left m k0.le
    have q := mul_le_mul_of_nonneg_right t1 t0
    have := up false
    have := up true
    nlinarith

/-- (H1) and (H2) for `W`. -/
lemma lv_inv {U W : Finset V} {H G R C : V → V → Prop} {x : Finset V → ℝ} {τ ε z z' δ' : ℝ}
    {k₀ : ℕ} (P : V → V → Prop) (hz : 0 < z) (hz' : 0 < z') (hb : LvBig ε z z' k₀ (#U : ℝ))
    (hτ : TauOK #U τ) (hH : Inv adj U H z τ k₀) (hW : WROK adj U H G x τ z ε δ' W R)
    (cs : ∀ x y, C x y → C y x) (cn : ∀ x, ¬ C x x)
    (cP : ∀ x ∈ W, ∀ y ∈ W, C x y → x ≠ y ∧ P x y)
    (y1 : ∀ w ∈ W, ∀ u ∈ W, ∀ s, (#{w' ∈ nb adj W s u | w ≠ w' ∧ P w w'} : ℝ) ≤
      (#U : ℝ) ^ (-ea / 4) * #(nb adj W s u) + (#U : ℝ) ^ (1 / 10 : ℝ))
    (y2 : ∀ X ⊆ W, ∀ Z ⊆ W, k₀ ≤ #X → k₀ ≤ #Z →
      (#{p ∈ X ×ˢ Z | p.1 ≠ p.2 ∧ P p.1 p.2} : ℝ) ≤ z' * #X * #Z) :
    Inv adj W (fun x y => H x y ∨ C x y) (z + z') τ k₀ := by
  have o := hb.one
  have τ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ.1
  refine ⟨fun x y h => h.imp (hH.symm x y) (cs x y), fun x h => h.elim (hH.irr x) (cn x), ?_, ?_⟩
  · intro u hu v hv s
    have a : (#{w ∈ nb adj W s u | H v w ∨ C v w} : ℝ) ≤
        #{w ∈ nb adj W s u | H v w} + #{w ∈ nb adj W s u | v ≠ w ∧ P v w} := by
      rw [filter_or]
      refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
      rw [Nat.cast_add]
      refine add_le_add le_rfl ?_
      refine Nat.cast_le.2 (card_le_card fun w hw => ?_)
      rw [mem_filter] at hw ⊢
      exact ⟨hw.1, cP v hv w (lv_nb_sub W s u hw.1) hw.2⟩
    have b := hW.hW u (hW.sub hu) v (hW.sub hv) s
    have c := y1 v hv u hu s
    set η := (#U : ℝ) ^ (-(1 / 10) : ℝ) with hη
    have η0 : 0 < η := by positivity
    set L := max (#(nb adj W s u) : ℝ) τ with hL
    have L1 : (#(nb adj W s u) : ℝ) ≤ L := le_max_left _ _
    have L2 : τ ≤ L := le_max_right _ _
    have ρ0 : 0 < rho #U := by unfold rho; positivity
    have ρ1 : rho #U ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos o (by norm_num [ea])
    have b5 := hb.b5
    rw [← hη] at b5
    have key : (z + η) * rho #U * max (#(nb adj U s u) : ℝ) τ ≤ (z + z' / 2) * L := by
      rcases le_total τ (#(nb adj U s u) : ℝ) with d | d
      · rw [max_eq_left d]
        have e := (abs_le.1 (hW.degW u (hW.sub hu) s d)).1
        rw [← hη] at e
        set q := rho #U * (#(nb adj U s u) : ℝ) with hq
        have q0 : 0 ≤ q := by positivity
        have e' : (1 - η) * q ≤ L := by nlinarith
        have f : z + η ≤ (z + z' / 2) * (1 - η) := by linarith
        calc (z + η) * rho #U * (#(nb adj U s u) : ℝ) = (z + η) * q := by rw [hq]; ring
          _ ≤ (z + z' / 2) * (1 - η) * q := mul_le_mul_of_nonneg_right f q0
          _ = (z + z' / 2) * ((1 - η) * q) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left e' (by positivity)
      · rw [max_eq_right d]
        have f : z + η ≤ z + z' / 2 := by nlinarith
        have g : (z + η) * rho #U ≤ (z + z' / 2) * 1 := mul_le_mul f ρ1 ρ0.le (by positivity)
        rw [mul_one] at g
        exact mul_le_mul g L2 τ0.le (by positivity)
    have c1 : (#U : ℝ) ^ (-ea / 4) * #(nb adj W s u) ≤ z' / 4 * L :=
      mul_le_mul hb.b6 L1 (Nat.cast_nonneg _) (by positivity)
    have c2 : (#U : ℝ) ^ (1 / 10 : ℝ) ≤ z' / 4 * L :=
      hb.b7.trans (mul_le_mul_of_nonneg_left (hτ.1.trans L2) (by positivity))
    suffices g : (#{w ∈ nb adj W s u | H v w ∨ C v w} : ℝ) ≤ (z + z') * L by convert g
    linarith
  · intro X hX Z hZ kX kZ
    have a : (#{p ∈ X ×ˢ Z | H p.1 p.2 ∨ C p.1 p.2} : ℝ) ≤
        #{p ∈ X ×ˢ Z | H p.1 p.2} + #{p ∈ X ×ˢ Z | p.1 ≠ p.2 ∧ P p.1 p.2} := by
      rw [filter_or]
      refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
      rw [Nat.cast_add]
      refine add_le_add le_rfl ?_
      refine Nat.cast_le.2 (card_le_card fun p hp => ?_)
      rw [mem_filter, mem_product] at hp ⊢
      exact ⟨hp.1, cP _ (hX hp.1.1) _ (hZ hp.1.2) hp.2⟩
    have b := hH.h2 X (hX.trans hW.sub) Z (hZ.trans hW.sub) kX kZ
    have c := y2 X hX Z hZ kX kZ
    suffices g : (#{p ∈ X ×ˢ Z | H p.1 p.2 ∨ C p.1 p.2} : ℝ) ≤ (z + z') * #X * #Z by convert g
    linarith

/-- The arithmetic of the count. -/
lemma lv_arith {k τ m ε : ℝ} (k0 : 0 ≤ k) (h : k + 1 ≤ τ) (hm : 0 ≤ ε * m) :
    m + 2 * ((2 * τ + 1) ^ 2 + 2 * ((2 * τ + 1) * τ) + (2 * (k + 4 * τ + 2) + 10 * ε * m)) ≤
      2 * (m / 2 + 20 * ε * m + 200 * τ ^ 2) := by
  have : τ * 1 ≤ τ * τ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-- Putting `M`, `M₁` and `M₂` together. -/
lemma lv_asm (hT : IsTour adj) {U W : Finset V} {H G R : V → V → Prop} {x : Finset V → ℝ}
    {τ ε z z' δ' C : ℝ} {k₀ : ℕ} {M M₁ : Finset (Finset V)} {S' : V → Bool → Finset V}
    {N : V → Finset (Finset V)} (ε0 : 0 < ε) (z0 : 0 < z) (z'0 : 0 < z')
    (hb : LvBig ε z z' k₀ (#U : ℝ)) (hτ : TauOK #U τ) (hH : Inv adj U H z τ k₀)
    (hG : GOK U H G k₀) (hW : WROK adj U H G x τ z ε δ' W R) (hM : MOK adj U W G R C M)
    (hM₁ : M1OK adj U W G R τ M M₁)
    (s4 : (∑ v ∈ U \ W, ∑ s : Bool, #(SS adj U W G τ M M₁ v s \ S' v s) : ℝ) ≤
      2 * (k₀ + 4 * τ + 2) + 10 * ε * #U)
    (hN : LvN adj (U \ W) W H (fun v => S' v true ∪ S' v false) N)
    (inT : ∀ v w, w ∈ S' v true ∪ S' v false → G v w ∧ ¬ Cov M v w ∧ ¬ Cov M₁ v w)
    (n4 : ∀ w ∈ W, ∀ u ∈ W, ∀ s,
      (#{w' ∈ nb adj W s u | w ≠ w' ∧ ∃ v ∈ U \ W, {w, w'} ∈ N v} : ℝ) ≤
        (#U : ℝ) ^ (-ea / 4) * #(nb adj W s u) + (#U : ℝ) ^ (1 / 10 : ℝ))
    (n5 : ∀ X ⊆ W, ∀ Z ⊆ W, k₀ ≤ #X → k₀ ≤ #Z →
      (#{p ∈ X ×ˢ Z | p.1 ≠ p.2 ∧ ∃ v ∈ U \ W, {p.1, p.2} ∈ N v} : ℝ) ≤ z' * #X * #Z) :
    ∃ W ⊆ U, ∃ D : Finset (Finset V), rho #U * #U / 2 ≤ #W ∧ (#W : ℝ) ≤ 2 * rho #U * #U ∧
      IsPack adj U D ∧ (∀ x y, Cov D x y → ¬ H x y) ∧ ¬ DistLT adj W (δ' * #W ^ 2) ∧
      Inv adj W (fun x y => H x y ∨ Cov D x y) (z + z') τ k₀ ∧
      (#{p ∈ U ×ˢ U | p.1 ≠ p.2 ∧ ¬ (p.1 ∈ W ∧ p.2 ∈ W) ∧ ¬ H p.1 p.2 ∧ ¬ Cov D p.1 p.2} : ℝ) ≤
        2 * ((#U : ℝ) / 2 + 20 * ε * #U + 200 * τ ^ 2) := by
  have τ1 : (k₀ : ℝ) + 1 ≤ τ := hb.b8.trans hτ.1
  have τ0 : 0 ≤ τ := by have : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _; linarith
  obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = lvM (U \ W) N := ⟨_, rfl⟩
  have p2 : IsPack adj U M₂ := hM₂ ▸ hN.pack sdiff_subset hW.sub
  have cv : ∀ x y, Cov M₂ x y → (x ∈ W ∧ y ∈ W ∧ ∃ v ∈ U \ W, {x, y} ∈ N v) ∨
      (x ∈ U \ W ∧ y ∈ S' x true ∪ S' x false) ∨ (y ∈ U \ W ∧ x ∈ S' y true ∪ S' y false) :=
    fun x y h => hN.cov (hM₂ ▸ h)
  have p1 := (hM.pack.union hT hM₁.pack fun x y a b => (hM₁.cov x y b).2.1 a).1
  have nW : ∀ x y, Cov (M ∪ M₁) x y → G x y ∧ ¬ (x ∈ W ∧ y ∈ W) := by
    intro x y h
    rcases cov_union.1 h with h | h
    · exact ⟨(hM.cov x y h).1, (hM.cov x y h).2.1⟩
    · exact ⟨(hM₁.cov x y h).1, (hM₁.cov x y h).2.2.1⟩
  have p3 := (p1.union hT p2 fun x y a b => by
    rcases cv x y b with ⟨c, d, -⟩ | ⟨-, c⟩ | ⟨-, c⟩
    · exact (nW x y a).2 ⟨c, d⟩
    · exact (cov_union.1 a).elim (inT x y c).2.1 (inT x y c).2.2
    · exact (cov_union.1 a.symm).elim (inT y x c).2.1 (inT y x c).2.2).1
  refine ⟨W, hW.sub, M ∪ M₁ ∪ M₂, hW.size.1, hW.size.2, p3, ?_, hW.far, ?_, ?_⟩
  · intro x y h
    rcases cov_union.1 h with h' | h'
    · exact (hG.sub x y (nW x y h').1).2.2.2
    · rcases cv x y h' with ⟨-, -, v, hv, e⟩ | ⟨-, c⟩ | ⟨-, c⟩
      · exact hN.nH hH.symm hv h.1 e
      · exact (hG.sub x y (inT x y c).1).2.2.2
      · exact fun q => (hG.sub y x (inT y x c).1).2.2.2 (hH.symm _ _ q)
  · refine lv_inv (fun x y => ∃ v ∈ U \ W, {x, y} ∈ N v) z0 z'0 hb hτ hH hW
      (fun _ _ h => h.symm) (fun _ h => h.1 rfl) ?_ ?_ ?_
    · intro x hx y hy h
      refine ⟨h.1, ?_⟩
      rcases cov_union.1 h with h | h
      · exact absurd ⟨hx, hy⟩ (nW x y h).2
      · rcases cv x y h with ⟨-, -, c⟩ | ⟨c, -⟩ | ⟨c, -⟩
        · exact c
        · exact absurd hx (mem_sdiff.1 c).2
        · exact absurd hy (mem_sdiff.1 c).2
    · intro w hw u hu s
      convert n4 w hw u hu s
    · intro X hX Z hZ a b
      convert n5 X hX Z hZ a b
  · have hc : ∀ v ∈ U \ W, ∀ s, ∀ w ∈ S' v s, Cov M₂ v w := by
      intro v hv s w h
      rw [hM₂]
      refine hN.cov_of hv ?_
      cases s
      · exact mem_union_right _ h
      · exact mem_union_left _ h
    have e := lv_arith (k := (k₀ : ℝ)) (m := (#U : ℝ)) (ε := ε) (Nat.cast_nonneg _) τ1
      (by positivity)
    have f := lv_count hT τ0 hG hH.symm hM₁ S' hc s4
    exact f.trans e

/-- The Level Lemma. -/
theorem level (h2 : FracLevelStmt) (h3 : WRStmt) (h4 : StageStmt) (h5 : Step5Stmt)
    (h6 : Step6Stmt) (h7 : Step7Stmt) (h8 : InsideStmt) : LevelStmt := by
  intro δ ε δ0 δ1 ε0 ε1
  obtain ⟨δ', δ'0, δ'1, h3⟩ := h3 δ δ0 δ1
  obtain ⟨ζ, B, ζ0, B0, h2⟩ := h2 δ δ0 δ1
  obtain ⟨C, C0, m4, h4⟩ := h4 B B0
  refine ⟨δ', δ'0, δ'1, min ζ (min (ε ^ 2 / 1000) (1 / 1000)), by positivity, ?_⟩
  intro z z' z0 z'0 hzz
  have hz1 : z ≤ ζ := by linarith [min_le_left ζ (min (ε ^ 2 / 1000) (1 / 1000))]
  have hz2 : z ≤ min (ε ^ 2 / 1000) (1 / 1000) := by
    linarith [min_le_right ζ (min (ε ^ 2 / 1000) (1 / 1000))]
  obtain ⟨k8, h8⟩ := h8 ((ε ^ 2 / 16) ^ 2 / 200 / 18) z' (by positivity) z'0
  refine ⟨max k8 ⌈1 / ζ⌉₊, fun k₀ hk => ?_⟩
  obtain ⟨m8, h8⟩ := h8 k₀ ((le_max_left _ _).trans hk)
  obtain ⟨m2, h2⟩ := h2 z k₀ z0 hz1
    ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk))
  obtain ⟨m3, h3⟩ := h3 ε z B k₀ ε0 ε1 z0 (hz2.trans (min_le_left _ _))
  obtain ⟨m5, h5⟩ := h5 C C0
  obtain ⟨m6, h6⟩ := h6 C ε z C0 ε0 ε1 z0 (hz2.trans (min_le_right _ _))
  obtain ⟨m7, h7⟩ := h7 ε ε0 ε1
  obtain ⟨m9, h9⟩ := lv_big (ε := ε) k₀ ε0 z0 z'0
  refine ⟨2 + m2 + m3 + m4 + m5 + m6 + m7 + m8 + m9, ?_⟩
  intro V adj H U τ hT hm hτ hH hfar
  obtain ⟨G, x, hG, hx⟩ := h2 V adj H U τ hT (by omega) hτ hH hfar
  obtain ⟨W, R, hW⟩ := h3 V adj H G U x τ hT (by omega) hτ hH hfar hG hx
  obtain ⟨M, hM⟩ := h4 V adj H G R U W x τ z ε δ' k₀ hT (by omega) hG hx hW
  obtain ⟨M₁, hM₁⟩ := h5 V adj H G R U W x τ z ε δ' k₀ M hT (by omega) hτ hG hW hM
  have hS := h6 V adj H G R U W x τ δ' k₀ M M₁ hT (by omega) hτ hG hW hM hM₁
  obtain ⟨S', s1, s2, s3, s4⟩ := h7 V adj H G R U W τ C k₀ M M₁ hT (by omega) hτ hW.sub hG hM hM₁
  have hb := h9 #U (by omega)
  have he : ∀ v s, ¬ τ ≤ #(nb adj U s v) → SS adj U W G τ M M₁ v s = ∅ := by
    intro v s h; unfold SS; rw [if_neg h]
  have sz := fun v hv s => lv_sizes hb hτ hS he s1 s2 (v := v) hv s
  have sz2 : ∀ v ∈ U \ W, ∀ s, S' v s = ∅ ∨ (#(SS adj U W G τ M M₁ v s) : ℝ) ≤ 2 * #(S' v s) :=
    fun v hv s => (sz v hv s).imp id And.right
  have inS : ∀ v s w, w ∈ S' v s → w ∈ nb adj W s v ∧ G v w ∧ ¬ Cov M v w ∧ ¬ Cov M₁ v w :=
    fun v s w h => (lv_mem_SS.1 (s1 v s h)).2
  have sW : ∀ v s, S' v s ⊆ W := fun v s w h => lv_nb_sub W s v (inS v s w h).1
  obtain ⟨N, n1, n2, n3, n4, n5⟩ := h8 V #U W (U \ W) H S'
    (fun v => {p ∈ S' v false ×ˢ S' v true | adj p.1 p.2 ∧ ¬ H p.1 p.2})
    ((W ×ˢ (univ : Finset Bool)).image fun p => nb adj W p.2 p.1) (by omega)
    (card_le_card hW.sub) (card_le_card sdiff_subset)
    (by
      refine card_image_le.trans ?_
      rw [card_product, card_univ, Fintype.card_bool]
      have a := card_le_card hW.sub
      have b : 2 ≤ #U := by omega
      calc #W * 2 ≤ #U * #U := Nat.mul_le_mul a b
        _ ≤ #U * #U * #U := Nat.le_mul_of_pos_right _ (by omega)
        _ = #U ^ 3 := by ring)
    (by
      intro Y hY
      obtain ⟨p, -, rfl⟩ := mem_image.1 hY
      exact lv_nb_sub W _ _)
    hH.symm (fun v hv s => ⟨sW v s, (sz v hv s).imp id And.left⟩)
    (fun v _ => disjoint_left.2 fun w a b =>
      hT.asymm (lv_mem_t.1 (inS v _ w a).1).2 (lv_mem_f.1 (inS v _ w b).1).2)
    (lv_ovl hS s1 sz2) (lv_hdeg hS s1 sz2)
    (fun v hv => (s3 v hv).imp id fun ⟨a, b, c⟩ =>
      have q := lv_cross ε0 hb hτ hS s1 s2 hv c
      ⟨a, b, q.1, filter_subset _ _, fun p hp => (mem_filter.1 hp).2.2, q.2⟩)
  have hN : LvN adj (U \ W) W H (fun v => S' v true ∪ S' v false) N := by
    refine ⟨fun v hv => (mem_sdiff.1 hv).2, fun v _ => union_subset (sW v _) (sW v _), ?_, n2, n3⟩
    intro v hv e hev
    obtain ⟨w, w', nw, rfl, nH, h⟩ := n1 v hv e hev
    refine ⟨w, w', nw, rfl, nH, ?_⟩
    rcases h with ⟨s, a, b⟩ | h
    · cases s
      · exact ⟨mem_union_right _ a, mem_union_right _ b,
          hT.tr_in (lv_mem_f.1 (inS v _ w a).1).2 (lv_mem_f.1 (inS v _ w' b).1).2 nw⟩
      · exact ⟨mem_union_left _ a, mem_union_left _ b,
          hT.tr_out (lv_mem_t.1 (inS v _ w a).1).2 (lv_mem_t.1 (inS v _ w' b).1).2 nw⟩
    · obtain ⟨h, ad, -⟩ := mem_filter.1 h
      obtain ⟨a, b⟩ := mem_product.1 h
      exact ⟨mem_union_right _ a, mem_union_left _ b, w, v, w', (lv_mem_f.1 (inS v _ w a).1).2,
        (lv_mem_t.1 (inS v _ w' b).1).2, ad, insert_comm _ _ _⟩
  have inT : ∀ v w, w ∈ S' v true ∪ S' v false → G v w ∧ ¬ Cov M v w ∧ ¬ Cov M₁ v w := by
    intro v w h
    rcases mem_union.1 h with h | h
    · exact (inS v _ w h).2
    · exact (inS v _ w h).2
  exact lv_asm hT ε0 z0 z'0 hb hτ hH hG hW hM hM₁ s4 hN inT
    (fun w hw u hu s => n4 w hw _ (mem_image.2 ⟨(u, s), mem_product.2 ⟨hu, mem_univ _⟩, rfl⟩)) n5

end LargeN
