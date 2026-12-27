module

public import PachTardos.Flow

@[expose] public section

noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I E T : Finset α} {k : ℕ} {w : α → ℝ}
  {C L : Finset (Finset α)} {A B : ℝ}

omit [DecidableEq α] in
private lemma event_le {p : α → ℝ} {D : Finset α} (h : D ⊆ E)
    (hn : ∑ x ∈ E, p x = 1) (hb : ∀ x ∈ E, ∀ y ∈ E, p x ≤ A * p y) :
    (∑ x ∈ D, p x) * E.card ≤ D.card * A := by
  rw [sum_mul, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => ?_
  have ht := sum_le_sum (s := E) (fun y hy => hb x (h hx) y hy)
  rw [sum_const, nsmul_eq_mul, ← mul_sum, hn, mul_one, mul_comm] at ht
  exact ht

omit [DecidableEq α] in
private lemma event_ge {p : α → ℝ} {D : Finset α} (h : D ⊆ E)
    (hn : ∑ x ∈ E, p x = 1) (hb : ∀ x ∈ E, ∀ y ∈ E, p x ≤ A * p y) :
    (D.card : ℝ) ≤ E.card * (A * ∑ x ∈ D, p x) := by
  rw [mul_sum, mul_sum]
  calc
    _ = ∑ _x ∈ D, (1 : ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      have ht := sum_le_sum (s := E) (fun y hy => hb y hy x (h hx))
      rwa [hn, sum_const, nsmul_eq_mul] at ht

/-- A witness deletion meets every upper member. -/
def witnesses (C L : Finset (Finset α)) : Prop :=
  ∀ E ∈ C, ∀ x ∈ E, E.erase x ∉ L → ∀ F ∈ C, ¬Disjoint (E.erase x) F

def bad (E : Finset α) (L : Finset (Finset α)) :=
  E.filter fun x => E.erase x ∉ L

def exits (I T : Finset α) (C : Finset (Finset α)) :=
  (I \ T).filter fun y => insert y T ∉ C

lemma escape_count (hwit : witnesses C L) (he : E ∈ C) (hdis : Disjoint E T)
    (hne : (bad E L).Nonempty) :
    (I \ T).card - (exits I T C).card ≤ E.card - (bad E L).card := by
  have hs : (I \ T) \ exits I T C ⊆ E \ bad E L := by
    intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    have hcy : insert y T ∈ C := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hy,h⟩)
    have h (x) (hx : x ∈ bad E L) : y ∈ E.erase x := by
      obtain ⟨hx,hn⟩ := mem_filter.mp hx
      by_contra h'
      apply hwit E he x hx hn _ hcy
      refine disjoint_left.mpr fun z hz hz' => ?_
      rcases mem_insert.mp hz' with rfl | hz'
      · exact h' hz
      · exact disjoint_left.mp hdis (mem_of_mem_erase hz) hz'
    obtain ⟨x,hx⟩ := hne
    exact mem_sdiff.mpr ⟨mem_of_mem_erase (h x hx),fun hh => notMem_erase _ _ (h y hh)⟩
  rw [← card_sdiff_of_subset (show exits I T C ⊆ I \ T from filter_subset _ _),
      ← card_sdiff_of_subset (show bad E L ⊆ E from filter_subset _ _)]
  exact card_le_card hs

lemma probability_bound {r s d m x y : ℝ} (ha : 1 ≤ A) (hb0 : 0 ≤ B)
    (hd : 0 < d) (hm : d ≤ m) (hx : x ≤ d)
    (hr : r*d ≤ x*B) (hu : y ≤ m*(A*s)) (hc : m-y ≤ d-x) :
    r ≤ A*B*s := by
  have ha0 : 0 < A := by linarith
  have hm0 := hd.trans_le hm
  have hxy : x*m ≤ d*y := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hm),
      mul_le_mul_of_nonneg_left hc hd.le]
  have h : x ≤ d*(A*s) := by
    apply le_of_mul_le_mul_right _ hm0
    nlinarith only [hxy,mul_le_mul_of_nonneg_left hu hd.le]
  apply le_of_mul_le_mul_right _ hd
  nlinarith only [hr, mul_le_mul_of_nonneg_right h hb0]

lemma missDown_eq :
    missDown w I k L E = ∑ x ∈ bad E L, down w I k E x := by
  simp [missDown,bad,sum_filter]

lemma missUp_eq :
    missUp w I k C T = ∑ x ∈ exits I T C, up w I k T x := by
  simp [missUp,exits,sum_filter]

lemma local_from_bound (hw : ∀ i ∈ I, 1 ≤ w i) (hb : ∀ i ∈ I, w i ≤ A)
    (ha : 1 ≤ A) (hb0 : 0 ≤ B) (hk : 2*k+1 ≤ I.card)
    (hc : C ⊆ I.powersetCard (k+1)) (hl : L ⊆ I.powersetCard k)
    (hwit : witnesses C L) (he : E ∈ C) (ht : T ∈ L) (hdis : Disjoint E T)
    (hu : missDown w I k L E * E.card ≤ (bad E L).card * B) :
    missDown w I k L E ≤ A*B*missUp w I k C T := by
  have hE := (mem_powersetCard.mp (hc he)).2
  obtain ⟨hT,hkT⟩ := mem_powersetCard.mp (hl ht)
  have hM := card_sdiff_of_subset hT
  have hD : bad E L ⊆ E := filter_subset _ _
  have hF : exits I T C ⊆ I \ T := filter_subset _ _
  rw [missDown_eq,missUp_eq]
  have hs : 0 ≤ ∑ x ∈ exits I T C, up w I k T x :=
    sum_nonneg fun _ hx => (up_pos hw (hl ht) (hF hx)).le
  rcases (bad E L).eq_empty_or_nonempty with h0 | hne
  · rw [h0,sum_empty]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hs
  have h2 := event_ge hF (up_one hw (by omega) (hl ht)) (fun _ hx _ hy => up_le hw hb (hl ht) hx hy)
  have h3 := escape_count (I := I) hwit he hdis hne
  have h4 := card_le_card hD
  have h5 := card_le_card hF
  rw [missDown_eq] at hu
  refine probability_bound ha hb0 ?_ ?_ ?_ hu h2 ?_
  · exact_mod_cast (show 0 < E.card by omega)
  · exact_mod_cast (show E.card ≤ (I \ T).card by omega)
  · exact_mod_cast h4
  · have hadd : ((I \ T).card : ℝ) + (bad E L).card ≤ (E.card : ℝ) + (exits I T C).card := by
      exact_mod_cast (show (I \ T).card + (bad E L).card ≤ E.card + (exits I T C).card by omega)
    linarith only [hadd]

lemma local_comparison (hw : ∀ i ∈ I, 1 ≤ w i) (hb : ∀ i ∈ I, w i ≤ A)
    (ha : 1 ≤ A) (hab : A ≤ B) (hk : 2*k+1 ≤ I.card)
    (hc : C ⊆ I.powersetCard (k+1)) (hl : L ⊆ I.powersetCard k)
    (hwit : witnesses C L) (he : E ∈ C) (ht : T ∈ L) (hdis : Disjoint E T) :
    missDown w I k L E ≤ A*B*missUp w I k C T := by
  apply local_from_bound hw hb ha (by linarith) hk hc hl hwit he ht hdis
  rw [missDown_eq]
  have hd : bad E L ⊆ E := filter_subset _ _
  exact (event_le hd (down_one hw (hc he)) (fun _ hx _ hy =>
    down_le hw hb (hc he) hx hy)).trans (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _))

/-- Projection cost from the two combinatorial properties of the pivotal
families. The expansion premise follows from the stronger B-to-A flow. -/
theorem projection (hw : ∀ i ∈ I, 1 ≤ w i) (hb : ∀ i ∈ I, w i ≤ A)
    (ha : 1 ≤ A) (hab : A ≤ B) (hk : 2*k+1 ≤ I.card)
    (hc : C ⊆ I.powersetCard (k+1)) (hl : L ⊆ I.powersetCard k)
    (hwit : witnesses C L) (hflow : expands w I k C L) :
    weight w C - A*B*weight w L ≤ max 0 (total w I (k+1) - A*B*total w I k) := by
  apply projection_of_loss hw (by omega) hc hl
  exact loss_le hw hc hl (mul_nonneg (by linarith) (by linarith)) hflow
    (fun _ he _ ht hd => local_comparison hw hb ha hab hk hc hl hwit he ht hd)
end PT.Rank
