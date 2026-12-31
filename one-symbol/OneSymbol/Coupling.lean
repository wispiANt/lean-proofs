module
public import OneSymbol.Protection

@[expose] public noncomputable section
namespace OneSymbol
open Finset

variable {n L : ℕ} {p : ℝ} {K : Type} [Field K] {E : Submodule K (Coeff K n)}
  {S T P Q : Sites n}

def Often (p : ℝ) (event : Sites n → Prop) : Prop :=
  ∃ f : Sites n → ℝ, (∀ W, 0 ≤ f W) ∧ avg p f ≤ 1/10 ∧ ∀ W, f W < 1 → event W

def Small (p : ℝ) (L : ℕ) (S P : Sites n) : Prop :=
  S.card * p ≤ (L : ℝ)/10 ∧ P.card * p ≤ 1/10

theorem sample (hp : 0 ≤ p) (hp1 : p ≤ 1) (hl : 10 ≤ L)
    (hs : Small p L S P) (f g : Sites n → ℝ) (hf : ∀ W, 0 ≤ f W)
    (hg : ∀ W, 0 ≤ g W) (hcost : avg p f + avg p g ≤ 7/10) :
    ∃ W, f W < 1 ∧ g W < 1 ∧ (S ∩ W).card ≤ L ∧ Disjoint P W := by
  have hl' : (10:ℝ) ≤ L := by exact_mod_cast hl
  have hl0 : (0:ℝ) < L := by linarith
  let c := fun W => f W + g W + ((S ∩ W).card : ℝ) / L + ((P ∩ W).card : ℝ)
  have he : avg p c < 1 := by
    unfold c
    rw [avg_add,avg_add,avg_add,avg_div,avg_inter,avg_inter]
    have hs' : (S.card : ℝ) * p / L ≤ 1/10 := (div_le_iff₀ hl0).mpr (by linarith [hs.1])
    linarith [hs.2]
  obtain ⟨W,hw⟩ := avg_exists hp hp1 he
  unfold c at hw
  have ha : 0 ≤ ((S ∩ W).card : ℝ)/L := by positivity
  have hb : 0 ≤ ((P ∩ W).card : ℝ) := by positivity
  have hc := hf W
  have hd := hg W
  refine ⟨W,by linarith,by linarith,?_,?_⟩
  · have h : ((S ∩ W).card : ℝ)/L < 1 := by linarith
    rw [div_lt_iff₀ hl0,one_mul] at h
    exact_mod_cast h.le
  · have h : ((P ∩ W).card : ℝ) < 1 := by linarith
    have h' : (P ∩ W).card < 1 := by exact_mod_cast h
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

def First (E : Submodule K (Coeff K n)) (p : ℝ) (L : ℕ) (S P : Sites n) :=
  Often p (fun W => ∃ C ⊆ P ∪ W, Protected E p L S C P)

def Second (E : Submodule K (Coeff K n)) (p : ℝ) (T Q : Sites n) :=
  Often (p * (1-p)) (fun W => ∃ D ⊆ Q ∪ W, Witness E T (T ∪ D))

/-- Reserve W for the first piece. The second piece can use V minus W.
The larger test S intersect V keeps the exclusion law independent of W. -/
theorem intersect_pieces (hp : 0 ≤ p) (hp1 : p ≤ 1) (hl : 10 ≤ L)
    (hs : Small p L S P) (ht : Small p L T Q) (one : First E p L S P)
    (two : Second E p T Q) : ¬ Disjoint (S ∪ P) (T ∪ Q) := by
  intro dis
  obtain ⟨f,hf,hfavg,first⟩ := one
  obtain ⟨g,hg,hgavg,second⟩ := two
  let r := fun W => avg p (fun V => g (V \ W))
  have hr : ∀ W, 0 ≤ r W := fun W => sum_nonneg fun V _ =>
    mul_nonneg (SpreadLemma.biasedW_nonneg hp hp1 V) (hg _)
  have hra : avg p r ≤ 1/10 := by unfold r; rw [avg_sdiff]; exact hgavg
  have h2 : avg p (fun W => r W + r W) ≤ 2/10 := by rw [avg_add]; linarith
  obtain ⟨W,hfW,hrW,hTW,hQW⟩ := sample hp hp1 hl ht f (fun W => r W + r W)
    hf (fun W => add_nonneg (hr W) (hr W)) (by linarith)
  obtain ⟨C,hC,hprot⟩ := first W hfW
  have hpt : Disjoint P T := (dis.mono_left subset_union_right).mono_right subset_union_left
  have hst : Disjoint S T := (dis.mono_left subset_union_left).mono_right subset_union_left
  have hct : C ∩ T ⊆ T ∩ W := by
    intro i hi
    obtain ⟨hc,ht'⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨ht',(mem_union.mp (hC hc)).resolve_left (disjoint_right.mp hpt ht')⟩
  obtain ⟨c,hc,hca,he⟩ := hprot T hst hpt ((card_le_card hct).trans hTW)
  have ha : avg p c + avg p (fun V => g (V \ W)) ≤ 7/10 := by
    change r W + r W < 1 at hrW
    change avg p c + r W ≤ _
    linarith
  obtain ⟨V,hcV,hgV,hSV,hPV⟩ := sample hp hp1 hl hs c _ hc (fun _ => hg _) ha
  obtain ⟨D,hD,hw⟩ := second _ hgV
  refine he V hcV hSV D ?_ ?_ hw
  · apply Disjoint.mono hC hD
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨(dis.mono_left subset_union_right).mono_right subset_union_right,
      hPV.mono_right sdiff_subset⟩,hQW.symm,disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx⟩
  intro i hi
  obtain ⟨hsi,hdi⟩ := mem_inter.mp hi
  exact (mem_sdiff.mp ((mem_union.mp (hD hdi)).resolve_left (fun hq =>
    disjoint_left.mp dis (mem_union_left _ hsi) (mem_union_right _ hq)))).1

end OneSymbol
