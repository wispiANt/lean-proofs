module
public import ExtentGap.Code

noncomputable section
@[expose] public section
open Classical Finset Module
namespace ExtentGap.Inc
variable {ι : Type} [Fintype ι] {p : ℕ}

def orth (A : BCode ι) : BCode ι where
  carrier := {x | ∀ y ∈ A, ∑ i, x i * y i = 0}
  zero_mem' _ _ := by simp
  add_mem' {x y} hx hy u hu := by
    simp only [Pi.add_apply,add_mul,sum_add_distrib,hx u hu,hy u hu,add_zero]
  smul_mem' a x hx u hu := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,hx u hu,mul_zero]

theorem orth_dim (A : BCode ι) : dim (orth A) + dim A ≤ Fintype.card ι := by
  obtain ⟨I,hi,_,he⟩ := info_basis A
  have h : Determines (orth A) Iᶜ univ := by
    intro x hx h0 i _
    obtain ⟨y,hy,hy'⟩ := hi (fun j => if j = i then 1 else 0)
    by_cases h' : i ∈ I
    · have hh := hx y hy
      rw [sum_eq_single i] at hh
      · simpa [hy' i h'] using hh
      · intro j _ hj
        by_cases h : j ∈ I
        · simp [hy' j h,hj]
        · simp [h0 j (mem_compl.mpr h)]
      · simp
    · exact h0 i (mem_compl.mpr h')
  have hh := det_le h
  rw [card_compl,he] at hh
  have := dim_le_card A
  omega

/-- Columns compatible with the previous equations and a fixed surviving space. -/
def admissible (W L : BCode ι) : BCode ι where
  carrier := {x | x ∈ orth W ∧ ∀ y ∈ L, x*y ∈ W}
  zero_mem' := ⟨(orth W).zero_mem, fun _ _ => by simp⟩
  add_mem' {x y} hx hy := ⟨(orth W).add_mem hx.1 hy.1,fun z hz => by
    rw [add_mul]; exact W.add_mem (hx.2 z hz) (hy.2 z hz)⟩
  smul_mem' a x hx := ⟨(orth W).smul_mem a hx.1,fun z hz => by
    rw [smul_mul_assoc]; exact W.smul_mem _ (hx.2 z hz)⟩

theorem product_le {B W L : BCode ι} (hb : B ≤ admissible W L) : B * L ≤ W :=
  Submodule.mul_le.mpr fun _ hx _ hy => (hb hx).2 _ hy

theorem orth_product {B W L : BCode ι} (hb : B ≤ admissible W L) :
    ∀ x ∈ B*L, ∀ y ∈ B, ∑ i, x i * y i = 0 := by
  intro x hx y hy
  simp_rw [mul_comm (x _)]
  exact (hb hy).1 x (product_le hb hx)

/-- Killing a coordinate set costs at most one dimension per coordinate. -/
theorem shorten_dim (B : BCode ι) (I : Finset ι) :
    dim B ≤ dim (B ⊓ (project I).ker) + I.card := by
  have h := ((project I).domRestrict B).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq B, Submodule.map_comap_subtype] at h
  have hi := dim_le_card (B.map (project I))
  rw [Fintype.card_coe] at hi
  unfold dim at hi ⊢
  omega

omit [Fintype ι] in
theorem separate {L : BCode ι} {i j : ι} (hj : ∃ l ∈ L, l j = 1)
    (hd : ¬ ∀ l ∈ L, l i = l j) : ∃ l ∈ L, l i = 0 ∧ l j = 1 := by
  obtain ⟨u,hu,he⟩ := hj
  push Not at hd
  obtain ⟨v,hv,hne⟩ := hd
  rcases two_values (u i) with h|h
  · exact ⟨u,hu,h,he⟩
  rcases two_values (v i) with h₁|h₁
  · exact ⟨v,hv,h₁,(two_values (v j)).resolve_left (fun e => hne (h₁.trans e.symm))⟩
  have h₂ := (two_values (v j)).resolve_right (fun e => hne (h₁.trans e.symm))
  exact ⟨u-v,L.sub_mem hu hv,by simp [h,h₁],by simp [he,h₂]⟩

end ExtentGap.Inc
