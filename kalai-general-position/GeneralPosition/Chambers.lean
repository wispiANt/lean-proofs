module

public import GeneralPosition.Statements

@[expose] public section

/-! A finite hyperplane arrangement. Split a move whenever two independent
forms change sign. Proportional forms need never be separated. -/
open Filter Topology
namespace Cascade.Chambers
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V]
  (L : I → V →ₗ[ℝ] ℝ)

def Regular (x : V) := ∀ i, L i x ≠ 0

def Same (a b : ℝ) := 0 < a ↔ 0 < b

lemma perturb (x v : V) :
    ∃ z : V, (∀ i, L i x ≠ 0 → L i z ≠ 0 ∧ Same (L i x) (L i z)) ∧
      (∀ i, L i x = 0 → L i v ≠ 0 → L i z ≠ 0 ∧ Same (L i v) (L i z)) ∧
      (∀ i, L i x = 0 → L i v = 0 → L i z = 0) := by
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, L i x ≠ 0 →
      L i x + t * L i v ≠ 0 ∧ Same (L i x) (L i x + t * L i v) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : L i x = 0
    · simp [hi]
    have hc : ContinuousAt (fun t : ℝ => L i x + t * L i v) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    rcases lt_or_gt_of_ne hi with h | h
    · have he := hc.eventually_lt (continuousAt_const (y := (0:ℝ))) (by simpa using h)
      filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
      exact fun _ => ⟨ht.ne, iff_of_false h.not_gt ht.not_gt⟩
    · have he := (continuousAt_const (y := (0:ℝ))).eventually_lt hc (by simpa using h)
      filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
      exact fun _ => ⟨ht.ne', iff_of_true h ht⟩
  obtain ⟨t,ht,ha⟩ := (eventually_mem_nhdsWithin.and h).exists
  change 0 < t at ht
  refine ⟨x + t • v, by simpa [map_add,map_smul] using ha, ?_, fun i hi hv => by simp [hi,hv]⟩
  intro i hi hv
  simp only [map_add, map_smul, smul_eq_mul, hi, zero_add, Same]
  exact ⟨mul_ne_zero ht.ne' hv, (mul_pos_iff_of_pos_left ht).symm⟩

theorem regularize {x : V} (hx : Regular L x) (p : V) :
    ∃ z, Regular L z ∧ ∀ i, L i p ≠ 0 → Same (L i p) (L i z) := by
  obtain ⟨z,h,h',_⟩ := perturb L p x
  refine ⟨z,fun i => ?_,fun i hi => (h i hi).2⟩
  by_cases he : L i p = 0
  · exact (h' i he (hx i)).1
  exact (h i he).1

lemma between {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : ¬ Same a b) :
    ∃ t : ℝ, 0 < t ∧ a + t*b = 0 := by
  refine ⟨-a/b,?_,by rw [div_mul_cancel₀ _ hb, add_neg_cancel]⟩
  rcases ha.lt_or_gt with h1|h1 <;> rcases hb.lt_or_gt with h2|h2
  · exact (h (iff_of_false h1.not_gt h2.not_gt)).elim
  · exact div_pos (neg_pos.mpr h1) h2
  · exact div_pos_of_neg_of_neg (neg_neg_of_pos h1) h2
  · exact (h (iff_of_true h1 h2)).elim

lemma keep {a b t : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : Same a b) (ht : 0 < t) :
    a+t*b ≠ 0 ∧ Same a (a+t*b) := by
  rcases ha.lt_or_gt with h1|h1
  · have h2 := lt_of_le_of_ne (le_of_not_gt (mt h.mpr h1.not_gt)) hb
    have h3 := add_neg h1 (mul_neg_of_pos_of_neg ht h2)
    exact ⟨h3.ne, iff_of_false h1.not_gt h3.not_gt⟩
  have h3 := add_pos h1 (mul_pos ht (h.mp h1))
  exact ⟨h3.ne', iff_of_true h1 h3⟩

noncomputable def changes (x y : V) : Finset I := by
  classical
  exact Finset.univ.filter fun i => ¬ Same (L i x) (L i y)

lemma mem_changes (x y : V) (i : I) :
    i ∈ changes L x y ↔ ¬ Same (L i x) (L i y) := by
  classical
  simp [changes]

/-- Two simultaneous sign changes can be separated if one of the forms
is nonzero at some point of the other's kernel. -/
lemma split {x y : V} (hx : Regular L x) (hy : Regular L y)
    {i j : I} (hi : i ∈ changes L x y) (hj : j ∈ changes L x y)
    {v : V} (hvi : L i v = 0) (hvj : L j v ≠ 0) :
    ∃ z, Regular L z ∧ changes L x z ⊂ changes L x y ∧ changes L z y ⊂ changes L x y := by
  classical
  obtain ⟨t,ht,he⟩ := between (hx i) (hy i) ((mem_changes L x y i).mp hi)
  let p := x + t • y
  have hpi : L i p = 0 := by simpa [p] using he
  obtain ⟨q,hq,hq',hzero⟩ := perturb L p v
  have hqi := hzero i hpi hvi
  have hqj : L j q ≠ 0 := by
    by_cases h : L j p = 0
    · exact (hq' j h hvj).1
    exact (hq j h).1
  have hagree (k) (hk : Same (L k x) (L k y)) : L k q ≠ 0 ∧ Same (L k x) (L k q) := by
    have hh : L k p ≠ 0 ∧ Same (L k x) (L k p) := by
      simpa [p] using keep (hx k) (hy k) hk ht
    exact ⟨(hq k hh.1).1, hh.2.trans (hq k hh.1).2⟩
  have finish (w : V) (hw : Regular L w) :
      ∃ z, Regular L z ∧ changes L x z ⊆ changes L x y ∧ changes L z y ⊆ changes L x y ∧
        Same (L j q) (L j z) ∧ Same (L i w) (L i z) := by
    obtain ⟨z,h,h',_⟩ := perturb L q w
    have hz (k) : L k z ≠ 0 := by
      by_cases hn : L k q = 0
      · exact (h' k hn (hw k)).1
      exact (h k hn).1
    have hs (k) (hk : Same (L k x) (L k y)) : Same (L k x) (L k z) :=
      (hagree k hk).2.trans (h k (hagree k hk).1).2
    refine ⟨z,hz,?_,?_,(h j hqj).2,(h' i hqi (hw i)).2⟩
    · intro k hk
      exact (mem_changes ..).mpr fun ha => (mem_changes ..).mp hk (hs k ha)
    · intro k hk
      exact (mem_changes ..).mpr fun ha => (mem_changes ..).mp hk ((hs k ha).symm.trans ha)
  by_cases h : Same (L j x) (L j q)
  · obtain ⟨z,hz,h1,h2,h3,h4⟩ := finish y hy
    exact ⟨z,hz,⟨h1,fun hs => (mem_changes ..).mp (hs hj) (h.trans h3)⟩,
      ⟨h2,fun hs => (mem_changes ..).mp (hs hi) h4.symm⟩⟩
  · obtain ⟨z,hz,h1,h2,h3,h4⟩ := finish x hx
    have ha : Same (L j q) (L j y) := by
      rw [mem_changes] at hj
      unfold Same at *
      tauto
    exact ⟨z,hz,⟨h1,fun hs => (mem_changes ..).mp (hs hi) h4⟩,
      ⟨h2,fun hs => (mem_changes ..).mp (hs hj) (h3.symm.trans ha)⟩⟩

def Adjacent (x y : V) :=
  ∀ i ∈ changes L x y, ∀ j ∈ changes L x y, ∀ v, L i v = 0 → L j v = 0

theorem constant_of_adjacent {B : Type} (f : V → B)
    (step : ∀ x y, Regular L x → Regular L y → Adjacent L x y → f x = f y)
    (x y : V) (hx : Regular L x) (hy : Regular L y) : f x = f y := by
  suffices ∀ n : ℕ, ∀ x y, Regular L x → Regular L y →
      (changes L x y).card < n → f x = f y from this _ x y hx hy (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro a b ha hb hc
    by_cases h : Adjacent L a b
    · exact step a b ha hb h
    unfold Adjacent at h
    push Not at h
    obtain ⟨i,hi,j,hj,v,hvi,hvj⟩ := h
    obtain ⟨z,hz,h1,h2⟩ := split L ha hb hi hj hvi hvj
    exact (ih a z ha hz ((Finset.card_lt_card h1).trans_le (Nat.le_of_lt_succ hc))).trans
      (ih z b hz hb ((Finset.card_lt_card h2).trans_le (Nat.le_of_lt_succ hc)))

end Cascade.Chambers
