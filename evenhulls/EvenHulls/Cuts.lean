module

public import EvenHulls.Common

@[expose] public section
noncomputable section
namespace EvenHulls
open Finset

/-- No four vertices alternate between the two components of a cut. -/
def Nonalternating (n : ℕ) (f : ℕ → Prop) : Prop :=
  ∀ i j k l, i < j → j < k → k < l → l < n →
    ¬ (f i ↔ f j) → (f i ↔ f k) → ¬ (f j ↔ f l)

/-- Rooting at the starting vertex yields ordinary, possibly empty intervals. -/
theorem cut_interval {n : ℕ} (hn : 0 < n) {f : ℕ → Prop} (hf : Nonalternating n f)
    (hzero : ¬ f 0) (hend : ¬ f n) :
    ∃ a b, a ≤ b ∧ b < n ∧ ∀ i ≤ n, f i ↔ a < i ∧ i ≤ b := by
  classical
  let s := (range n).filter f
  have hs : ∀ i, i ∈ s ↔ i < n ∧ f i := by simp [s]
  by_cases h : s.Nonempty
  · let u := s.min' h
    let v := s.max' h
    have hu : u ∈ s := min'_mem s h
    have hv : v ∈ s := max'_mem s h
    obtain ⟨_, hfu⟩ := (hs u).mp hu
    obtain ⟨hvn, hfv⟩ := (hs v).mp hv
    have huv : u ≤ v := le_max' s u hu
    have hpos : u ≠ 0 := fun he => hzero (he ▸ hfu)
    refine ⟨u-1, v, by omega, hvn, ?_⟩
    intro i hi
    constructor
    · intro fi
      have hin : i ≠ n := fun he => hend (he ▸ fi)
      have him := (hs i).mpr ⟨by omega, fi⟩
      have hui : u ≤ i := min'_le s i him
      exact ⟨by omega, le_max' s i him⟩
    · rintro ⟨h1,h2⟩
      by_contra fi
      have hne : i ≠ u := fun he => fi (he.symm ▸ hfu)
      have hne' : i ≠ v := fun he => fi (he.symm ▸ hfv)
      exact hf 0 u i v (by omega) (by omega) (by omega) hvn
        (fun he => hzero (he.mpr hfu)) (iff_of_false hzero fi) (iff_of_true hfu hfv)
  · refine ⟨0, 0, le_rfl, hn, ?_⟩
    intro i hi
    have hfi : ¬ f i := by
      intro fi
      have hin : i ≠ n := fun he => hend (he ▸ fi)
      exact h ⟨i, (hs i).mpr ⟨by omega, fi⟩⟩
    simp [hfi]
    omega

def LaminarCuts (n : ℕ) (f g : ℕ → Prop) : Prop :=
  (∀ i < n, f i → g i) ∨ (∀ i < n, g i → f i) ∨ (∀ i < n, f i → ¬ g i)

theorem cuts_no_cross {n a b c d : ℕ} {f g : ℕ → Prop}
    (hb : b < n) (hd : d < n)
    (hf : ∀ i ≤ n, f i ↔ a < i ∧ i ≤ b)
    (hg : ∀ i ≤ n, g i ↔ c < i ∧ i ≤ d)
    (hl : LaminarCuts n f g) : ¬ (a < c ∧ c < b ∧ b < d) := by
  rintro ⟨hac,hcb,hbd⟩
  rcases hl with h | h | h
  · have := (hg c (by omega)).mp (h c (by omega) ((hf c (by omega)).mpr ⟨hac,hcb.le⟩))
    omega
  · have := (hf d hd.le).mp (h d hd ((hg d hd.le).mpr ⟨by omega, le_rfl⟩))
    omega
  · exact h b hb ((hf b hb.le).mpr ⟨by omega, le_rfl⟩) ((hg b hb.le).mpr ⟨hcb,hbd.le⟩)

theorem cut_jump {a b i : ℕ} (hab : a ≤ b) (v : Point) :
    (if a < i+1 ∧ i+1 ≤ b then v else 0) - (if a < i ∧ i ≤ b then v else 0) =
    (if i = a then v else 0) - (if i = b then v else 0) := by
  split_ifs <;> first | omega | simp


/-- Simultaneously label all tree edges. Equal endpoints encode unused edges. -/
theorem gap_decomposition {E : Type*} [Fintype E] {n : ℕ} (hn : 0 < n)
    (f : E → ℕ → Prop) [∀ e, DecidablePred (f e)]
    (v : E → Point) (x : ℕ → Point)
    (hroot : ∀ e, ¬f e 0) (hend : ∀ e, ¬f e n)
    (halt : ∀ e, Nonalternating n (f e))
    (hlam : ∀ e t, LaminarCuts n (f e) (f t))
    (hx : ∀ i ≤ n, x i = x 0 + ∑ e, if f e i then v e else 0) :
    ∃ a b : E → ℕ, (∀ e, a e ≤ b e ∧ b e < n) ∧
      (∀ e t, a e ≠ a t → a e ≠ b t → b e ≠ a t → b e ≠ b t →
        (a e < a t ∧ a t < b e ↔ a e < b t ∧ b t < b e)) ∧
      ∀ i < n, x (i+1) - x i =
        ∑ e, ((if i = a e then v e else 0) - (if i = b e then v e else 0)) := by
  choose a b h using fun e => cut_interval hn (halt e) (hroot e) (hend e)
  refine ⟨a,b,fun e => ⟨(h e).1,(h e).2.1⟩,?_,?_⟩
  · have nc := fun e t => cuts_no_cross (h e).2.1 (h t).2.1 (h e).2.2 (h t).2.2 (hlam e t)
    intro e t h1 h2 h3 h4
    have := nc e t
    have := nc t e
    have := (h e).1
    have := (h t).1
    omega
  · intro i hi
    rw [hx (i+1) hi, hx i hi.le, add_sub_add_left_eq_sub, ← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro e _
    simp only [(h e).2.2 (i+1) hi, (h e).2.2 i hi.le]
    exact cut_jump (h e).1 (v e)

theorem gap_det_prefix (x d : ℕ → Point) (z : Point) (n : ℕ)
    (hd : ∀ i < n, d i = x (i+1) - x i) :
    ∑ j ∈ range n, det (d j) z = det (x n) z - det (x 0) z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih (fun i hi => hd i (by omega)), hd n (by omega)]
    simp [det]
    ring

theorem gap_shoelace_open (x d : ℕ → Point) (n : ℕ)
    (hd : ∀ i < n, d i = x (i+1) - x i) :
    (∑ i ∈ range n, det (x i) (x (i+1))) =
      (∑ i ∈ range n, ∑ j ∈ range i, det (d j) (d i)) + det (x 0) (x n) := by
  induction n with
  | zero => simp [det, mul_comm]
  | succ n ih =>
    have h : ∀ i < n, d i = x (i+1) - x i := fun i hi => hd i (by omega)
    rw [sum_range_succ, sum_range_succ, ih h, gap_det_prefix x d (d n) n h, hd n (by omega)]
    simp [det]
    ring

theorem gap_shoelace (x d : ℕ → Point) (n : ℕ) (hc : x n = x 0)
    (hd : ∀ i < n, d i = x (i+1) - x i) :
    (∑ i ∈ range n, det (x i) (x (i+1))) =
      ∑ i ∈ range n, ∑ j ∈ range i, det (d j) (d i) := by
  rw [gap_shoelace_open x d n hd, hc]
  simp [det, mul_comm]

end EvenHulls

