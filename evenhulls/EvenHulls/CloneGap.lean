module

public import EvenHulls.Clone

@[expose] public section
noncomputable section
namespace EvenHulls
open Finset
variable {ι : Type*}

def gapAtom (a b : ℕ) (v : Point) (i : ℕ) : Point :=
  (if i = a then v else 0) - (if i = b then v else 0)

def gapCross (n : ℕ) (u v : ℕ → Point) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range i, det (u j) (v i)

def gapKernel (n : ℕ) (u v : ℕ → Point) : ℝ :=
  (gapCross n u v + gapCross n v u) / 4

private theorem atom_det (a b i : ℕ) (v w : Point) :
    det (gapAtom a b v i) w =
      (if i = a then det v w else 0) - (if i = b then det v w else 0) := by
  unfold gapAtom
  split_ifs <;> simp [det]; ring

private theorem det_atom (a b i : ℕ) (v w : Point) :
    det w (gapAtom a b v i) =
      (if i = a then det w v else 0) - (if i = b then det w v else 0) := by
  unfold gapAtom
  split_ifs <;> simp [det]; ring

theorem gapCross_atom {n c d : ℕ} (hc : c < n) (hd : d < n)
    (a b : ℕ) (v w : Point) :
    gapCross n (gapAtom a b v) (gapAtom c d w) =
    ((if a < c then det v w else 0) - (if b < c then det v w else 0)) -
    ((if a < d then det v w else 0) - (if b < d then det v w else 0)) := by
  unfold gapCross
  simp_rw [det_atom, sum_sub_distrib, ← ite_sum_zero]
  simp [hc, hd, atom_det, sum_sub_distrib]

theorem gapKernel_same {n a b : ℕ} (ha : a < n) (hb : b < n) (v w : Point) :
    gapKernel n (gapAtom a b v) (gapAtom a b w) = 0 := by
  unfold gapKernel
  rw [gapCross_atom ha hb, gapCross_atom ha hb]
  unfold det; split_ifs <;> ring

theorem gapCross_disjoint {n a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (hd : d < n) (_hac : a ≠ c) (_had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (h : a < c ∧ c < b ↔ a < d ∧ d < b) (v w : Point) :
    gapCross n (gapAtom a b v) (gapAtom c d w) = 0 := by
  rw [gapCross_atom (hcd.trans_lt hd) hd]
  split_ifs <;> first | omega | ring

theorem gapKernel_disjoint {n a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (hb : b < n) (hd : d < n) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (h : a < c ∧ c < b ↔ a < d ∧ d < b) (v w : Point) :
    gapKernel n (gapAtom a b v) (gapAtom c d w) = 0 := by
  unfold gapKernel
  rw [gapCross_disjoint hab hcd hd hac had hbc hbd h,
    gapCross_disjoint hcd hab hb hac.symm hbc.symm had.symm hbd.symm (by omega)]
  simp


def gapTotal (S : Finset ι) (c : ι → ℕ) (u : ι → ℕ → Point) (j : ℕ) : Point :=
  ∑ i ∈ S, (c i : ℝ) • u i j

private theorem det_total (S : Finset ι) (c : ι → ℕ) (u : ι → ℕ → Point)
    (j : ℕ) (v : Point) :
    det (gapTotal S c u j) v = ∑ i ∈ S, (c i : ℝ) * det (u i j) v := by
  simp [det, gapTotal, Prod.fst_sum, Prod.snd_sum, sum_mul, ← sum_sub_distrib,
    mul_sub, mul_assoc]

private theorem cross_total (n : ℕ) (S : Finset ι) (c : ι → ℕ)
    (u : ι → ℕ → Point) (v : ℕ → Point) :
    gapCross n (gapTotal S c u) v = ∑ i ∈ S, c i * gapCross n (u i) v := by
  unfold gapCross
  simp_rw [det_total, mul_sum]
  rw [sum_comm (s := S)]
  exact sum_congr rfl fun i _ => sum_comm

private theorem cross_total' (n : ℕ) (S : Finset ι) (c : ι → ℕ)
    (u : ι → ℕ → Point) (v : ℕ → Point) :
    gapCross n v (gapTotal S c u) = ∑ i ∈ S, c i * gapCross n v (u i) := by
  have h : ∀ j w, det w (gapTotal S c u j) = ∑ i ∈ S, c i * det w (u i j) := by
    intro j w
    simp [det, gapTotal, Prod.fst_sum, Prod.snd_sum, mul_sum, ← sum_sub_distrib,
      mul_sub, mul_left_comm]
  unfold gapCross
  simp_rw [h, mul_sum]
  rw [sum_comm (s := S)]
  exact sum_congr rfl fun i _ => sum_comm

theorem gapKernel_total (n : ℕ) (S : Finset ι) (c : ι → ℕ)
    (u : ι → ℕ → Point) (v : ℕ → Point) :
    gapKernel n (gapTotal S c u) v = ∑ i ∈ S, c i * gapKernel n (u i) v := by
  unfold gapKernel
  rw [cross_total, cross_total', ← sum_add_distrib, sum_div]
  exact sum_congr rfl fun i _ => by ring

def gapObjective (n : ℕ) (b : Point → ℝ) (u : ℕ → Point) : ℝ :=
  (∑ i ∈ range n, b (u i)) + gapCross n u u / 2

theorem gapScore_eq (n : ℕ) (S : Finset ι) (c : ι → ℕ) (u : ι → ℕ → Point)
    (L : ℕ → Point →ₗ[ℝ] ℝ) :
    cloneScore (fun i => ∑ j ∈ range n, L j (u i j))
      (fun i k => gapKernel n (u i) (u k)) S c =
    (∑ j ∈ range n, L j (gapTotal S c u j)) + gapCross n (gapTotal S c u) (gapTotal S c u) / 2 := by
  have h : ∀ i, gapKernel n (u i) (gapTotal S c u) =
      ∑ k ∈ S, c k * gapKernel n (u i) (u k) := by
    intro i
    have he : ∀ v w, gapKernel n v w = gapKernel n w v := fun _ _ => by
      unfold gapKernel; rw [add_comm]
    rw [he, gapKernel_total]
    exact sum_congr rfl fun j _ => by rw [he]
  unfold cloneScore
  simp_rw [← h, mul_add]
  rw [sum_add_distrib, ← gapKernel_total]
  congr 1
  · simp_rw [gapTotal, map_sum, map_smul, smul_eq_mul, mul_sum]
    exact sum_comm
  · unfold gapKernel; ring

/-- Every noncrossing gap assignment is dominated by a star or a triangle.
The retained types need no geometric realization as tree edges. -/
theorem gap_clone [Fintype ι] (n : ℕ) (a b : ι → ℕ) (v : ι → Point)
    (hab : ∀ i, a i ≤ b i ∧ b i < n)
    (hnc : ∀ i j, a i ≠ a j → a i ≠ b j → b i ≠ a j → b i ≠ b j →
        (a i < a j ∧ a j < b i ↔ a i < b j ∧ b j < b i))
    (B : Point → ℝ)
    (hB : ∀ x, ∃ f : Point →ₗ[ℝ] ℝ, f x = B x ∧ ∀ y, f y ≤ B y) :
    ∃ (T : Finset ι) (d : ι → ℕ), (∀ i ∈ T, a i < b i ∧ 0 < d i) ∧
      (∑ i ∈ T, d i) ≤ Fintype.card ι ∧
      gapObjective n B (fun j => ∑ i, gapAtom (a i) (b i) (v i) j) ≤
        gapObjective n B (gapTotal T d (fun i => gapAtom (a i) (b i) (v i))) ∧
      ((∃ g, ∀ i ∈ T, g = a i ∨ g = b i) ∨
       (∃ i ∈ T, ∃ j ∈ T, ∃ k ∈ T, a i = a j ∧ b i = a k ∧ b j = b k ∧
        ∀ x ∈ T, x = i ∨ x = j ∨ x = k)) := by
  classical
  let S := univ.filter fun i => a i < b i
  let u := fun i => gapAtom (a i) (b i) (v i)
  let c := fun _ : ι => 1
  have htotal : (fun j => ∑ i, gapAtom (a i) (b i) (v i) j) = gapTotal S c u := by
    funext j
    simp only [gapTotal, c, Nat.cast_one, one_smul]
    symm
    apply sum_subset (filter_subset _ _)
    intro i _ hi
    have he : a i = b i := le_antisymm (hab i).1 (le_of_not_gt fun h =>
      hi (mem_filter.mpr ⟨mem_univ i, h⟩))
    simp [u, he, gapAtom]
  choose L hL using fun j => hB (gapTotal S c u j)
  have hs : ∀ i j, gapKernel n (u i) (u j) = gapKernel n (u j) (u i) :=
    fun _ _ => by unfold gapKernel; rw [add_comm]
  have hd : ∀ i, gapKernel n (u i) (u i) = 0 := fun i =>
    gapKernel_same ((hab i).1.trans_lt (hab i).2) (hab i).2 _ _
  obtain ⟨T, ht, d, hp, hm, hscore, hn⟩ :=
    clone_reduce (fun i => ∑ j ∈ range n, L j (u i j))
      (fun i k => gapKernel n (u i) (u k)) hs hd S c
  have hlt : ∀ i ∈ T, a i < b i := fun i hi => (mem_filter.mp (ht hi)).2
  refine ⟨T, d, fun i hi => ⟨hlt i hi, hp i hi⟩, ?_, ?_, clone_classify T a b hlt ?_ ?_⟩
  · rw [hm]
    simpa [c] using card_le_univ S
  · rw [htotal]
    rw [gapScore_eq, gapScore_eq] at hscore
    unfold gapObjective
    refine le_trans (add_le_add (sum_le_sum fun i _ => (hL i).1.ge) (le_refl _)) (hscore.trans ?_)
    · exact add_le_add (sum_le_sum fun i _ => (hL i).2 _) (le_refl _)
  · intro i hi j hj ha hb
    by_contra hne
    apply hn i hi j hj hne
    unfold u
    rw [ha, hb]
    exact gapKernel_same ((hab j).1.trans_lt (hab j).2) (hab j).2 _ _
  · intro i hi j hj
    by_contra! h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    exact hn i hi j hj (fun e => h₁ (congrArg a e))
      (gapKernel_disjoint (hab i).1 (hab j).1 (hab i).2 (hab j).2 h₁ h₂ h₃ h₄
        (hnc i j h₁ h₂ h₃ h₄) _ _)

end EvenHulls
