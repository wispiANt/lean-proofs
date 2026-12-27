module

public import BollobasThomason.Markers

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace BollobasThomason
variable {V I : Type*} [DecidableEq V] [Fintype V] [Fintype I]
variable {G : Finset V → Prop} {k : ℕ} {e B : Finset V}

def Pack (G : Finset V → Prop) (k : ℕ) :=
  ∃ c : V → Fin k, ∀ j, G (part c j)

theorem pack_of_disjoint (hg : Monotone G) (hk : 0 < k) (s : Finset V)
    (hs : s.card = k) (A : V → Finset V) (ha : ∀ i ∈ s, G (A i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j)) : Pack G k := by
  let f := equivFinOfCardEq hs
  let c (x : V) : Fin k := if h : ∃ i : ↥s, x ∈ A i then f h.choose else ⟨0,hk⟩
  refine ⟨c, fun j => hg (a := A (f.symm j)) ?_ (ha _ (f.symm j).property)⟩
  intro x hx
  have H : ∃ i : ↥s, x ∈ A i := ⟨f.symm j, hx⟩
  have eq : H.choose = f.symm j := by
    apply Subtype.ext
    by_contra ne
    exact disjoint_left.mp (hd _ H.choose.property _ (f.symm j).property ne) H.choose_spec hx
  exact mem_filter.mpr ⟨mem_univ _, by simp only [c, dite_eq_left H, eq, Equiv.apply_symm_apply]⟩

omit [Fintype V] in
lemma subset_average (f : V → ℝ) (hk : 0 < k) (he : k ≤ e.card)
    (h : ∀ s ⊆ e, s.card = k → 1 ≤ ∑ x ∈ s, f x) :
    (e.card : ℝ) ≤ k * ∑ x ∈ e, f x := by
  induction e using Finset.strongInductionOn with
  | _ e ih =>
    rcases he.eq_or_lt with eq | lt
    · rw [← eq]
      exact le_mul_of_one_le_right (by positivity) (h _ (Subset.refl _) eq.symm)
    have p : (1 : ℝ) < e.card := by exact_mod_cast (show 1 < e.card by omega)
    have a (x : V) (hx : x ∈ e) : (e.card : ℝ) - 1 ≤
        k * ((∑ y ∈ e, f y) - f x) := by
      rw [← sum_erase_eq_sub hx, ← erase_size hx]
      simp only [add_sub_cancel_right]
      exact ih _ (erase_ssubset hx) (by rw [card_erase_of_mem hx]; omega)
        (fun s hs => h s (hs.trans (erase_subset _ _)))
    have t := sum_le_sum a
    rw [← mul_sum, sum_const, sum_sub_distrib, sum_const, nsmul_eq_mul, nsmul_eq_mul] at t
    apply le_of_mul_le_mul_left _ (sub_pos.mpr p)
    linarith

theorem D_lower (hg : Monotone G) (hk : 0 < k) (he : k ≤ e.card) (np : ¬Pack G k) :
    (e.card : ℝ) ≤ k * D G e ∅ := by
  apply subset_average _ hk he
  intro s hs size
  by_contra! low
  obtain ⟨C,hc,hd⟩ := allocation (univ \ e) G s (fun v => {v}) low
  apply np
  refine pack_of_disjoint hg hk s size (fun v => {v} ∪ C v) (fun i hi => (hc i hi).2) ?_
  intro i hi j hj ne
  have n (i j : V) (hi : i ∈ s) (hj : j ∈ s) : i ∉ C j :=
    fun a => (mem_sdiff.mp ((hc j hj).1 a)).2 (hs hi)
  simp [ne.symm, n i j hi hj, n j i hj hi, hd i hi j hj ne]

lemma initial_iff (hk : 0 < k) (he : k ≤ e.card) (G : Finset V → Prop) :
    share k e.card ≤ potential G e ∅ ↔ (e.card : ℝ) ≤ k * D G e ∅ := by
  have hh : (1 : ℝ) ≤ e.card := by exact_mod_cast hk.trans_le he
  have hp : (0 : ℝ) < k := by positivity
  have hp' : (0 : ℝ) < e.card := by linarith
  simp only [potential, disjoint_empty_right, ite_true, share]
  rw [div_le_div_iff₀ (by linarith) (den_pos hh (D_nonneg _ _ _))]
  unfold den
  field_simp
  constructor <;> intro h <;> nlinarith

def total (G : Finset V → Prop) (E : I → Finset V) (w : I → ℝ) (B : Finset V) :=
  ∑ i, w i * potential G (E i) B

variable {E : I → Finset V} {w : I → ℝ}

lemma total_gain (hg : Monotone G) (he : ∀ i, 1 ≤ (E i).card) (hw : ∀ i, 0 ≤ w i)
    (B : Finset V) :
    0 ≤ ∑ x, (total G E w (takePoint G B x) - total G E w B) := by
  unfold total
  simp_rw [← sum_sub_distrib, ← mul_sub]
  rw [sum_comm]
  exact sum_nonneg fun i _ => by rw [← mul_sum]; exact mul_nonneg (hw i) (gain_nonneg hg (he i) B)

omit [Fintype V] in
lemma risk_zero (hg : Monotone G) (hb : G B) (X : Finset V) : risk (bad G) X B = 0 := by
  induction X using Finset.strongInductionOn generalizing B with
  | _ X ih =>
    rw [risk, sum_eq_zero (fun x _ =>
      ih _ (erase_ssubset x.property) (hg (subset_insert _ _) hb))]
    simp [bad, hb]

lemma terminal (hg : Monotone G) (h : ∀ x, x ∉ B → G (insert x B))
    (E : I → Finset V) (w : I → ℝ) : total G E w B = degree E w B := by
  apply sum_congr rfl
  intro i _
  by_cases d : Disjoint (E i) B
  · have z : D G (E i) B = 0 :=
      sum_eq_zero fun v hv => risk_zero hg (h v (disjoint_left.mp d hv)) _
    simp [potential, d, z]
  · simp [potential, d]

theorem greedy (hg : Monotone G) (he : ∀ i, 1 ≤ (E i).card) (hw : ∀ i, 0 ≤ w i)
    (B : Finset V) (hb : ¬G B) :
    ∃ A, ¬G A ∧ total G E w B ≤ degree E w A := by
  by_cases done : ∀ x, x ∉ B → G (insert x B)
  · exact ⟨B,hb,(terminal hg done E w).le⟩
  push Not at done
  obtain ⟨x,hx,fail⟩ := done
  obtain ⟨y,hy,hy',le⟩ : ∃ y, y ∉ B ∧ ¬G (insert y B) ∧
      total G E w B ≤ total G E w (insert y B) := by
    by_contra! no
    apply (total_gain hg he hw B).not_gt
    rw [← sum_const_zero (s := (univ : Finset V)) (M := ℝ)]
    apply sum_lt_sum
    · intro y _
      by_cases hy : y ∈ B
      · simp [takePoint, insert_eq_of_mem hy]
      by_cases ha : G (insert y B)
      · simp [takePoint, ha]
      · simpa [takePoint, ha] using (no y hy ha).le
    · exact ⟨x, mem_univ _, by simpa [takePoint, fail] using no x hx fail⟩
  obtain ⟨A,ha,upper⟩ := greedy hg he hw (insert y B) hy'
  exact ⟨A,ha,le.trans upper⟩
termination_by Fintype.card V - B.card
decreasing_by
  have h := card_le_univ (insert y B)
  rw [card_insert_of_notMem hy] at h ⊢
  omega

theorem initial (hg : Monotone G) (hk : 0 < k) (he : ∀ i, k ≤ (E i).card)
    (hw : ∀ i, 0 ≤ w i) (np : ¬Pack G k) : target k E w ≤ total G E w ∅ :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    ((initial_iff hk (he i) G).mpr (D_lower hg hk (he i) np)) (hw i)
end BollobasThomason
