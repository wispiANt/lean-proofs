module

public import Provisional
public import Coupling

@[expose] public section

/-! Scale Section 4 by β = 1/B. The weights become monotone
powers of h and the root is a crossing with the decreasing β. -/
open Finset
noncomputable section
namespace TwoColours
variable {V : Type} [DecidableEq V]

structure Clock (r : ℕ) where
  h : ℝ → ℝ
  B : ℝ → ℝ
  τ : ℝ → ℝ
  hc : ContinuousOn h (Set.Icc 0 1)
  bc : ContinuousOn B (Set.Ico 0 1)
  hm : MonotoneOn h (Set.Icc 0 1)
  bm : StrictMonoOn B (Set.Ico 0 1)
  h0 : 0 < h 0
  h1 : h 1 = 1
  b0 : B 0 = 0
  above : ∀ v ∈ Set.Ioo (0:ℝ) 1, v ≤ h v
  budget : ∀ v ∈ Set.Ioo (0:ℝ) 1, τ v ∈ Set.Ioc (0:ℝ) 1
  scale : ∀ v ∈ Set.Ioo (0:ℝ) 1, B v = v^r / (τ v * h v^(r-1))

namespace Clock
variable {r : ℕ} (C : Clock r) (T : Family V) (w : Finset V → ℝ)
def β (v : ℝ) := 1 / C.B v
def coeff (S : Finset V) (v : ℝ) := 2^r * w S * C.h v^(r-1-S.card)
def total (Q : Finset V) (v : ℝ) :=
  ∑ S ∈ T, if S ⊆ Q then C.coeff w S v else 0

variable {C T w} {s t : ℝ}

lemma hpos (C : Clock r) (hs : s ∈ Set.Icc (0:ℝ) 1) : 0 < C.h s :=
  C.h0.trans_le (C.hm (by simp) hs hs.1)

lemma bpos (C : Clock r) (hs : s ∈ Set.Ioo (0:ℝ) 1) : 0 < C.B s := by
  rw [← C.b0]
  exact C.bm (by simp) ⟨hs.1.le,hs.2⟩ hs.1

lemma decreasing (C : Clock r) : StrictAntiOn C.β (Set.Ioo (0:ℝ) 1) := by
  intro a ha b hb hab
  exact one_div_lt_one_div_of_lt (C.bpos ha)
    (C.bm ⟨ha.1.le,ha.2⟩ ⟨hb.1.le,hb.2⟩ hab)

omit [DecidableEq V] in
lemma coeff_mono (C : Clock r) {S : Finset V} (hw : 0 ≤ w S)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (h : s ≤ t) :
    C.coeff w S s ≤ C.coeff w S t :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (C.hpos hs).le (C.hm hs ht h) _) (by positivity)

lemma total_mono (C : Clock r) (hw : ∀ S ∈ T, 0 ≤ w S) {P Q : Finset V} (hPQ : P ⊆ Q)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (h : s ≤ t) :
    C.total T w P s ≤ C.total T w Q t := by
  refine sum_le_sum fun S hS => ?_
  by_cases he : S ⊆ P
  · rw [ite_eq_left he,ite_eq_left (he.trans hPQ)]
    exact C.coeff_mono (hw S hS) hs ht h
  rw [ite_eq_right he]
  split
  · have := hw S hS
    have := C.hpos ht
    unfold coeff
    positivity
  · exact le_rfl

lemma total_cont (C : Clock r) (Q : Finset V) :
    ContinuousOn (C.total T w Q) (Set.Icc 0 1) := by
  unfold total
  apply continuousOn_finsetSum
  intro S _
  by_cases h : S ⊆ Q
  · simp only [h,↓reduceIte,coeff]
    exact continuousOn_const.mul (C.hc.pow _)
  · simpa [h] using (continuousOn_const (c := (0:ℝ)) (s := Set.Icc (0:ℝ) 1))

lemma exists_root (C : Clock r) (hr : 0 < r) (hw : ∀ S ∈ T, 0 ≤ w S)
    (heavy : 1 < C.total T w ∅ 1) (Q : Finset V) :
    ∃ v ∈ Set.Ioo (0:ℝ) 1, C.total T w Q v = C.β v := by
  -- B can diverge at one. First find an interior point where even
  -- the continuous lower bound v^r times the scaled total exceeds one.
  have h1 := heavy.trans_le (C.total_mono hw (empty_subset Q) (by simp) (by simp) le_rfl)
  obtain ⟨d,hd,hd'⟩ := exists_between h1
  have hc := C.total_cont (T := T) (w := w) Q
  have hg : ContinuousOn (fun v => v^r * C.total T w Q v) (Set.Icc 0 1) :=
    (continuousOn_id.pow r).mul hc
  obtain ⟨v,hv,he⟩ := intermediate_value_Ioo (show (0:ℝ) ≤ 1 by simp) hg
    (show d ∈ Set.Ioo _ _ from
      ⟨by simpa [zero_pow hr.ne'] using (zero_lt_one.trans hd),by simpa using hd'⟩)
  have hv' := Set.Ioo_subset_Icc_self hv
  have hh := C.hpos hv'
  have hh' := (C.hm hv' (by simp) hv.2.le).trans_eq C.h1
  have hτ := C.budget v hv
  have hv0 := hv.1
  have hτ0 := hτ.1
  have hb : v^r ≤ C.B v := by
    rw [C.scale v hv, le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_right hτ0.le (pow_le_one₀ hh.le hh')).trans hτ.2)
  have hpos := pos_of_mul_pos_right ((zero_lt_one.trans hd).trans_eq he.symm :
    0 < v^r * C.total T w Q v) (pow_nonneg hv0.le r)
  have hrhs : 1 < C.B v * C.total T w Q v :=
    (hd.trans_eq he.symm).trans_le (mul_le_mul_of_nonneg_right hb hpos.le)
  have h := (C.bc.mono (show Set.Icc 0 v ⊆ Set.Ico (0:ℝ) 1 from
    fun _ hx => ⟨hx.1,hx.2.trans_lt hv.2⟩)).mul
    (hc.mono (Set.Icc_subset_Icc le_rfl hv.2.le))
  obtain ⟨u,hu,he'⟩ := intermediate_value_Ioo hv0.le h
    (show (1:ℝ) ∈ Set.Ioo _ _ from ⟨by simp [C.b0],hrhs⟩)
  have hu' : u ∈ Set.Ioo (0:ℝ) 1 := ⟨hu.1,hu.2.trans hv.2⟩
  exact ⟨u,hu',(eq_div_iff (C.bpos hu').ne').mpr (by rw [mul_comm]; exact he')⟩

def Roots (C : Clock r) (T : Family V) (w : Finset V → ℝ) (π : Finset V → ℝ) :=
  ∀ Q, π Q ∈ Set.Ioo (0:ℝ) 1 ∧ C.total T w Q (π Q) = C.β (π Q)

variable {π : Finset V → ℝ}

lemma Roots.anti (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S) : Antitone π := by
  intro P Q hPQ
  by_contra! h
  have h1 := C.total_mono hw hPQ (Set.Ioo_subset_Icc_self (hπ P).1)
    (Set.Ioo_subset_Icc_self (hπ Q).1) h.le
  rw [(hπ P).2,(hπ Q).2] at h1
  exact (C.decreasing (hπ P).1 (hπ Q).1 h).not_ge h1

lemma scaled (C : Clock r) (Q : Finset V) (ht : ∀ S ∈ T, S.card < r)
    (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    ∑ S ∈ T, mass r w Q s (C.h s) (C.τ s) S = C.B s * C.total T w Q s := by
  rw [total,mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hx := C.hpos (Set.Ioo_subset_Icc_self hs)
  have hy := (C.budget s hs).1
  rw [mass,C.scale s hs]
  split
  · unfold coeff
    have he : C.h s^(r-1) = C.h s^(r-1-S.card) * C.h s^S.card := by
      rw [← pow_add,Nat.sub_add_cancel (by have := ht S hS; omega)]
    rw [he]
    field_simp
  · ring

lemma Roots.mass_one (hπ : C.Roots T w π) (ht : ∀ S ∈ T, S.card < r) (Q : Finset V) :
    ∑ S ∈ T, mass r w Q (π Q) (C.h (π Q)) (C.τ (π Q)) S = 1 := by
  rw [scaled C Q ht (hπ Q).1,(hπ Q).2,β,mul_one_div,div_self (C.bpos (hπ Q).1).ne']

/-- The link divided by B. -/
def link (C : Clock r) (T : Family V) (w : Finset V → ℝ) (i : V) (Q : Finset V)
    (v : ℝ) := C.total T w (insert i Q) v - C.total T w Q v

lemma link_mono (C : Clock r) (hw : ∀ S ∈ T, 0 ≤ w S) (i : V)
    {P Q : Finset V} (hPQ : P ⊆ Q) (hi : i ∉ Q)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (h : s ≤ t) :
    C.link T w i P s ≤ C.link T w i Q t := by
  unfold link total
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun S hS => ?_
  have hn : 0 ≤ C.coeff w S t := by
    have := hw S hS
    have := C.hpos ht
    unfold coeff
    positivity
  by_cases hiS : i ∈ S
  · have hnq : ¬ S ⊆ Q := fun h => hi (h hiS)
    have hnp : ¬ S ⊆ P := fun h => hnq (h.trans hPQ)
    rw [ite_eq_right hnq,ite_eq_right hnp,sub_zero,sub_zero]
    by_cases he : S ⊆ insert i P
    · rw [ite_eq_left he,ite_eq_left (he.trans (insert_subset_insert i hPQ))]
      exact C.coeff_mono (hw S hS) hs ht h
    · rw [ite_eq_right he]; split <;> simp [hn]
  · have e (A : Finset V) : S ⊆ insert i A ↔ S ⊆ A :=
      ⟨fun h k hk => (mem_insert.mp (h hk)).resolve_left (by rintro rfl; contradiction),
       fun h => h.trans (subset_insert _ _)⟩
    simp [e]

open Greedy

/-- Equation (link) after division by B. This version holds at any
later prefix up to the root, including the original threshold. -/
theorem Roots.link_bound (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    {time : V → ℝ} {L : List V} (i : V) (Q : Finset V)
    (hi : i ∉ run π time Q L) :
    let l := threshold π time i Q L
    let p := π (run π time Q L)
    ∀ v ∈ Set.Icc l p, C.β l - C.β p ≤ C.link T w i (before π time Q v L) v := by
  intro l p v hv
  have ha := hπ.anti hw
  have h0 : 0 < l := threshold_pos (fun A => (hπ A).1.1) i Q L
  have hp : p ∈ Set.Ioo (0:ℝ) 1 := (hπ _).1
  have hl : l ∈ Set.Ioo (0:ℝ) 1 := ⟨h0,(hv.1.trans hv.2).trans_lt hp.2⟩
  have hl' := Set.Ioo_subset_Icc_self hl
  have hv' : v ∈ Set.Icc (0:ℝ) 1 := ⟨h0.le.trans hv.1,hv.2.trans hp.2.le⟩
  let A := before π time Q l L
  have h1 : π (insert i A) ≤ l := (crossing ha i Q L l).mp le_rfl
  have h2 : C.β l ≤ C.total T w (insert i A) l := by
    have hq := (hπ (insert i A)).1
    refine (C.decreasing.antitoneOn hq hl h1).trans ?_
    rw [← (hπ _).2]
    exact C.total_mono hw Subset.rfl (Set.Ioo_subset_Icc_self hq) hl' h1
  have h3 : C.total T w A l ≤ C.β p := by
    refine (C.total_mono hw (before_sub π time Q L l) hl'
      (Set.Ioo_subset_Icc_self hp) (hv.1.trans hv.2)).trans ?_
    exact (hπ _).2.le
  exact (sub_le_sub h2 h3).trans (C.link_mono hw i (before_mono Q L hv.1)
    (fun h => hi (before_sub π time Q L v h)) hl' hv' hv.1)

end Clock
end TwoColours
