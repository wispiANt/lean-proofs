module

public import CorrectedPayment
public import Bill

@[expose] public section

/- Adapted from Incidence.lean. -/

open Finset MeasureTheory
noncomputable section
namespace AllColours
open TwoColours Greedy
variable {V : Type} [DecidableEq V] {r : ℕ} {C : Clock r}
    {T : Family V} {w : Finset V → ℝ} {π : Finset V → ℝ}

abbrev Costs := ℕ → ℝ → ℝ → ℝ
abbrev Prices := ℕ → ℝ → ℝ
abbrev Slots (r : ℕ) (U : Finset V) := V ⊕ Dummies r U

def lifted (r : ℕ) (U S : Finset V) : Finset (Slots r U) := (S ∩ U).disjSum ∅

omit [DecidableEq V] in
lemma pad_card {U : Finset V} (hu : U.card < r) : (pad r U).card = r-1 := by
  simp [pad,Dummies]
  omega

lemma lifted_card (U S : Finset V) : (lifted r U S).card = (S ∩ U).card := by
  simp [lifted]

lemma lifted_sub (U S : Finset V) : lifted r U S ⊆ pad r U := by
  rw [lifted,pad,disjSum_subset,toLeft_disjSum]; exact ⟨inter_subset_right,empty_subset _⟩

def division (H : Prices) (a k : ℕ) (p : ℝ) := H k p / a

structure Limits (C : Clock r) (E : Costs) (H : Prices) (d : ℕ → ℕ → ℝ) (cap : ℝ) : Prop where
  reg : ∀ j < r-1, Clock.Regular (E j)
  nn : ∀ k, 1 ≤ k → k ≤ r-1 → ∀ p ∈ Set.Ioo (0:ℝ) 1, 0 ≤ H k p
  pair : ∀ j (hj : j < r-1), ∀ a, 1 ≤ a → a ≤ j+1 →
    C.CorrectedLimit a (reg j hj) (division H a (j+1)) (d a (j+1))
  total : ∀ a, 1 ≤ a → a ≤ r-1 →
    (∑ b ∈ range (r-1-a+1), ((r-1-a).choose b : ℝ) * (a * d a (a+b))) ≤ cap

def incidence (C : Clock r) (T : Family V) (w π : Finset V → ℝ) (U : Finset V)
    (L : List V) (E : Costs) (H : Prices) (S : Finset V) (J : Finset (Slots r U))
    (i : Slots r U) (t : V → ℝ) :=
  if i ∈ lifted r U S ∧ lifted r U S ⊆ insert i J then
    Sum.elim (fun a => C.paired T w π U L J.toLeft a (E J.card)
      (division H (S ∩ U).card (insert i J).card) S t) (fun _ => 0) i
  else 0

variable [Fintype V] {cap : ℝ} {E : Costs} {H : Prices} {d : ℕ → ℕ → ℝ}

theorem incidence_bound (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    (he0 : ∅ ∈ T) (heavy : 1 ≤ 2^r * w ∅)
    (lim : Limits C E H d cap) {S : Finset V} (hs : S ∈ T) (ht : S.card < r)
    {U : Finset V} (hu : U.card < r) (L : List V)
    {J : Finset (Slots r U)} (hj : J ⊆ pad r U) {i : Slots r U} (hi : i ∈ pad r U \ J) :
    let f := incidence C T w π U L E H S J i
    Integrable f (iid C.distribution.measure) ∧
    (∫ t, f t ∂iid C.distribution.measure) ≤
      if i ∈ lifted r U S ∧ lifted r U S ⊆ insert i J then
        w S * d (S ∩ U).card (insert i J).card else 0 := by
  intro f
  by_cases hc : i ∈ lifted r U S ∧ lifted r U S ⊆ insert i J
  · have hl := card_le_card hc.2
    have ha : 0 < (lifted r U S).card := card_pos.mpr ⟨i,hc.1⟩
    have hk := card_le_card (insert_subset (mem_sdiff.mp hi).1 hj)
    rw [pad_card hu,card_insert_of_notMem (mem_sdiff.mp hi).2] at hk
    rw [lifted_card,card_insert_of_notMem (mem_sdiff.mp hi).2] at hl
    rw [lifted_card] at ha
    have hj' : J.toLeft ⊆ U := (subset_disjSum.mp hj).1
    cases i with
    | inr i => simp [lifted] at hc
    | inl i =>
      have hi' : i ∈ U \ J.toLeft := by simpa [pad] using hi
      have he := lim.reg J.card (by omega)
      have hn (p) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
          0 ≤ division H (S ∩ U).card (J.card+1) p :=
        div_nonneg (lim.nn _ (by omega) hk _ hp) (by positivity)
      have eq : f = C.paired T w π U L J.toLeft i (E J.card)
          (division H (S ∩ U).card (J.card+1)) S := by
        funext t; simp only [f,incidence,ite_eq_left hc,Sum.elim_inl,card_insert_of_notMem (mem_sdiff.mp hi).2]
      rw [eq,ite_eq_left hc,card_insert_of_notMem (mem_sdiff.mp hi).2]
      exact ⟨(hπ.integrable_portion hw U L hj' hi' he hs).add
        (C.integrable_term w π U L _ _ S),
        hπ.corrected_coupled hw he0 heavy hs ht U L hj' hi' he hn (lim.pair _ (by omega) _ ha hl)⟩
  · have h0 : f = fun _ => 0 := by funext t; simp [f,incidence,hc]
    simp [h0,hc]


def account (C : Clock r) (T : Family V) (w π : Finset V → ℝ) (U : Finset V)
    (L : List V) (E : Costs) (H : Prices) (S : Finset V) (t : V → ℝ) :=
  ∑ J ∈ (pad r U).powerset, ∑ i ∈ pad r U \ J, incidence C T w π U L E H S J i t

theorem account_bound (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    (he0 : ∅ ∈ T) (heavy : 1 ≤ 2^r * w ∅)
    (lim : Limits C E H d cap) {S : Finset V} (hs : S ∈ T) (ht : S.card < r)
    {U : Finset V} (hu : U.card < r) (L : List V) :
    let f := account C T w π U L E H S
    Integrable f (iid C.distribution.measure) ∧
    (∫ t, f t ∂iid C.distribution.measure) ≤
      if ¬ Disjoint S U then w S * (cap) else 0 := by
  let P := pad r U
  let A := lifted r U S
  let a := (S ∩ U).card
  let g := incidence C T w π U L E H S
  have hb (J) (hj : J ∈ P.powerset) (i) (hi : i ∈ P \ J) :=
    incidence_bound hπ hw he0 heavy lim hs ht hu L (mem_powerset.mp hj) hi
  have hi (J) (hj : J ∈ P.powerset) :=
    integrable_finsetSum _ fun i h => (hb J hj i h).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  change (∫ t, ∑ J ∈ P.powerset, ∑ i ∈ P \ J, g J i t ∂iid C.distribution.measure) ≤ _
  rw [integral_finsetSum _ hi]
  refine le_trans (b := ∑ J ∈ P.powerset, ∑ i ∈ P \ J,
    if i ∈ A ∧ A ⊆ insert i J then w S * d a (insert i J).card else 0) ?_ ?_
  · refine sum_le_sum fun J hj => ?_
    rw [integral_finsetSum _ (fun i h => (hb J hj i h).1)]
    exact sum_le_sum fun i h => (hb J hj i h).2
  have ha : A ⊆ P := lifted_sub U S
  have hc : A.card = a := lifted_card U S
  have hp : P.card = r-1 := pad_card hu
  rw [joint_count P A ha (fun k => w S * d a k),card_sdiff_of_subset ha,hc,hp]
  by_cases hd : Disjoint S U
  · have he : a = 0 := by simp [a,disjoint_iff_inter_eq_empty.mp hd]
    simp [he,hd]
  · rw [ite_eq_left hd]
    obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hd
    have hn : 1 ≤ a := card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,hj⟩⟩
    have hle : a ≤ r-1 := hc ▸ hp ▸ card_le_card ha
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (lim.total a hn hle) (hw S hs))
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring

end AllColours
