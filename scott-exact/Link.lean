module

public import Root

@[expose] public section

open Finset
noncomputable section
namespace TwoColours.Clock
open Greedy
variable {V : Type} [DecidableEq V] {r : ℕ} {C : Clock r} {T : Family V}
    {w : Finset V → ℝ} {π : Finset V → ℝ}

def share (C : Clock r) (T : Family V) (w : Finset V → ℝ)
    (i : V) (P : Finset V) (l : ℝ) (S : Finset V) :=
  if S ⊆ insert i P ∧ ¬ S ⊆ P then C.coeff w S l / C.link T w i P l else 0

lemma share_total {i : V} {P : Finset V} {l : ℝ}
    (h : 0 < C.link T w i P l) :
    ∑ S ∈ T, C.share T w i P l S = 1 := by
  calc
    _ = C.link T w i P l / C.link T w i P l := by
      conv_rhs => lhs; unfold link total; rw [← sum_sub_distrib]
      rw [sum_div]
      refine sum_congr rfl fun S _ => ?_
      unfold share
      by_cases hs : S ⊆ P
      · simp [hs,hs.trans (subset_insert i P)]
      · by_cases hh : S ⊆ insert i P <;> simp [hh,hs]
    _ = 1 := div_self h.ne'

theorem Roots.link_pos (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    {time : V → ℝ} {L : List V} (i : V) (Q : Finset V)
    (hi : i ∉ run π time Q L) :
    let l := threshold π time i Q L
    l < π (run π time Q L) → 0 < C.link T w i (before π time Q l L) l := by
  intro l h
  have h0 : 0 < l := threshold_pos (fun A => (hπ A).1.1) i Q L
  have hp := (hπ (run π time Q L)).1
  have hl : l ∈ Set.Ioo (0:ℝ) 1 := ⟨h0,h.trans hp.2⟩
  exact (sub_pos.mpr (C.decreasing hl hp h)).trans_le (hπ.link_bound hw i Q hi l ⟨le_rfl,h.le⟩)

/-- Compare an active share at the old threshold with the denominator
from the forced run. Keep only the time constraints on F at v. -/
theorem Roots.forced_share (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    {time : V → ℝ} {L : List V} (ord : Ordered time L) (i : V) (Q F : Finset V)
    (hi : i ∉ run π time Q L) (hF : Disjoint F Q)
    {S : Finset V} (hs : S ∈ T) :
    let t := threshold π time i Q L
    let P := before π time Q t L
    let p := π (run π time Q L)
    let L' := L.filter (fun a => decide (a ∉ F))
    let l := threshold π time i (F ∪ Q) L'
    F ⊆ P → t < p → ∀ v ∈ Set.Icc t p,
      l ≤ v ∧ (∀ a ∈ F, time a ≤ v) ∧
      C.share T w i P t S ≤ C.coeff w S v / (C.β l - C.β p) := by
  intro t P p L' l hf htp v hv
  have ha := hπ.anti hw
  have hD : Disjoint (∅ : Finset V) (run π time Q L) := by simp
  have he := (force_threshold ha ord F ∅ hf hF hD t).mp le_rfl
  have hl : l ≤ t := by simpa [l,L'] using he.1
  refine ⟨hl.trans hv.1,fun a h => (he.2 a h).trans hv.1,?_⟩
  have hh := force ha ord Q F ∅ (hf.trans (before_sub _ _ _ _ _)) hD
  simp only [union_empty] at hh
  have hnew : run π time (F ∪ Q) L' = run π time Q L := hh.1
  have hpre : before π time (F ∪ Q) t L' = P :=
    (hh.2 t).trans (union_eq_right.mpr hf)
  have hni : i ∉ run π time (F ∪ Q) L' := by rw [hnew]; exact hi
  have hbound := hπ.link_bound hw i (F ∪ Q) hni t
    ⟨hl,by rw [hnew]; exact htp.le⟩
  rw [hnew,hpre] at hbound
  have hp : p ∈ Set.Ioo (0:ℝ) 1 := (hπ _).1
  have h0 : 0 < l := threshold_pos (fun A => (hπ A).1.1) i _ _
  have hd : 0 < C.β l-C.β p :=
    sub_pos.mpr (C.decreasing ⟨h0,(hl.trans_lt htp).trans hp.2⟩ hp (hl.trans_lt htp))
  have ht : t ∈ Set.Icc (0:ℝ) 1 := ⟨h0.le.trans hl,htp.le.trans hp.2.le⟩
  have hv' : v ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.trans hv.1,hv.2.trans hp.2.le⟩
  have hc : 0 ≤ C.coeff w S v := by
    have := hw S hs
    have := C.hpos hv'
    unfold coeff
    positivity
  unfold share
  split
  · exact (div_le_div_of_nonneg_right (C.coeff_mono (hw S hs) ht hv' hv.1)
      (hd.le.trans hbound)).trans (div_le_div_of_nonneg_left hc hd hbound)
  · exact div_nonneg hc hd.le

end TwoColours.Clock
