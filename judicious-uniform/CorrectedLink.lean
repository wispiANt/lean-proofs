module

public import Link

@[expose] public section

/- Section 4. Adapted from Root and Link. In the scaled units the empty
coefficient is at least one, so β_* subtracts h^(r-1). -/
open Finset
noncomputable section
namespace TwoColours.Clock
open Greedy
variable {V : Type} [DecidableEq V] {r : ℕ} {C : Clock r} {T : Family V}
    {w : Finset V → ℝ} {π : Finset V → ℝ}

def corrected (C : Clock r) (v : ℝ) := C.β v - C.h v^(r-1)

lemma corrected_decreasing (C : Clock r) : StrictAntiOn C.corrected (Set.Ioo (0:ℝ) 1) := by
  intro s hs t ht h
  have hs' := Set.Ioo_subset_Icc_self hs
  have hpow :=
    (pow_le_pow_left₀ (C.hpos hs').le (C.hm hs' (Set.Ioo_subset_Icc_self ht) h.le) (r-1))
  unfold corrected
  linarith only [hpow,C.decreasing hs ht h]

lemma total_corrected (hw : ∀ S ∈ T, 0 ≤ w S) (he : ∅ ∈ T) (heavy : 1 ≤ 2^r * w ∅)
    {P Q : Finset V} (hPQ : P ⊆ Q) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (h : s ≤ t) :
    C.total T w P s - C.h s^(r-1) ≤ C.total T w Q t - C.h t^(r-1) := by
  have rest := C.total_mono (T := T.erase ∅) (w := w)
    (fun S m => hw S (mem_of_mem_erase m)) hPQ hs ht h
  have inc := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (C.hpos hs).le (C.hm hs ht h) (r-1)) (sub_nonneg.mpr heavy)
  unfold total at *
  rw [← add_sum_erase _ _ he,← add_sum_erase T (fun S => if S ⊆ Q then C.coeff w S t else 0) he]
  simp only [empty_subset,↓reduceIte,coeff,card_empty,Nat.sub_zero] at rest ⊢
  linarith only [inc,rest]

theorem Roots.corrected_link (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    (he0 : ∅ ∈ T) (heavy : 1 ≤ 2^r * w ∅)
    {time : V → ℝ} {L : List V} (i : V) (Q : Finset V)
    (hi : i ∉ run π time Q L) :
    let l := threshold π time i Q L
    let p := π (run π time Q L)
    ∀ v ∈ Set.Icc l p, C.corrected l - C.corrected p ≤ C.link T w i (before π time Q v L) v := by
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
  have h3 : C.total T w A l - C.h l^(r-1) ≤ C.corrected p := by
    refine (total_corrected (C := C) hw he0 heavy (before_sub π time Q L l) hl'
      (Set.Ioo_subset_Icc_self hp) (hv.1.trans hv.2)).trans ?_
    exact sub_le_sub (hπ _).2.le le_rfl
  apply le_trans _ (C.link_mono hw i (before_mono Q L hv.1)
    (fun h => hi (before_sub π time Q L v h)) hl' hv' hv.1)
  unfold link corrected
  unfold A at h2 h3
  unfold corrected at h3
  linarith only [h2,h3]

/-- Compare an active share at the old threshold with the denominator
from the forced run. Keep only the time constraints on F at v. -/
theorem Roots.corrected_share (hπ : C.Roots T w π) (hw : ∀ S ∈ T, 0 ≤ w S)
    (he0 : ∅ ∈ T) (heavy : 1 ≤ 2^r * w ∅)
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
      C.share T w i P t S ≤ C.coeff w S v / (C.corrected l - C.corrected p) := by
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
  have hbound := hπ.corrected_link hw he0 heavy i (F ∪ Q) hni t
    ⟨hl,by rw [hnew]; exact htp.le⟩
  rw [hnew,hpre] at hbound
  have hp : p ∈ Set.Ioo (0:ℝ) 1 := (hπ _).1
  have h0 : 0 < l := threshold_pos (fun A => (hπ A).1.1) i _ _
  have hd : 0 < C.corrected l-C.corrected p :=
    sub_pos.mpr (C.corrected_decreasing ⟨h0,(hl.trans_lt htp).trans hp.2⟩ hp (hl.trans_lt htp))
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
