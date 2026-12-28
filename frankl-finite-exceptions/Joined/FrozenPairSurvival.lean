module

public import Joined.FrozenCutoffRestriction
public import Joined.FrozenSegment

@[expose] public section

open Finset Window

namespace WindowRanks

private def trialRow {m N n : ℕ} (e : Fin m ↪ Fin n) (f : Fin N ↪ Fin n)
    (A B : ℕ) (K g : ℕ) (i : ℤ) : Row n :=
  orderedSegment e (Equiv.refl _) A ((K : ℤ)+i).toNat ∪
    orderedSegment f (Equiv.refl _) B ((g : ℤ)-i).toNat

private theorem trial_row_from_frozen {m N n k l : ℕ}
    (e : Fin m ↪ Fin n) (f : Fin N ↪ Fin n) (hk : k ≤ m) (hl : l ≤ N)
    (A B K g : ℕ) (i : ℤ) (hA : A+((K : ℤ)+i).toNat ≤ k)
    (hB : B+((g : ℤ)-i).toNat ≤ l) :
    trialRow ((Fin.castLEEmb hk).trans e) ((Fin.castLEEmb hl).trans f) A B K g i =
      trialRow e f A B K g i := by
  unfold trialRow
  have hI := ordered_segment_frozen_prefix e (Equiv.refl _) A _ hk hA
  have hO := ordered_segment_frozen_prefix f (Equiv.refl _) B _ hl hB
  simp only [Equiv.refl_toEmbedding,Function.Embedding.refl_trans] at hI hO
  rw [hI,hO]

private theorem trial_clip_survival (low high j : ℤ) (p : ℤ → Prop)
    (hlo : low ≤ j) (hhi : j ≤ high) (hp : p low)
    (hNest : ∀ i k, low ≤ i → i ≤ k → k ≤ high → p k → p i) :
    j ≤ clippedCutoff low high p ↔ p j := by
  by_cases h : j = low
  · subst j
    exact iff_of_true (clippedCutoff_bounds low high hhi p).1 hp
  · exact clippedCutoff_survival low high j p (lt_of_le_of_ne hlo (Ne.symm h)) hhi
      (fun k hk hj => hNest j k hlo hj (mem_Ioc.mp hk).2)

/-- Exact frozen-pair survival on two orders, with two possibly
different rank tests. This is the deterministic identity used before
the independent private variables are averaged in §24.3. -/
theorem frozen_pair_survival_on_orders {m N n K g M : ℕ} {L : ℤ}
    (e : Fin m ↪ Fin n) (f : Fin N ↪ Fin n)
    (pass₁ pass₂ : ℤ → Row n → Prop) (z : ℤ)
    (hz₁ : -2*(M : ℤ) ≤ z) (hz₂ : z ≤ 2*L)
    (hK : M ≤ K) (hg : L ≤ (g : ℤ))
    (hk : (2*(K : ℤ)+z).toNat ≤ m) (hl : (2*(g : ℤ)-z).toNat ≤ N)
    (hBottom₁ : ∀ U, pass₁ (-(M : ℤ)) U)
    (hBottom₂ : ∀ V, pass₂ (-(M : ℤ)) V)
    (hNest₁ : ∀ i j, -(M : ℤ) ≤ i → i ≤ j → j ≤ L →
      pass₁ j (orderedSegment e (Equiv.refl _) 0 ((K : ℤ)+j).toNat ∪
        orderedSegment f (Equiv.refl _) 0 ((g : ℤ)-j).toNat) →
      pass₁ i (orderedSegment e (Equiv.refl _) 0 ((K : ℤ)+i).toNat ∪
        orderedSegment f (Equiv.refl _) 0 ((g : ℤ)-i).toNat))
    (hNest₂ : ∀ s ∈ Icc (-(M : ℤ)) L, ∀ i j, -(M : ℤ) ≤ i → i ≤ j → j ≤ L →
      pass₂ j (orderedSegment e (Equiv.refl _) ((K : ℤ)+s).toNat ((K : ℤ)+j).toNat ∪
        orderedSegment f (Equiv.refl _) ((g : ℤ)-s).toNat ((g : ℤ)-j).toNat) →
      pass₂ i (orderedSegment e (Equiv.refl _) ((K : ℤ)+s).toNat ((K : ℤ)+i).toNat ∪
        orderedSegment f (Equiv.refl _) ((g : ℤ)-s).toNat ((g : ℤ)-i).toNat)) :
    let X := clippedCutoff (-(M : ℤ)) L (fun i =>
      pass₁ i (orderedSegment e (Equiv.refl _) 0 ((K : ℤ)+i).toNat ∪
               orderedSegment f (Equiv.refl _) 0 ((g : ℤ)-i).toNat))
    let Y := clippedCutoff (-(M : ℤ)) L (fun j =>
      pass₂ j (orderedSegment e (Equiv.refl _) ((K : ℤ)+X).toNat ((K : ℤ)+j).toNat ∪
               orderedSegment f (Equiv.refl _) ((g : ℤ)-X).toNat ((g : ℤ)-j).toNat))
    let e' := (Fin.castLEEmb hk).trans e
    let f' := (Fin.castLEEmb hl).trans f
    let lo := max (-(M : ℤ)) (z-L)
    let hi := min L (z - (-(M : ℤ)))
    let stop := clippedCutoff (lo-1) hi (fun i =>
      pass₁ i (orderedSegment e' (Equiv.refl _) 0 ((K : ℤ)+i).toNat ∪
               orderedSegment f' (Equiv.refl _) 0 ((g : ℤ)-i).toNat))
    z ≤ X+Y ↔ lo ≤ stop ∧ (z-stop ≤ -(M : ℤ) ∨
      pass₂ (z-stop) (orderedSegment e' (Equiv.refl _) ((K : ℤ)+stop).toNat ((K : ℤ)+z-stop).toNat ∪
        orderedSegment f' (Equiv.refl _) ((g : ℤ)-stop).toNat ((g : ℤ)-(z-stop)).toNat)) := by
  intro X Y e' f' lo hi stop
  let low := -(M : ℤ)
  let P i := pass₁ i (trialRow e f 0 0 K g i)
  let Q s j := pass₂ j (trialRow e f ((K : ℤ)+s).toNat ((g : ℤ)-s).toNat K g j)
  let P' i := pass₁ i (trialRow e' f' 0 0 K g i)
  let Q' i := pass₂ (z-i) (trialRow e' f' ((K : ℤ)+i).toNat ((g : ℤ)-i).toNat K g (z-i))
  have hLH : low ≤ L := by dsimp [low]; omega
  have hX : low ≤ X ∧ X ≤ L := clippedCutoff_bounds low L hLH P
  have hY : low ≤ Y ∧ Y ≤ L := clippedCutoff_bounds low L hLH (Q X)
  have hFit (i : ℤ) (hi₁ : i ∈ Icc lo hi) :
      ((K : ℤ)+i).toNat+((K : ℤ)+(z-i)).toNat = (2*(K : ℤ)+z).toNat ∧
      ((g : ℤ)-i).toNat+((g : ℤ)-(z-i)).toNat = (2*(g : ℤ)-z).toNat := by
    have hhi : i ≤ min L (z+M) := by
      simpa only [hi,sub_neg_eq_add] using (mem_Icc.mp hi₁).2
    have H := frozen_split_lengths K g M L z i hK hg (mem_Icc.mp hi₁).1 hhi
    have he₁ : (K : ℤ)+(z-i) = (K : ℤ)+z-i := by ring
    have he₂ : (g : ℤ)-(z-i) = (g : ℤ)-z+i := by ring
    simpa only [he₁,he₂] using H
  have hP (i : ℤ) (h : i ∈ Icc lo hi) : P' i ↔ i ≤ X := by
    have ⟨h₁,h₂⟩ := mem_Icc.mp h
    have h₁' : low ≤ i := by dsimp only [lo,low] at *; omega
    have h₂' : i ≤ L := by dsimp only [hi] at h₂; omega
    have ⟨hI,hO⟩ := hFit i h
    have hr := trial_row_from_frozen e f hk hl 0 0 K g i (by omega) (by omega)
    change pass₁ i (trialRow e' f' 0 0 K g i) ↔ _
    rw [hr]
    exact (trial_clip_survival low L i P h₁' h₂' (hBottom₁ _) hNest₁).symm
  have hQ (i : ℤ) (h : i ∈ Icc lo hi) (hei : i = X) : Q' i ↔ z-i ≤ Y := by
    have ⟨h₁,h₂⟩ := mem_Icc.mp h
    have h₁' : low ≤ z-i := by dsimp only [low,hi] at *; omega
    have h₂' : z-i ≤ L := by dsimp only [lo] at h₁; omega
    have ⟨hI,hO⟩ := hFit i h
    have hr := trial_row_from_frozen e f hk hl ((K : ℤ)+i).toNat ((g : ℤ)-i).toNat K g (z-i)
      hI.le hO.le
    change pass₂ (z-i) (trialRow e' f' ((K : ℤ)+i).toNat ((g : ℤ)-i).toNat K g (z-i)) ↔ _
    rw [hr,hei]
    exact (trial_clip_survival low L (z-X) (Q X) (hei ▸ h₁') (hei ▸ h₂') (hBottom₂ _)
      (hNest₂ X (mem_Icc.mpr hX))).symm
  have H := frozen_pair_survival_criterion low L z X Y (by dsimp [low]; omega) hz₂
    hY.1 hY.2 P' Q' hP hQ hX.1 hX.2
  have he : (K : ℤ)+(z-stop) = (K : ℤ)+z-stop := by ring
  change z ≤ X+Y ↔ lo ≤ stop ∧ (z-stop ≤ low ∨ pass₂ (z-stop) (trialRow e' f'
    ((K : ℤ)+stop).toNat ((g : ℤ)-stop).toNat K g (z-stop))) at H
  simpa only [trialRow,he] using H

end WindowRanks
