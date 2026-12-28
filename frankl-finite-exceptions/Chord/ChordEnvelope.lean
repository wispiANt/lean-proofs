module

public import Chord.ChordClosedQuantile
public import Chord.ChordLocalPersistence
public import Chord.IIDEnvelopeCompactness
public import Chord.PersistenceInterval

@[expose] public section

/-! The chord excess at an extremal iid law as a function of total mean. -/

open Set MeasureTheory Filter
open scoped unitInterval Topology

namespace Chord

noncomputable def closedBinomialChord {n k : ℕ} (hk : k < n) (f p : ℝ) : ℝ :=
  (1-f)*closedBinQuantile (show k < n+1 by omega) (Set.projIcc 0 1 zero_le_one p) +
    f*closedBinQuantile (show k+1 < n+1 by omega) (Set.projIcc 0 1 zero_le_one p)

theorem closedBinomialChord_eq {n k : ℕ} (hk : k < n) (f : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    closedBinomialChord hk f p = binomialChord hk f p := by
  have he : ((Set.projIcc 0 1 zero_le_one p : I) : ℝ) = p :=
    congrArg Subtype.val (Set.projIcc_of_mem _ (Ioo_subset_Icc_self hp))
  unfold closedBinomialChord binomialChord
  have hp' : ((Set.projIcc 0 1 zero_le_one p : I) : ℝ) ∈ Ioo (0 : ℝ) 1 := he.symm ▸ hp
  rw [closedBinQuantile_eq _ _ hp',closedBinQuantile_eq _ _ hp',he]

theorem continuous_closedBinomialChord {n k : ℕ} (hk : k < n) (f : ℝ) :
    Continuous (closedBinomialChord hk f) :=
  (continuous_const.mul ((continuous_closedBinQuantile _).comp continuous_projIcc)).add
    (continuous_const.mul ((continuous_closedBinQuantile _).comp continuous_projIcc))

theorem antitone_closedBinomialChord {n k : ℕ} (hk : k < n) {f : ℝ} (hf : f ∈ Icc 0 1) :
    Antitone (closedBinomialChord hk f) := by
  intro p q hpq
  have h := (Set.monotone_projIcc zero_le_one) hpq
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((closedBinQuantile_strictAnti _).antitone h) (sub_nonneg.mpr hf.2))
    (mul_le_mul_of_nonneg_left ((closedBinQuantile_strictAnti _).antitone h) hf.1)

noncomputable def maximalQuotaTail (d : ℕ) (b x : ℝ) : ℝ :=
  maximizingIIDValue d b (Set.projIcc 0 1 zero_le_one (x/d))

noncomputable def chordExcess {n k : ℕ} (hk : k < n) (b f x : ℝ) : ℝ :=
  x-closedBinomialChord hk f (maximalQuotaTail (n+1) b x)

theorem upperSemicontinuous_chordExcess {n k : ℕ} (hk : k < n) (b : ℝ)
    {f : ℝ} (hf : f ∈ Icc 0 1) : UpperSemicontinuous (chordExcess hk b f) := by
  let M := maximalQuotaTail (n+1) b
  let G (p : ℝ) := -closedBinomialChord hk f p
  have hM : UpperSemicontinuous M :=
    (upperSemicontinuous_maximizingIIDValue (n+1) b).comp
      (continuous_projIcc.comp (continuous_id.div_const _))
  have hG : Continuous G := (continuous_closedBinomialChord hk f).neg
  have hm : Monotone G := fun _ _ h => neg_le_neg (antitone_closedBinomialChord hk hf h)
  have hMG : UpperSemicontinuous (fun x => G (M x)) := by
    intro x y hy
    have hnear : ∀ᶠ z in 𝓝 (M x), G z < y := hG.continuousAt (Iio_mem_nhds hy)
    obtain ⟨u,hu₁,hu₂⟩ :=
      hnear.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (M x) ≤ 𝓝 (M x))
        |>.and (self_mem_nhdsWithin (s := Ioi (M x))) |>.exists
    filter_upwards [hM x u hu₂] with t ht
    exact (hm ht.le).trans_lt hu₁
  have he : chordExcess hk b f = fun z : ℝ => id z + G (M z) := by
    funext z
    exact sub_eq_add_neg _ _
  rw [he]
  exact continuous_id.upperSemicontinuous.add hMG

end Chord
