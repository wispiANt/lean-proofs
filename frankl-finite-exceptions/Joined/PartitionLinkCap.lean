module

public import Joined.PartitionLinkEvents
public import Joined.PartitionLowMoments

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

def partitionLinkCap (V W : Finset ℕ) (k l : ℕ)
    (F : Finset ℕ → Finset ℕ → ℝ) (c : ℝ) : Prop :=
  (∀ x ∈ V, deg V k (partitionFirstMarginal W l F) x ≤ c) ∧
    (∀ y ∈ W, deg W l (partitionSecondMarginal V k F) y ≤ c)

theorem partition_link_decreasing {V : Finset ℕ} {k : ℕ} (hk : k ≤ V.card)
    (f : Finset ℕ → ℝ) (hf : Inc V (fun A => -f A))
    {x y : ℕ} (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≤ y) :
    deg V k f y ≤ deg V k f x := by
  rcases hxy.eq_or_lt with rfl | h
  · rfl
  have he (i : ℕ) : deg V k (fun A => -f A) i = -deg V k f i := by
    have h := avg_mul_left (V := V.erase i) (a := k-1) (f := fun A => f (insert i A)) (-1)
    simpa only [neg_one_mul, deg] using h
  have hdeg := deg_mono hf hx hy h (show k-1 < V.card by
    have : 0 < V.card := card_pos.mpr ⟨x,hx⟩
    omega)
  change deg V k (fun A => -f A) x ≤ deg V k (fun A => -f A) y at hdeg
  rwa [he,he,neg_le_neg_iff] at hdeg

theorem partition_marginal_decreasing {V W : Finset ℕ} {l : ℕ}
    (F : Finset ℕ → Finset ℕ → ℝ) (hF : PartitionIncreasing V W (fun A B => -F A B)) :
    Inc V (fun A => -partitionFirstMarginal W l F A) := by
  intro A hA x hx y hy hyA hxy
  apply neg_le_neg
  exact avg_mono fun B _ _ => neg_le_neg_iff.mp (hF.1 B A hA x hx y hy hyA hxy)

theorem partition_flip_increasing {V W : Finset ℕ} (F : Finset ℕ → Finset ℕ → ℝ)
    (hF : PartitionIncreasing V W F) :
    PartitionIncreasing W V (fun B A => F A B) := ⟨hF.2,hF.1⟩

theorem partition_link_cap_mean {V W : Finset ℕ} {h k l : ℕ}
    (hV : V.card = h*k) (hh : 0 < h) (hk : 0 < k)
    (F : Finset ℕ → Finset ℕ → ℝ) {η : ℝ}
    (hlink : ∀ x ∈ V, deg V k (partitionFirstMarginal W l F) x ≤ η) :
    partitionMean V W k l F ≤ η := by
  have hk' : k ≤ V.card := hV ▸ Nat.le_mul_of_pos_left k hh
  have hs : ∑ x ∈ V, deg V k (partitionFirstMarginal W l F) x =
    V.card * partitionMean V W k l F := by
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    exact sum_deg hk' _
  have h := sum_le_sum (s := V) hlink
  rw [hs, sum_const, nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast (show 0 < V.card by omega))

theorem partition_first_two {V : Finset ℕ} (hV : 2 ≤ V.card) :
    ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ (∀ z ∈ V, x ≤ z) ∧ (∀ z ∈ V, z ≠ x → y ≤ z) := by
  let h : V.Nonempty := card_pos.mp (by omega)
  let x := V.min' h
  have hx : x ∈ V := min'_mem V h
  have hc := card_erase_of_mem hx
  let h' : (V.erase x).Nonempty := card_pos.mp (by omega)
  let y := (V.erase x).min' h'
  have hy := mem_erase.mp (min'_mem (V.erase x) h')
  exact ⟨x,hx,y,hy.2,hy.1.symm,fun z hz => min'_le V z hz,
    fun z hz hz' => min'_le (V.erase x) z (mem_erase.mpr ⟨hz',hz⟩)⟩

noncomputable def partitionLeftAfter (V W : Finset ℕ) (k l : ℕ)
    (F : Finset ℕ → Finset ℕ → ℝ) (P Q : Finset ℕ) (y : ℕ) : ℝ :=
  deg (sdiff V P) k (partitionFirstMarginal (sdiff W Q) l F) y

theorem partition_left_after_eq {V W P Q : Finset ℕ} (k l y : ℕ)
    (F : Finset ℕ → Finset ℕ → ℝ) :
    partitionLeftAfter V W k l F P Q y =
      avg (sdiff (V.erase y) P) (k-1) (fun A => avg (sdiff W Q) l (F (insert y A))) := by
  have he : (sdiff V P).erase y = sdiff (V.erase y) P := by ext x; simp [and_assoc]
  rw [partitionLeftAfter, deg, he]
  rfl

theorem partition_link_cap_after {V W P Q : Finset ℕ} {k l x y : ℕ}
    (hk : k ≤ (sdiff V P).card) (F : Finset ℕ → Finset ℕ → ℝ)
    (hF : PartitionIncreasing V W (fun A B => -F A B))
    (hx : x ∈ V) (hy : y ∈ V) (hmin : ∀ z ∈ V, x ≤ z)
    (hnext : ∀ z ∈ V, z ≠ x → y ≤ z)
    {d : ℝ} (hgood : ¬(x ∈ P ∧ y ∈ P))
    (hfirst : x ∉ P → partitionLeftAfter V W k l F P Q x ≤ d)
    (hsecond : y ∉ P → partitionLeftAfter V W k l F P Q y ≤ d)
    (z : ℕ) (hz : z ∈ sdiff V P) :
    partitionLeftAfter V W k l F P Q z ≤ d := by
  let f := partitionFirstMarginal (sdiff W Q) l F
  have hF' : Inc (sdiff V P) (fun A => -f A) :=
    (partition_marginal_decreasing (W := sdiff W Q) (l := l) F
      ⟨hF.1, fun A => (hF.2 A).mono sdiff_subset⟩).mono sdiff_subset
  obtain ⟨hzV,hzP⟩ := mem_sdiff.mp hz
  by_cases hxP : x ∈ P
  · have hyP : y ∉ P := fun h => hgood ⟨hxP,h⟩
    have hzy : y ≤ z := hnext z hzV (fun h => hzP (h ▸ hxP))
    exact (partition_link_decreasing hk f hF' (mem_sdiff.mpr ⟨hy,hyP⟩) hz hzy).trans (hsecond hyP)
  · exact (partition_link_decreasing hk f hF' (mem_sdiff.mpr ⟨hx,hxP⟩) hz (hmin z hzV)).trans
      (hfirst hxP)

end WindowCompare
