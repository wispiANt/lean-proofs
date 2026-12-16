module

public import EK.CountingCharges

@[expose] public section


open Finset EMC Equiv
noncomputable section
namespace EK.Counting
variable {k : ℕ} {F : Family k} {A B C D Y Z : Block k}

/-- Variant of pair_point. Charge the two possible third successes directly,
which gives a second estimate even when the missing (k+2)-layer is large. -/
lemma pair_point_tri (hk : 2 ≤ k) (h : NoFour F) (up : Up F)
    (r : Rows A B C D) (sy : Y ⊆ A) (cy : Y.card = k-1) (sz : Y ⊆ Z)
    (d : Disjoint (rem A B D) (rem Z B C)) :
    pair F Y B ≤ charge F A B D + charge F Z B C +
    tri F A B C + tri F A B D := by
  have cb := r.cb
  have cd := r.cd
  have yb := r.ab.mono_left sy
  have split (hy : Y ∈ F) (hb : B ∈ F) :
      rem A B D ∉ F ∨ rem Z B C ∉ F := by
    by_cases hx : rem A B D ∈ F
    · have u : Disjoint (A ∪ B ∪ D) (rem A B D) := disjoint_sdiff
      have v : Disjoint (Z ∪ B ∪ C) (rem Z B C) := disjoint_sdiff
      simp only [disjoint_union_left] at u v
      have cr := rem_card r.ab r.ad r.bd
      have ca := r.ca
      exact Or.inr (bad h hy hb hx (by omega) (by omega) (by omega)
        yb (u.1.1.mono_left sy) u.1.2 (v.1.1.mono_left sz) v.1.2 d)
    exact Or.inl hx
  simp only [tri,pair,charge,ind]
  by_cases hy : Y ∈ F
  · by_cases hb : B ∈ F
    · have ha := up _ hy _ sy
      have hz := up _ hy _ sz
      by_cases hc : C ∈ F
      · simp [hy,hb,ha,hz,hc]
        split_ifs <;> norm_num
      by_cases hd : D ∈ F
      · simp [hy,hb,ha,hz,hc,hd]
        split_ifs <;> norm_num
      rcases split hy hb with m|m <;> simp [hy,hb,ha,hz,hc,hd,m] <;>
        split_ifs <;> norm_num
    simp [hb]
  simp [hy]
  split_ifs <;> norm_num

lemma pair_bound_tri (hk : 2 ≤ k) (h : NoFour F) (up : Up F) :
    two (k-1) k (pair F) ≤ 2 * three (charge F) +
      2 * three (tri F) := by
  obtain ⟨A,B,C,D,r⟩ := rows k
  obtain ⟨Y,sy,cy⟩ := exists_subset_card_eq (show k-1 ≤ A.card by rw [r.ca]; omega)
  let Z := Y ∪ spare A B C D
  obtain ⟨cz,zb,zc,d⟩ := with_spare r sy cy hk
  have sz : Y ⊆ Z := subset_union_left
  have yb := r.ab.mono_left sy
  have da (σ : Perm (Point k)) : Disjoint (rem (act σ A) (act σ B) (act σ D))
      (rem (act σ Z) (act σ B) (act σ C)) := by
    rw [← act_rem, ← act_rem]
    simpa [act,Finset.disjoint_map] using d
  have b := avg_mono (A := univ) (fun (σ : Perm (Point k)) _ =>
    pair_point_tri hk h up (r.act σ) (map_subset_map.mpr sy)
      (by simp [cy]) (map_subset_map.mpr sz) (da σ))
  simp only [avg_add] at b
  rw [avg2 cy r.cb yb (pair F), avg3 r.ca r.cb r.cd r.ab r.ad r.bd (charge F),
    avg3 cz r.cb r.cc zb zc r.bc (charge F)] at b
  rw [avg3 r.ca r.cb r.cc r.ab r.ac r.bc (tri F),
    avg3 r.ca r.cb r.cd r.ab r.ad r.bd (tri F)] at b
  unfold two three
  linarith

end EK.Counting
