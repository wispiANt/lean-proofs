module

public import EK.CountingCore

@[expose] public section


open Finset EMC Equiv
noncomputable section
namespace EK.Counting

variable {k : ℕ} {F : Family k} {A B C D Y Z : Block k}

/-- The three ways of having exactly two successes are mutually exclusive
    and distinct from a triple success. Each is charged to a missing complement. -/
lemma charge_point (hk : 2 ≤ k) (h : NoFour F) (r : Rows A B C D) :
    tri F A B C + charge F A B C + charge F A C B + charge F B C A ≤
    ind (univ \ F) (rem A B C) := by
  have ha := r.ca
  have hb := r.cb
  have hc := r.cc
  have forced := fun (a : A ∈ F) (b : B ∈ F) (c : C ∈ F) =>
    bad_rem h a b c (by omega) (by omega) (by omega) r.ab r.ac r.bc
  have e : rem A C B = rem A B C := by unfold rem; rw [union_right_comm]
  have e' : rem B C A = rem A B C := by unfold rem; rw [union_comm _ A, union_assoc]
  simp only [tri, pair, charge, ind, mem_sdiff, mem_univ, true_and, e, e']
  by_cases a : A ∈ F <;> by_cases b : B ∈ F <;> by_cases c : C ∈ F <;>
    by_cases m : rem A B C ∈ F <;> first | exact (forced a b c m).elim | norm_num [*]

lemma charge_bound (hk : 2 ≤ k) (h : NoFour F) :
    three (tri F) + 3 * three (charge F) ≤ avg (layer (k+1) univ) (ind (univ \ F)) := by
  obtain ⟨A,B,C,D,r⟩ := rows k
  have hr : (rem A B C).card = k+1 := by
    rw [rem_card r.ab r.ac r.bc, r.ca, r.cb, r.cc]; omega
  have b := avg_mono (A := univ) (fun (σ : Perm (Point k)) _ => charge_point hk h (r.act σ))
  simp only [avg_add, ← act_rem] at b
  rw [avg1 hr, avg3 r.ca r.cb r.cc r.ab r.ac r.bc (tri F),
    avg3 r.ca r.cb r.cc r.ab r.ac r.bc (charge F),
    avg3 r.ca r.cc r.cb r.ac r.ab r.bc.symm (charge F),
    avg3 r.cb r.cc r.ca r.bc r.ab.symm r.ac.symm (charge F)] at b
  unfold three
  linarith

def spare (A B C D : Block k) := univ \ (A ∪ B ∪ C ∪ D)

lemma with_spare (r : Rows A B C D) (sy : Y ⊆ A) (cy : Y.card = k-1) (hk : 2 ≤ k) :
    let Z := Y ∪ spare A B C D
    Z.card = k ∧ Disjoint Z B ∧ Disjoint Z C ∧
      Disjoint (rem A B D) (rem Z B C) := by
  have u : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨r.ac,r.bc⟩
  have v : Disjoint (A ∪ B ∪ C) D := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨r.ad,r.bd⟩,r.cd'⟩
  have cs : (spare A B C D).card = 1 := by
    rw [spare, card_sdiff_of_subset (subset_univ _), card_union_of_disjoint v,
      card_union_of_disjoint u, card_union_of_disjoint r.ab,
      r.ca,r.cb,r.cc,r.cd,card_univ,Fintype.card_fin]
    omega
  have ds : Disjoint (A ∪ B ∪ C ∪ D) (spare A B C D) := disjoint_sdiff
  simp only [disjoint_union_left] at ds
  refine ⟨?_,disjoint_union_left.mpr ⟨r.ab.mono_left sy,ds.1.1.2.symm⟩,
    disjoint_union_left.mpr ⟨r.ac.mono_left sy,ds.1.2.symm⟩,?_⟩
  · rw [card_union_of_disjoint (ds.1.1.1.mono_left sy), cy, cs]; omega
  · simp only [rem,spare,disjoint_left,mem_sdiff,mem_union,mem_univ]
    grind

/-- The small block stays fixed when the removed point trades places with
    the spare. Thus both possible missing extensions have the same cost. -/
lemma pair_point (hk : 2 ≤ k) (h : NoFour F) (up : Up F)
    (r : Rows A B C D) (sy : Y ⊆ A) (cy : Y.card = k-1) (sz : Y ⊆ Z)
    (d : Disjoint (rem A B D) (rem Z B C)) :
    pair F Y B ≤ charge F A B D + charge F Z B C +
    ind (univ \ F) (rem Y B C) + ind (univ \ F) (rem Y B D) := by
  have cb := r.cb
  have cc := r.cc
  have cd := r.cd
  have yb := r.ab.mono_left sy
  have yc := r.ac.mono_left sy
  have yd := r.ad.mono_left sy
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
  simp only [pair,charge,ind,mem_sdiff,mem_univ,true_and]
  by_cases hy : Y ∈ F
  · by_cases hb : B ∈ F
    · have ha := up _ hy _ sy
      have hz := up _ hy _ sz
      by_cases hc : C ∈ F
      · have mc := bad_rem h hy hb hc (by omega) (by omega) (by omega) yb yc r.bc
        simp [hy,hb,ha,hz,hc,mc]
        split_ifs <;> norm_num
      by_cases hd : D ∈ F
      · have md := bad_rem h hy hb hd (by omega) (by omega) (by omega) yb yd r.bd
        simp [hy,hb,ha,hz,hc,hd,md]
        split_ifs <;> norm_num
      rcases split hy hb with m|m <;> simp [hy,hb,ha,hz,hc,hd,m] <;>
        split_ifs <;> norm_num
    simp [hb]
    split_ifs <;> norm_num
  simp [hy]
  split_ifs <;> norm_num

lemma pair_bound (hk : 2 ≤ k) (h : NoFour F) (up : Up F) :
    two (k-1) k (pair F) ≤ 2 * three (charge F) +
      2 * avg (layer (k+2) univ) (ind (univ \ F)) := by
  obtain ⟨A,B,C,D,r⟩ := rows k
  obtain ⟨Y,sy,cy⟩ := exists_subset_card_eq (show k-1 ≤ A.card by rw [r.ca]; omega)
  let Z := Y ∪ spare A B C D
  obtain ⟨cz,zb,zc,d⟩ := with_spare r sy cy hk
  have sz : Y ⊆ Z := subset_union_left
  have yb := r.ab.mono_left sy
  have m₁ : (rem Y B C).card = k+2 := by
    rw [rem_card yb (r.ac.mono_left sy) r.bc,cy,r.cb,r.cc]; omega
  have m₂ : (rem Y B D).card = k+2 := by
    rw [rem_card yb (r.ad.mono_left sy) r.bd,cy,r.cb,r.cd]; omega
  have da (σ : Perm (Point k)) : Disjoint (rem (act σ A) (act σ B) (act σ D))
      (rem (act σ Z) (act σ B) (act σ C)) := by
    rw [← act_rem, ← act_rem]
    simpa [act,Finset.disjoint_map] using d
  have b := avg_mono (A := univ) (fun (σ : Perm (Point k)) _ =>
    pair_point hk h up (r.act σ) (map_subset_map.mpr sy)
      (by simp [cy]) (map_subset_map.mpr sz) (da σ))
  simp only [avg_add] at b
  rw [avg2 cy r.cb yb (pair F), avg3 r.ca r.cb r.cd r.ab r.ad r.bd (charge F),
    avg3 cz r.cb r.cc zb zc r.bc (charge F)] at b
  simp only [← act_rem] at b
  rw [avg1 m₁, avg1 m₂] at b
  unfold two three
  linarith

theorem errors (hk : 2 ≤ k) (h : NoFour F) (up : Up F) :
    let b := avg (layer (k+1) univ) (ind (univ \ F))
    let D := avg (layer (k+2) univ) (ind (univ \ F))
    let t := three (tri F)
    let e := two (k-1) k (pair F)
    0 ≤ t ∧ t ≤ b ∧ e ≤ 2/3*(b-t)+2*D := by
  have ht : 0 ≤ three (tri F) := by
    unfold three tri pair avg
    repeat' first | apply div_nonneg | apply sum_nonneg; intro _ _ | apply mul_nonneg |
      positivity
    all_goals unfold ind; split <;> norm_num
  have hc : 0 ≤ three (charge F) := by
    unfold three avg
    repeat' first | apply div_nonneg | apply sum_nonneg; intro _ _ | positivity
    all_goals unfold charge; split <;> norm_num
  have h₁ := charge_bound hk h
  have h₂ := pair_bound hk h up
  dsimp only
  exact ⟨ht, by linarith, by linarith⟩

end EK.Counting
