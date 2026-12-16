module

public import EK.CountingCore

@[expose] public section


open Finset EMC Equiv
noncomputable section
namespace EK.Counting

private theorem p0_expand {x y z w : ℝ} (hn : x*y*z*w = 0) :
    (1-x)*(1-y)*(1-z)*(1-w) =
    1-(x+y+z+w)+(x*y+x*z+x*w+y*z+y*w+z*w)-(x*y*z+x*y*w+x*z*w+y*z*w) := by
  linear_combination hn

private theorem single_expand {x y z w : ℝ} (hn : x*y*z*w = 0) :
    x*(1-y)*(1-z)*(1-w) = x-(x*y+x*z+x*w)+(x*y*z+x*y*w+x*z*w) := by
  linear_combination -hn

private theorem lower_bound {x y z w u : ℝ}
    (hu : 0 ≤ u) (hux : u ≤ x) (hy : 0 ≤ y ∧ y ≤ 1)
    (hz : 0 ≤ z ∧ z ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1) :
    u ≤ x*(1-y)*(1-z)*(1-w) + (u*y+u*z+u*w) := by
  have h : u*(1-y)*(1-z)*(1-w) ≤ x*(1-y)*(1-z)*(1-w) := by
    gcongr <;> linarith
  have h1 := mul_nonneg (mul_nonneg (mul_nonneg hu hy.1) hz.1) (sub_nonneg.mpr hw.2)
  have h2 := mul_nonneg (mul_nonneg hu hy.1) hw.1
  have h3 := mul_nonneg (mul_nonneg hu hz.1) hw.1
  linarith only [h, h1, h2, h3]

variable {k : ℕ} {F : Family k} {A B C D : Block k}

private def row (F : Family k) (X : Block k) (σ : Perm (Point k)) :=
  ind F (act σ X)

private lemma row_range (F : Family k) (X : Block k) (σ : Perm (Point k)) :
    0 ≤ row F X σ ∧ row F X σ ≤ 1 := by
  unfold row ind
  split <;> norm_num

private lemma row_two (F : Family k) {j : ℕ} (ha : A.card = j) (hb : B.card = k)
    (ab : Disjoint A B) :
    avg univ (fun σ => row F A σ * row F B σ) = two j k (pair F) :=
  avg2 ha hb ab (pair F)

private lemma row_three (F : Family k) (ha : A.card = k) (hb : B.card = k)
    (hc : C.card = k) (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) :
    avg univ (fun σ => row F A σ * row F B σ * row F C σ) = three (tri F) :=
  avg3 ha hb hc ab ac bc (tri F)

private lemma row_zero (hk : 2 ≤ k) (hf : NoFour F) (r : Rows A B C D)
    (σ : Perm (Point k)) : row F A σ * row F B σ * row F C σ * row F D σ = 0 := by
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd⟩ := r.act σ
  have h := fun ha hb hc => bad hf ha hb hc (by omega) (by omega) (by omega)
    ab ac bc ad bd cd
  unfold row ind
  split_ifs <;> first | simp; done | tauto

set_option maxHeartbeats 800000 in
theorem moments (hk : 2 ≤ k) (hf : NoFour F) (up : Up F) :
    let a := avg (layer k univ) (ind F)
    let c := avg (layer (k-1) univ) (ind F)
    let t := three (tri F)
    let q := two k k (pair F)
    let e := two (k-1) k (pair F)
    ∃ p0 : ℝ, 0 ≤ p0 ∧ 6*q = 4*a-1+p0+4*t ∧ 0 ≤ a-3*q+3*t ∧ c ≤ a-3*q+3*t+3*e := by
  obtain ⟨A,B,C,D,r⟩ := rows k
  obtain ⟨Y,sy,cy⟩ := exists_subset_card_eq (show k-1 ≤ A.card by rw [r.ca]; omega)
  let x := row F A
  let y := row F B
  let z := row F C
  let w := row F D
  let u := row F Y
  let p := fun σ => (1-x σ)*(1-y σ)*(1-z σ)*(1-w σ)
  let s := fun σ => x σ*(1-y σ)*(1-z σ)*(1-w σ)
  have hn (σ) : x σ*y σ*z σ*w σ = 0 := row_zero hk hf r σ
  have hx (σ) : 0 ≤ x σ ∧ x σ ≤ 1 := row_range F A σ
  have hy (σ) : 0 ≤ y σ ∧ y σ ≤ 1 := row_range F B σ
  have hz (σ) : 0 ≤ z σ ∧ z σ ≤ 1 := row_range F C σ
  have hw (σ) : 0 ≤ w σ ∧ w σ ≤ 1 := row_range F D σ
  have hux (σ) : u σ ≤ x σ := by
    have imp : act σ Y ∈ F → act σ A ∈ F := fun hfY => up _ hfY _ (map_subset_map.mpr sy)
    unfold u x row ind
    split_ifs <;> first | norm_num; done | tauto
  have pn : 0 ≤ avg univ p := by
    apply le_trans (avg_const (A := (univ : Finset (Perm (Point k)))) univ_nonempty 0).ge
    apply avg_mono
    intro σ _
    exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hx σ).2)
      (sub_nonneg.mpr (hy σ).2)) (sub_nonneg.mpr (hz σ).2)) (sub_nonneg.mpr (hw σ).2)
  have sn : 0 ≤ avg univ s := by
    apply le_trans (avg_const (A := (univ : Finset (Perm (Point k)))) univ_nonempty 0).ge
    apply avg_mono
    intro σ _
    exact mul_nonneg (mul_nonneg (mul_nonneg (hx σ).1
      (sub_nonneg.mpr (hy σ).2)) (sub_nonneg.mpr (hz σ).2)) (sub_nonneg.mpr (hw σ).2)
  have ep := avg_congr (A := univ) (fun σ _ => p0_expand (hn σ))
  have es := avg_congr (A := univ) (fun σ _ => single_expand (hn σ))
  have eu := avg_mono (A := univ) (fun σ _ =>
    lower_bound (row_range F Y σ).1 (hux σ) (hy σ) (hz σ) (hw σ))
  have x1 : avg univ x = avg (layer k univ) (ind F) := avg1 r.ca (ind F)
  have y1 : avg univ y = avg (layer k univ) (ind F) := avg1 r.cb (ind F)
  have z1 : avg univ z = avg (layer k univ) (ind F) := avg1 r.cc (ind F)
  have w1 : avg univ w = avg (layer k univ) (ind F) := avg1 r.cd (ind F)
  have u1 : avg univ u = avg (layer (k-1) univ) (ind F) := avg1 cy (ind F)
  simp only [avg_add, avg_sub, avg_const univ_nonempty, x1,y1,z1,w1] at ep es eu
  simp only [x,y,z,w, row_two F r.ca r.cb r.ab, row_two F r.ca r.cc r.ac,
    row_two F r.ca r.cd r.ad, row_two F r.cb r.cc r.bc, row_two F r.cb r.cd r.bd,
    row_two F r.cc r.cd r.cd', row_two F cy r.cb (r.ab.mono_left sy),
    row_two F cy r.cc (r.ac.mono_left sy), row_two F cy r.cd (r.ad.mono_left sy),
    row_three F r.ca r.cb r.cc r.ab r.ac r.bc, row_three F r.ca r.cb r.cd r.ab r.ad r.bd,
    row_three F r.ca r.cc r.cd r.ac r.ad r.cd', row_three F r.cb r.cc r.cd r.bc r.bd r.cd']
    at ep es eu
  refine ⟨avg univ p,pn,?_,?_,?_⟩
  · linarith only [ep]
  · linarith only [es,sn]
  · linarith only [es,eu,u1]

end EK.Counting
