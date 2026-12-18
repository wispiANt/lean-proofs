module
public import Loom.Local
public import Loom.Exact
public import Loom.Covers
import Loom.Moments
@[expose] public section
namespace Loom
open Finset
variable {V : Type} [DecidableEq V] {m r : ℕ}
  {H : Fin m → Family V} {w : Fin m → Finset V → ℝ}
theorem delta_eq (hr : 2 ≤ r) : delta r = ((r : ℝ)-1)/r := by
  have : (0 : ℝ) < r := by positivity
  unfold delta threshold
  field_simp
  ring

namespace Data
variable (d : Data r H w)
include d

theorem peak {i} {e} (he : e ∈ H i) (hn : ¬ Exact H i e) :
    ∃ j, i ≠ j ∧ ∃ f ∈ H j, 2 ≤ (e ∩ f).card ∧
      ∀ l, i ≠ l → ∀ g ∈ H l, (e ∩ g).card ≤ (e ∩ f).card := by
  classical
  unfold Exact at hn
  push Not at hn
  obtain ⟨j,ij,f,hf,hne⟩ := hn
  let S := (univ.erase i).sigma H
  have mem (l) (il : i ≠ l) (g) (hg : g ∈ H l) : (⟨l,g⟩ : Σ _ : Fin m, Finset V) ∈ S :=
    mem_sigma.mpr ⟨mem_erase.mpr ⟨il.symm, mem_univ _⟩,hg⟩
  obtain ⟨⟨a,b⟩,hab,hmax⟩ := exists_max_image S (fun p => (e ∩ p.2).card)
    ⟨_,mem j ij f hf⟩
  obtain ⟨ha,hb⟩ := mem_sigma.mp hab
  refine ⟨a,(mem_erase.mp ha).1.symm,b,hb,?_,fun l il g hg => hmax _ (mem l il g hg)⟩
  have hpos := card_pos.mpr (d.hs.2 i j ij e he f hf)
  exact le_trans (show 2 ≤ (e ∩ f).card by omega) (hmax _ (mem j ij f hf))

theorem weight_bound {i j} (ij : i ≠ j) {e f} (he : e ∈ H i) (hf : f ∈ H j) :
    w i e * (((e ∩ f).card : ℝ)-1) ≤ delta r := by
  rw [inter_comm]
  have h := single_le_sum (f := fun g => w i g * (((f ∩ g).card : ℝ)-1))
    (fun g hg => mul_nonneg (d.pos i g hg).le (sub_nonneg.mpr
      (by exact_mod_cast card_pos.mpr (d.hs.2 j i ij.symm f hf g hg)))) he
  rw [d.cross_sum ij.symm hf] at h
  exact h.trans (sub_le_self _ (d.dn _ _))

theorem other_sum [Fintype V] {i} {e} (he : e ∈ H i) (k : ℝ) (hk : 2 ≤ k)
    (maxi : ∀ j, i ≠ j → ∀ g ∈ H j, ((e ∩ g).card : ℝ) ≤ k) :
    edgeMass (pairMass H w) e ≤ fact (H i) (w i) e +
      (((m : ℝ)-1)*k*delta r - 2*((∑ j, edgeDefect H w j e)-edgeDefect H w i e)) := by
  have aux (j) (hj : j ∈ univ.erase i) :
      fact (H j) (w j) e ≤ k*delta r - 2*edgeDefect H w j e := by
    have ij := (mem_erase.mp hj).1.symm
    linarith only [d.opposite ij he k (maxi j ij),mul_nonneg (sub_nonneg.mpr hk) (d.dn j e)]
  have h := sum_le_sum aux
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin, Nat.cast_sub (by have := i.isLt; omega : 1 ≤ m), Nat.cast_one, ← mul_sum,
    sum_erase_eq_sub (f := fun j => edgeDefect H w j e) (mem_univ i)] at h
  rw [edgeMass_formula]
  change ∑ j, fact (H j) (w j) e ≤ _
  rw [← add_sum_erase _ _ (mem_univ i)]
  linarith

theorem nonexact [Fintype V] (hr : 3 ≤ r) (hm : m = r+2) {i e} (he : e ∈ H i)
    (hn : ¬ Exact H i e) :
    edgeMass (pairMass H w) e ≤
      m*((r : ℝ)-1) - ((r : ℝ)-3)*edgeDefect H w i e - 2*(∑ j, edgeDefect H w j e) ∧
    (edgeMass (pairMass H w) e = m*((r : ℝ)-1) →
      ((∃ j, i ≠ j ∧ e ∈ H j) ∧ w i e = 1/(r : ℝ)) ∨
      (w i e = delta r ∧ ∀ j, i ≠ j → ∀ g ∈ H j, (e ∩ g).card ≤ 2)) := by
  obtain ⟨j,ij,f,hf,hk,maxi⟩ := d.peak he hn
  let k : ℝ := (e ∩ f).card
  have k2 : 2 ≤ k := by unfold k; exact_mod_cast hk
  have kr : k ≤ r := by unfold k; exact_mod_cast (card_le_card (show e ∩ f ⊆ e from inter_subset_left)).trans (d.hs.1 i e he).le
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have mr : (m : ℝ) = r+2 := by exact_mod_cast hm
  have h1 := d.own ij he hf (by omega)
  have h2 := d.other_sum he k k2 (fun l il g hg => by unfold k; exact_mod_cast maxi l il g hg)
  have h3 : w i e ≤ delta r/(k-1) := (le_div_iff₀ (by linarith)).2 (d.weight_bound ij he hf)
  have rs : 0 < (r : ℝ)-1 := by linarith
  have de := delta_eq (r := r) (by omega)
  have slack := LoomMoments.local_slack r k r3 k2 kr
  dsimp only at slack
  rw [← de] at slack
  have step : edgeMass (pairMass H w) e + ((r : ℝ)-3)*edgeDefect H w i e +
      2*(∑ j, edgeDefect H w j e) ≤
      ((r : ℝ)-1)*(delta r+r-k+w i e)+(r+1)*k*delta r := by
    rw [mr] at h2
    change _ ≤ _ * (delta r + r - k - _ + _) at h1
    linarith only [h1,h2]
  rw [mr]
  constructor
  · linarith only [slack,step,mul_le_mul_of_nonneg_left h3 rs.le]
  intro tight
  have a := mul_nonneg (sub_nonneg.mpr r3) (d.dn i e)
  have b := sum_nonneg (s := univ) (fun j _ => d.dn j e)
  have we : w i e = delta r/(k-1) := by
    apply h3.eq_of_not_lt
    intro lt
    linarith only [tight,step,a,b,slack,mul_lt_mul_of_pos_left lt rs]
  have endpt : k = 2 ∨ k = r := by
    by_contra! bad
    have kp : 0 < k-1 := by linarith
    have rp : (0 : ℝ) < r := by linarith
    have strict : ((r : ℝ)-1)*(delta r+r-k+delta r/(k-1))+(r+1)*k*delta r <
        (r+2)*((r : ℝ)-1) := by
      rw [de]
      field_simp
      linarith only [mul_pos (sub_pos.mpr (k2.lt_of_ne bad.1.symm))
        (sub_pos.mpr (kr.lt_of_ne bad.2))]
    rw [we] at step
    linarith only [tight,step,a,b,strict]
  rcases endpt with eq|eq
  · right
    have kn : (e ∩ f).card = 2 := by unfold k at eq; exact_mod_cast eq
    exact ⟨by rw [we,eq]; norm_num,fun l il g hg => (maxi l il g hg).trans kn.le⟩
  · left
    have kn : (e ∩ f).card = r := by unfold k at eq; exact_mod_cast eq
    have ef := (eq_of_subset_of_card_le inter_subset_left ((d.hs.1 i e he).trans kn.symm).le).symm.trans
      (eq_of_subset_of_card_le inter_subset_right ((d.hs.1 j f hf).trans kn.symm).le)
    exact ⟨⟨j,ij,ef.symm ▸ hf⟩,by rw [we,eq,de]; field_simp⟩
end Data
end Loom
