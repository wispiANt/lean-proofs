module
public import Loom.Peak
public import Loom.Saturation
public import Loom.Linear
public section
namespace Loom.Data
open Finset
variable {V : Type} [DecidableEq V] {m r : ℕ}
  {H : Fin m → Family V} {w : Fin m → Finset V → ℝ}
variable (d : Data r H w)
include d

theorem linear_at (hr : 2 ≤ r) {i} {e} (he : e ∈ H i) (shared : ∃ j, i ≠ j ∧ e ∈ H j)
    (we : w i e = 1/(r : ℝ)) (g) (hg : g ∈ H i) (ne : e ≠ g) :
    (e ∩ g).card = 1 := by
  obtain ⟨j,ij,hj⟩ := shared
  have h := d.cross_sum ij.symm hj
  rw [← add_sum_erase _ _ he, inter_self, d.hs.1 _ _ he, we, delta_eq hr] at h
  have one (f) (hf : f ∈ H i) : (1 : ℝ) ≤ (e ∩ f).card := by
    exact_mod_cast card_pos.mpr (d.hs.2 j i ij.symm e hj f hf)
  have a := single_le_sum (f := fun f => w i f * (((e ∩ f).card : ℝ)-1))
    (fun f hf => mul_nonneg (d.pos i f (mem_erase.mp hf).2).le
      (sub_nonneg.mpr (one f (mem_erase.mp hf).2))) (mem_erase.mpr ⟨ne.symm,hg⟩)
  have eq : 1/(r : ℝ)*(r-1) = ((r : ℝ)-1)/r := by ring
  have le : ((e ∩ g).card : ℝ) ≤ 1 := by
    by_contra! hh
    linarith only [h,a,eq,d.dn i e,mul_pos (d.pos i g hg) (sub_pos.mpr hh)]
  exact_mod_cast le.antisymm (one g hg)

theorem separate (hr : 3 ≤ r) {i} {e g} (he : e ∈ H i) (hg : g ∈ H i) (ne : e ≠ g)
    (we : w i e = delta r) (wg : w i g = delta r) : (e ∩ g).card = 0 := by
  by_contra hn
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  have cap := d.cap i v
  unfold load at cap
  rw [← add_sum_erase _ _ he, ← add_sum_erase _ _ (mem_erase.mpr ⟨ne.symm,hg⟩),
    ite_eq_left (mem_inter.mp hv).1, ite_eq_left (mem_inter.mp hv).2, we,wg] at cap
  have rem : 0 ≤ ∑ f ∈ ((H i).erase e).erase g, if v ∈ f then w i f else 0 := by
    refine sum_nonneg fun f hf => ?_
    split
    · exact (d.pos i f (mem_erase.mp (mem_erase.mp hf).2).2).le
    exact le_rfl
  have more : 1 < delta r + delta r := by
    rw [delta_eq (by omega)]
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    field_simp
    linarith
  linarith

theorem planes [Fintype V] (hr : 3 ≤ r) (hm : m = r+2) (i : Fin m) : Plane r (H i) := by
  have sat := d.saturation hr hm (fun _ _ he hn => (d.nonexact hr hm he hn).1)
  have cases' (e) (he : e ∈ H i) :=
    (d.nonexact hr hm he (sat i e he).1).2 (sat i e he).2.1
  have shared (e) (he : e ∈ H i) : (∃ j, i ≠ j ∧ e ∈ H j) ∧ w i e = 1/(r : ℝ) := by
    rcases cases' e he with h|⟨we,mx⟩
    · exact h
    have own : fact (H i) (w i) e = delta r*r*((r : ℝ)-1) := by
      unfold fact
      rw [sum_eq_single_of_mem e he,inter_self,d.hs.1 i e he,we]
      intro g hg ne
      rcases cases' g hg with ⟨hs,wg⟩|⟨wg,_⟩
      · rw [inter_comm,d.linear_at (by omega) hg hs wg e he ne]
        norm_num
      rw [d.separate hr he hg ne.symm we wg]
      norm_num
    have ub := d.other_sum he 2 le_rfl (fun j ij g hg => by exact_mod_cast mx j ij g hg)
    obtain ⟨_,tight,zero⟩ := sat i e he
    simp only [own,tight,zero,sum_const_zero,sub_zero,mul_zero] at ub
    have mr : (m : ℝ) = r+2 := by exact_mod_cast hm
    rw [mr,delta_eq (by omega)] at ub
    have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
    have rp : (0 : ℝ) < r := by linarith
    have r1 : 0 < (r : ℝ)-1 := by linarith
    field_simp at ub
    exfalso
    nlinarith
  exact linear_plane (by omega) (d.hs.1 i)
    (fun e he => d.linear_at (by omega) he (shared e he).1 (shared e he).2)
    (d.mass i).ge (d.cap i) (fun e he => (shared e he).2.le)
end Loom.Data
