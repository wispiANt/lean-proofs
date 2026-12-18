module
public import Loom.Local
public import Loom.Rigidity

public section
namespace Loom.Data
open Finset
variable {V : Type} [DecidableEq V] {r m : ℕ}
variable {H : Fin m → Family V} {w : Fin m → Finset V → ℝ}
variable (d : Data r H w)
include d

theorem exact_edge_defect {i j} (ij : i ≠ j) {e} (he : e ∈ H i) (hx : Exact H i e) :
    edgeDefect H w j e = delta r := by
  have h := d.cross_sum ij he
  rw [sum_eq_zero (fun g hg => by simp [hx j ij g hg])] at h
  exact (sub_eq_zero.mp h.symm).symm

theorem exact_upper (hr : 3 ≤ r) (hm : m = r+2) {i} {e} (he : e ∈ H i)
    (hx : Exact H i e) :
    edgeMass (pairMass H w) e ≤ m*((r : ℝ)-1) - ((r : ℝ)-3)*edgeDefect H w i e -
      2*(∑ j, edgeDefect H w j e) + 2*delta r := by
  have own : fact (H i) (w i) e ≤ ((r : ℝ)-1)*(r-edgeDefect H w i e) := by
    have id : (r : ℝ)-edgeDefect H w i e = ∑ v ∈ e, load (H i) (w i) v := by
      simp [edgeDefect, sum_sub_distrib,d.hs.1 i e he]
    rw [id,load_sum,mul_sum]
    refine sum_le_sum fun g hg => ?_
    have le : ((e ∩ g).card : ℝ) ≤ r := by
      exact_mod_cast (card_le_card inter_subset_left).trans_eq (d.hs.1 i e he)
    linarith only [mul_nonneg (sub_nonneg.mpr le)
      (mul_nonneg (d.pos i g hg).le (show 0 ≤ ((e ∩ g).card : ℝ) by positivity))]
  have sumD : ∑ j, edgeDefect H w j e =
      edgeDefect H w i e + ((m : ℝ)-1)*delta r := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    congr 1
    rw [sum_congr rfl (fun j hj => d.exact_edge_defect (mem_erase.mp hj).1.symm he hx),
      sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
  have single : edgeMass (pairMass H w) e = fact (H i) (w i) e := by
    rw [edgeMass_formula, sum_eq_single_of_mem i (mem_univ i)]
    · rfl
    intro j _ hji
    exact sum_eq_zero fun g hg => by simp [hx j hji.symm g hg]
  rw [single,sumD]
  have hr' : (0 : ℝ) < r := by positivity
  have id : (r : ℝ)*delta r = r-1 := by
    unfold delta threshold
    field_simp
    ring
  have hm' : (m : ℝ) = r + 2 := by exact_mod_cast hm
  rw [hm']
  linarith only [id,own]

theorem integral_cover (hr : 2 ≤ r) (i : Fin m) (s : Finset V) (hit : ∀ e ∈ H i, ∃ x ∈ e, x ∈ s) : r ≤ s.card := by
  have hc := cover_load (fun e he => (d.pos i e he).le) s (fun e he => by
    obtain ⟨x,hx,hxs⟩ := hit e he
    exact ⟨x,mem_inter.mpr ⟨hxs,hx⟩⟩)
  have hc' := hc.trans (sum_le_sum (s := s) fun x _ => d.cap i x)
  rw [d.mass, sum_const,nsmul_eq_mul,mul_one,threshold] at hc'
  by_contra! hn
  have lt : (s.card : ℝ)+1 ≤ r := by exact_mod_cast hn
  linarith [show (0 : ℝ) < 1 / r by positivity]

open scoped Classical in
theorem exact_star_weight (hr : 3 ≤ r) (hm : m = r+2) (v : V) :
    ∑ i, load (H i) (fun e => w i e * (if Exact H i e then 1 else 0)) v ≤ (r : ℝ)-2 := by
  let S := univ.filter fun i => ∃ e ∈ H i, v ∈ e ∧ Exact H i e
  have ht := star_bound (by omega) hm.ge d.hs (d.integral_cover (by omega)) v S (fun i hi => (mem_filter.mp hi).2)
  have aux (i : Fin m) (_ : i ∈ univ) :
      load (H i) (fun e => w i e * (if Exact H i e then 1 else 0)) v ≤
      if i ∈ S then (1 : ℝ) else 0 := by
    by_cases h : i ∈ S
    · rw [ite_eq_left h]
      refine le_trans ?_ (d.cap i v)
      refine sum_le_sum fun e he => ?_
      by_cases he' : Exact H i e
      · simp [he']
      simp only [he', ite_false,mul_zero]
      split
      · exact (d.pos i e he).le
      exact le_rfl
    rw [ite_eq_right h]
    apply le_of_eq
    refine sum_eq_zero fun e he => ?_
    by_cases hv : v ∈ e
    · have hn : ¬ Exact H i e := fun h' => h (mem_filter.mpr ⟨mem_univ _,e,he,hv,h'⟩)
      simp [hn]
    simp [hv]
  refine (sum_le_sum aux).trans ?_
  simpa [Nat.cast_sub (show 2 ≤ r by omega)] using
    (show (S.card : ℝ) ≤ ((r-2 : ℕ) : ℝ) by exact_mod_cast ht)

/-- With the nonexact part of (4), the moment bounds force equality on
each edge. In particular every opposite deficit vanishes. -/
theorem saturation [Fintype V] (hr : 3 ≤ r) (hm : m = r+2)
    (nonexact : ∀ i, ∀ e ∈ H i, ¬ Exact H i e →
      edgeMass (pairMass H w) e ≤ m*((r : ℝ)-1) - ((r : ℝ)-3)*edgeDefect H w i e -
      2*(∑ j, edgeDefect H w j e)) :
    ∀ i, ∀ e ∈ H i, ¬ Exact H i e ∧ edgeMass (pairMass H w) e = m*((r : ℝ)-1) ∧
      ∀ j, edgeDefect H w j e = 0 := by
  classical
  let q := fun i e => if Exact H i e then (1 : ℝ) else 0
  have qi (i e) (_ : e ∈ H i) : 0 ≤ q i e ∧ q i e ≤ 1 := by
    unfold q
    split <;> norm_num
  have dlt : delta r = ((r : ℝ)-1)/r := by
    have hr' : (0 : ℝ) < r := by positivity
    unfold delta threshold
    field_simp
    ring
  have qe (i j) (ij : i ≠ j) (e) (he : e ∈ H i) (h : q i e ≠ 0) :
      edgeDefect H w j e = ((r : ℝ)-1)/r :=
    (d.exact_edge_defect ij he (by simpa [q] using h)).trans dlt
  have qb (i e) (he : e ∈ H i) : edgeMass (pairMass H w) e ≤
      m*((r : ℝ)-1) - ((r : ℝ)-3)*edgeDefect H w i e - 2*(∑ j, edgeDefect H w j e) +
      2*(q i e * (((r : ℝ)-1)/r)) := by
    by_cases hx : Exact H i e
    · simpa [q,hx,dlt] using d.exact_upper hr hm he hx
    simpa [q,hx] using nonexact i e he hx
  obtain ⟨all,_,tight⟩ := moment_rigidity hr hm d.hs d.mass
    (fun i e he => (d.pos i e he).le) d.cap q qi qe (d.exact_star_weight hr hm) qb
  intro i e he
  obtain ⟨none,eq⟩ := tight i e he (d.pos i e he)
  refine ⟨by simpa [q] using none,eq,fun j => ?_⟩
  refine sum_eq_zero fun v hv => sub_eq_zero.mpr ?_
  have le : w i e ≤ load (H i) (w i) v := by
    have h := single_le_sum (f := fun g => if v ∈ g then w i g else 0)
      (fun g hg => by split; exact (d.pos i g hg).le; exact le_rfl) he
    rw [ite_eq_left hv] at h
    exact h
  have pos := (d.pos i e he).trans_le le
  exact ((all v).resolve_right (fun z => pos.ne' (z i)) j).symm

end Loom.Data
