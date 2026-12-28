module

public import Joined.Recover.LocalWidths
public import Joined.Recover.WidthTails

@[expose] public section

open Finset

namespace Window.Recover

/-- Positive pure ranks form an initial interval of feasible widths. -/
theorem pure_atom_pos_iff (a : Parameters) {j : ℕ}
    (hr : 1 ≤ a.r) (hj : j ≤ a.d) (hw : width a j ≤ a.n) :
    0 < pureAtom a j ↔ a.t+a.d+(a.r-1)*j ≤ a.n := by
  have hcut : j ≤ width a j :=
    (Nat.le_mul_of_pos_left j hr).trans (Nat.le_add_left _ _)
  have hwidth : width a j+(a.d-j)=a.t+a.d+(a.r-1)*j := by
    have hh : (a.r-1)*j+j=a.r*j := by
      rw [← Nat.succ_mul, show (a.r-1).succ=a.r by omega]
    unfold width
    omega
  have hcut' : (0 : ℝ) < (width a j).choose j := by exact_mod_cast Nat.choose_pos hcut
  unfold pureAtom
  rw [mul_pos_iff_of_pos_left hcut', Nat.cast_pos, Nat.pos_iff_ne_zero, Nat.choose_ne_zero_iff, ← hwidth]
  omega

theorem pure_atom_zero_or_pos (a : Parameters) (j : ℕ) :
    0 ≤ pureAtom a j := by unfold pureAtom; positivity

theorem peak_atom_dominates (a : Parameters) {j : ℕ} (hj : j ∈ feasibleWidths a) :
    pureAtom a j ≤ peakAtom a :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ hj))

theorem peak_atom_positive (a : Parameters) (ha : a.Valid) : 0 < peakAtom a := by
  have ht : a.t ≤ a.n := by have := ha.2.2; omega
  have hj : 0 ∈ feasibleWidths a := mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa [width] using ht⟩
  have h := (pure_atom_pos_iff a (j := 0) (by have := ha.1; omega) (by omega)
    (by simpa [width] using ht)).2 (by simpa using ha.2.2)
  exact h.trans_le (peak_atom_dominates a hj)

/-- The full index line extended by zero beyond the feasible widths. -/
noncomputable def feasibleAtom (a : Parameters) (j : ℕ) : ℝ :=
  if j ∈ feasibleWidths a then pureAtom a j else 0

theorem feasible_atom_nonneg (a : Parameters) (j : ℕ) : 0 ≤ feasibleAtom a j := by
  unfold feasibleAtom
  split_ifs <;> simp [pure_atom_zero_or_pos]

theorem feasible_atom_pos_iff (a : Parameters) (hr : 1 ≤ a.r) (j : ℕ) :
    0 < feasibleAtom a j ↔ j ≤ a.d ∧ a.t+a.d+(a.r-1)*j ≤ a.n := by
  by_cases hj : j ∈ feasibleWidths a
  · obtain ⟨hd,hw⟩ := mem_filter.mp hj
    have hd' := mem_range.mp hd
    rw [feasibleAtom,ite_eq_left hj,pure_atom_pos_iff a hr (by omega) hw]
    omega
  · rw [feasibleAtom,ite_eq_right hj]
    simp only [lt_irrefl,false_iff]
    intro h
    obtain ⟨hd,hb⟩ := h
    have hE : (a.r-1)*j+j=a.r*j := by
      rw [← Nat.succ_mul,show (a.r-1).succ=a.r by omega]
    exact hj (mem_filter.mpr ⟨mem_range.mpr (by omega),by unfold width; omega⟩)

theorem feasible_atom_support (a : Parameters) (hr : 1 ≤ a.r) {i j : ℕ}
    (hij : i ≤ j) (hpos : 0 < feasibleAtom a j) : 0 < feasibleAtom a i := by
  obtain ⟨hK,hW⟩ := (feasible_atom_pos_iff a hr j).mp hpos
  exact (feasible_atom_pos_iff a hr i).mpr ⟨hij.trans hK,
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hij) _).trans hW⟩

/-- The central width and the local tilt in terms of the signed excess
and the two populations. -/
theorem width_center_identities (a : Parameters) (ha : a.Valid) (hu : 0 ≤ a.u)
    (_hd : 0 < a.d) :
    let n := (a.n : ℝ)
    let t := (a.t : ℝ)
    let u := (a.u : ℝ)
    let v := a.ϑ
    0 < n ∧ 0 < t ∧ 0 ≤ u ∧ 0 < v ∧
      a.w = t/v ∧ v*(n-a.w) = t+u ∧ a.w ≤ n/2 := by
  dsimp only
  have hn : (0 : ℝ) < a.n := by exact_mod_cast (by have := ha.2.1; have := ha.2.2; omega : 0 < a.n)
  have ht : (0 : ℝ) < a.t := by exact_mod_cast (by have := ha.2.1; omega : 0 < a.t)
  have hr : (0 : ℝ) < a.r := by exact_mod_cast (by have := ha.1; omega : 0 < a.r)
  have huR : (0 : ℝ) ≤ (a.u : ℝ) := by exact_mod_cast hu
  have hv : 0 < a.ϑ := by unfold Parameters.ϑ; positivity
  have hw : a.w = (a.t : ℝ)/a.ϑ := by
    unfold Parameters.w Parameters.W Parameters.lam
    field_simp [hr.ne',hv.ne']
  have hVn : a.ϑ*a.n = (a.t : ℝ)+a.t+a.u := by
    unfold Parameters.ϑ
    exact div_mul_cancel₀ _ hn.ne'
  have hVt : a.ϑ*a.w = (a.t : ℝ) := by rw [hw,mul_div_cancel₀ _ hv.ne']
  refine ⟨hn,ht,huR,hv,hw,?_,?_⟩
  · nlinarith only [hVn,hVt]
  · rw [hw,div_le_iff₀ hv]
    nlinarith only [hVn,huR]

/-- Adjacent sample means in displacement coordinates at the two widths. -/
theorem width_adjacent_means (a : Parameters) {j : ℕ} (ha : a.Valid)
    (hj : j < a.d) (hw : width a (j+1) ≤ a.n) :
    hitMean (width a (j+1)) (j+1) a.r = 1-(a.t : ℝ)/width a (j+1) ∧
    hitMean (a.n-width a j) (a.d-j) a.r =
      1+((a.t : ℝ)+a.u)/(a.n-width a j : ℕ) := by
  have h1 : (0 : ℝ) < width a (j+1) := by
    exact_mod_cast (by unfold width; have := ha.2.1; omega : 0 < width a (j+1))
  have h2 : width a j < a.n := by
    have hh : width a (j+1) = width a j+a.r := by simp [width,Nat.mul_succ,Nat.add_assoc]
    have := ha.1
    omega
  have h2' : (0 : ℝ) < (a.n-width a j : ℕ) := by exact_mod_cast (Nat.sub_pos_of_lt h2)
  have hwe (k : ℕ) : (width a k : ℝ) = (a.t : ℝ)+(a.r : ℝ)*k := by simp [width]
  constructor
  · unfold hitMean
    field_simp [h1.ne']
    norm_num [hwe]
  · unfold hitMean Parameters.u
    field_simp [h2'.ne']
    push_cast [Nat.cast_sub h2.le,Nat.cast_sub hj.le]
    rw [hwe]
    ring

end Window.Recover
