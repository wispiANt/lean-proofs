module

-- Adapted from erdos-frankl-cross EF.PeakSets (Apache-2.0). Local dependencies and above-half scope.
public import Many.CrossPeaks

@[expose] public section

open Finset
noncomputable section
namespace EF.Weighted
variable {q : ℝ} {r n t l a : ℕ}

theorem last_unique (hr : 3 ≤ r) (hw : RangeOK q r)
    (h : 0 < diff q r t ((n-t)/r)) :
    peaks ((n-t)/r) (single q r n t) = {(n-t)/r} := by
  let k := (n-t)/r
  have inc (i : ℕ) (hi : i < k) : single q r n t i < single q r n t (i+1) := by
    apply lt_of_not_ge
    intro he
    have hq : 0 < q := hw.1
    have hle : r*(i+1) ≤ n-t := by
      rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (by omega : 0 < r)).mp hi
    have aux (b : ℕ) (hb : i ≤ b) : diff q r t b ≤ 0 := by
      induction b,hb using Nat.le_induction with
      | base => exact (sign_iff hr hq hle).1.mp he
      | succ b _ ih => exact (diff_drop hr hw ih).le
    exact h.not_ge (aux k hi.le)
  apply eq_singleton_iff_unique_mem.mpr
  have uniq (a : ℕ) (ha : a ∈ peaks k (single q r n t)) : a = k := by
    obtain ⟨le,mx⟩ := peak_iff.mp ha
    exact le.eq_or_lt.resolve_right fun lt => (inc a lt).not_ge ((below lt).trans mx)
  obtain ⟨a,ha⟩ := exists_peak k (single q r n t)
  rw [uniq a ha] at ha
  exact ⟨ha,uniq⟩

theorem classify (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n) (hw : RangeOK q r)
    (hl : l ∈ peaks (n-t) (score q r n t)) :
    (l = 0 ∧ ¬ r ∣ (n-t) ∧ 0 < diff q r t ((n-t)/r)) ∨
    ∃ a ∈ peaks ((n-t)/r) (single q r n t), l = n-t-r*a := by
  have hq : 0 < q := hw.1
  obtain ⟨le,mx⟩ := peak_iff.mp hl
  let a := (n-t-l)/r
  let b := (n-t-l)%r
  have he : r*a+b = n-t-l := Nat.div_add_mod _ _
  have hb : b < r := Nat.mod_lt _ (by omega)
  by_cases h : b = 0
  · right
    have e : l = n-t-r*a := by omega
    refine ⟨a,peak_iff.mpr ⟨Nat.div_le_div_right (Nat.sub_le _ _),?_⟩,e⟩
    rw [e,eq_score hr hn (by omega)] at mx
    obtain ⟨c,hc⟩ := exists_peak ((n-t)/r) (single q r n t)
    obtain ⟨le',mx'⟩ := peak_iff.mp hc
    apply mx'.trans
    by_contra! ht'
    exact (pow_lt_pow_left₀ ht' (single_pos hq).le (by omega : r ≠ 0)).not_ge
      ((eq_le_best hr hn le').trans mx)
  have ⟨hz,hk,hp⟩ := exceptional (a := a) (j := r-b) hr ht hn hw hl
    (by rw [Nat.mul_add,Nat.mul_one];omega) (by omega) (by omega)
  left
  refine ⟨hz,fun hd => h ?_,hk ▸ hp⟩
  simp [b,hz,Nat.mod_eq_zero_of_dvd hd]

theorem peak_sets (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n) (hw : RangeOK q r)
    (h : diff q r t ((n-t)/r) ≤ 0) :
    peaks (n-t) (score q r n t) =
      (peaks ((n-t)/r) (single q r n t)).image (fun a => n-t-r*a) := by
  have fwd (l : ℕ) (hl : l ∈ peaks (n-t) (score q r n t)) :=
    (classify hr ht hn hw hl).resolve_left (fun he => h.not_gt he.2.2)
  apply Subset.antisymm
  · intro l hl
    obtain ⟨a,ha,e⟩ := fwd l hl
    exact mem_image.mpr ⟨a,ha,e.symm⟩
  intro l hl
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hl
  obtain ⟨b,hb⟩ := exists_peak (n-t) (score q r n t)
  obtain ⟨c,hc,rfl⟩ := fwd b hb
  have aux (i : ℕ) (hi : i ∈ peaks ((n-t)/r) (single q r n t)) :
      score q r n t (n-t-r*i) = best ((n-t)/r) (single q r n t)^r := by
    rw [eq_score hr hn, (mem_filter.mp hi).2]
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < r)).mp (peak_iff.mp hi).1
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),
    (aux a ha).trans ((aux c hc).symm.trans (mem_filter.mp hb).2)⟩
end EF.Weighted
