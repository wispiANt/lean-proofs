module

public import Four.Speed
public import Four.DerivContinuous

@[expose] public section
open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace UI4.Path
noncomputable section
variable {n : ℕ} [NeZero n] {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

lemma cutoff (y : d → ℝ) (hy : ∀ i, 0 ≤ y i) {k : ℕ} (hk : k ≤ Fintype.card d) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ (∀ i ∈ tops y hk, a ≤ y i) ∧
      (∀ i ∉ tops y hk, y i ≤ a) ∧ ∀ i, y i ≤ b := by
  let b := ∑ i, y i
  have cap (i) : y i ≤ b := single_le_sum (fun j _ => hy j) (mem_univ i)
  have sz := size y hk
  by_cases z : k = 0
  · have emp : tops y hk = ∅ := card_eq_zero.mp (sz.trans z)
    exact ⟨b,b,sum_nonneg (fun i _ => hy i),le_rfl,by simp [emp],fun i _ => cap i,cap⟩
  obtain ⟨i,hi,lo⟩ := exists_min_image (tops y hk) y (card_pos.mp (sz.symm ▸ Nat.pos_of_ne_zero z))
  exact ⟨y i,b,hy i,cap i,lo,fun j hj => best y hk i hi j hj,cap⟩

lemma between (y : d → ℝ) {a : ℝ} {i : d} (hi : a < y i) :
    ∃ t, a < t ∧ t < y i ∧ ∀ j, t ≠ y j := by
  obtain ⟨l,hl,h⟩ := exists_min_image (univ.filter fun j => a < y j) y
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨t,ht,lt⟩ := exists_between (mem_filter.mp hl).2
  refine ⟨t,ht,lt.trans_le (h i (mem_filter.mpr ⟨mem_univ _,hi⟩)),?_⟩
  rintro j rfl
  exact lt.not_ge (h j (mem_filter.mpr ⟨mem_univ _,ht⟩))

theorem restored (p : Cyclic n) (hn : 8 ≤ n)
    {D : Matrix (Fin n × d) d ℂ} {P Q : Mat d ℂ} {k : ℕ}
    {U : unitaryGroup d ℂ} {x : d → ℝ} (e : Dᴴ * D = spec U x) (hx : ∀ i, 0 ≤ x i)
    (hp : Proj P) (hq : Proj Q) (et : tr P + tr Q = k) (hk : k ≤ Fintype.card d) :
    tr ((P-Q)*Small.compressed D) ≤ fan (fun i => x i^4) k ∧
    (tr ((P-Q)*Small.compressed D) = fan (fun i => x i^4) k →
      ∃ h : ℝ, 0 ≤ h ∧
        (∀ i, h < x i → ∃ f : d → ℝ, (∀ j, 0 < x j → 0 < f j) ∧
          ∀ a : Fin n, a ≠ 0 → p.twist a (D * spec U f * (D * spec U f)ᴴ) * ray U x D i = 0) ∧
        ∃ f : d → ℝ, (∀ i, x i ≤ h → f i = 1) ∧
          (D * spec U f)ᴴ * (D * spec U f) ≤ h • (1 : Mat d ℂ) ∧
          tr ((P-Q)*Small.compressed (D * spec U f)) = k*h^4) := by
  let y := fun i => x i^4
  obtain ⟨a,b,ha,ab,hi,lo,cap⟩ := cutoff y (fun i => pow_nonneg (hx i) 4) hk
  have h : 0 ≤ height a := Real.sqrt_nonneg _
  have base : score U x D (P-Q) a ≤ k*a := by
    rw [score_eq]
    simpa only [height_pow ha] using base_bound (by omega : 4 ≤ n) hp hq et h (clip_bound e hx a)
  have c : Continuous (score U x D (P-Q)) :=
    Deriv.path_cont (moving_cont U x D (P-Q)) (moving_cont U x D 1)
  have r := restore y hk ab hi lo cap (score U x D (P-Q)) (speed U x D (P-Q))
    c.continuousOn base (fun t ht ne => score_deriv e hx (ha.trans_lt ht.1) ne _)
    (by
      intro t ht ne i
      by_cases w : t < x i^4
      · rw [ite_eq_left w]
        exact (speed_bound p hn e hx hp hq (ha.trans_lt ht.1) w).1
      · simp [speed,y,w])
  rw [score_eq U x D _ b,clip_end U x hx (ha.trans ab) cap,Matrix.mul_one] at r
  refine ⟨r.1,fun eq => ?_⟩
  obtain ⟨start,flat⟩ := r.2 eq
  refine ⟨height a,h,?_,fun j => ratio (x j) a,fun j hj => ratio_low (hx j) hj,
    clip_bound e hx a,?_⟩
  · intro i hi'
    obtain ⟨t,at',ti,ne⟩ := between y ((above (hx i) ha).mpr hi')
    have ht := ha.trans_lt at'
    have g := flat t ⟨at',ti.trans_le (cap i)⟩ ne i
    rw [ite_eq_left ti] at g
    refine ⟨fun j => ratio (x j) t,?_,(speed_bound p hn e hx hp hq ht ti).2 g⟩
    intro j hj
    simp only [ratio,ite_eq_right hj.ne']
    exact lt_min zero_lt_one (div_pos (Real.sqrt_pos.mpr (height_pos ht)) (Real.sqrt_pos.mpr hj))
  · rw [score_eq] at start
    rw [height_pow ha]
    exact start

end
end UI4.Path
