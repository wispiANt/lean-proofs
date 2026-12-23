module

public import Unequal.Target
public import Many.WeightedCover
public import Many.Bias
public import Mathlib.Tactic

@[expose] public section

/-! Covers, the shifted reduction and last-label sections with one weight and one cap per row.
Adapted from Many.WeightedCover, Many.WeightedSections and Many.WeightedFrequency (Apache-2.0),
where all rows share one weight and the caps are balanced. The maximum is replaced by the
condition `Dom`, so no maximizer has to be named inside the induction. -/

open Finset
namespace Unequal
open EF EF.Weighted
noncomputable section
variable {r n t : ℕ} {w : Fin r → ℝ}

theorem mem_data {d : ℕ × (Fin r → ℕ)} :
    d ∈ data r n t ↔ t ≤ d.1 ∧ d.1 ≤ n ∧ ∑ i, d.2 i = d.1-t := by
  obtain ⟨m,a⟩ := d
  simp [data, mem_piAntidiag, and_assoc]

/-- Product of the row weights. -/
def total (w : Fin r → ℝ) (H : Fin r → Family n) : ℝ := ∏ i, weight (w i) (H i)

/-- Product of the row weights of a model. -/
def nval (w : Fin r → ℝ) (n : ℕ) (d : ℕ × (Fin r → ℕ)) : ℝ :=
  ∏ i, (1+w i)^(n-d.1) * EF.S (w i) d.1 (d.2 i)

/-- No model beats `H`. -/
def Dom (w : Fin r → ℝ) (n t : ℕ) (H : Fin r → Family n) : Prop :=
  ∀ d ∈ data r n t, nval w n d ≤ total w H

def Goal (w : Fin r → ℝ) (n t : ℕ) : Prop :=
  ∀ H : Fin r → Family n, UnionBound (n-t) H → (∀ i, (H i).Nonempty) →
    (∀ i, Downward (H i)) → Dom w n t H → HasCover t H

theorem star_mem (hn : t ≤ n) : (t, fun _ : Fin r => 0) ∈ data r n t :=
  mem_data.mpr ⟨le_rfl, hn, by simp⟩

theorem nval_star : nval w n (t, fun _ => 0) = ∏ i, (1+w i)^(n-t) := by
  simp [nval, EF.S]

theorem nval_pos (hw : ∀ i, 0 < w i) (d) : 0 < nval w n d :=
  prod_pos fun i _ => mul_pos (pow_pos (by linarith [hw i]) _) (S_pos (hw i) _ _)

theorem Dom.pos {H : Fin r → Family n} (h : Dom w n t H) (hw : ∀ i, 0 < w i) (hn : t ≤ n) :
    0 < total w H := (nval_pos hw _).trans_le (h _ (star_mem hn))

theorem row_pos (hw : ∀ i, 0 < w i) {H : Fin r → Family n} (h : 0 < total w H) (i : Fin r) :
    0 < weight (w i) (H i) :=
  lt_of_le_of_ne (nonneg (hw i) _) (prod_ne_zero_iff.mp h.ne' i (mem_univ i)).symm

theorem weight_model {w : ℝ} {C : PointSet n} (a : ℕ) :
    weight w (ball C a) = (1+w)^(n-C.card) * EF.S w C.card a := weight_ball _ _ _

/-- A covered family that no model beats is itself an optimal model. -/
theorem exact_cover (hw : ∀ i, 0 < w i) (hn : t ≤ n) {H : Fin r → Family n}
    (hb : Dom w n t H) (hc : HasCover t H) :
    ∃ d ∈ data r n t, nval w n d = total w H ∧
      ∃ C : PointSet n, C.card = d.1 ∧ ∀ i, H i = ball C (d.2 i) := by
  obtain ⟨l,hl,C,hC,a,ha,hs⟩ := hc
  have hd : (n-l,a) ∈ data r n t := mem_data.mpr ⟨by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega⟩
  have e : nval w n (n-l,a) = ∏ i, weight (w i) (ball C (a i)) := by
    unfold nval
    refine prod_congr rfl fun i _ => ?_
    rw [weight_ball, hC]
  have ub (i) (_ : i ∈ univ) := mono (hw i) (hs i)
  have pos (i) (_ : i ∈ univ) := row_pos hw (hb.pos hw hn) i
  have hle : total w H ≤ nval w n (n-l,a) := by
    rw [e]
    exact prod_le_prod₀ (fun i hi => (pos i hi).le) ub
  refine ⟨(n-l,a),hd,(hb _ hd).antisymm hle,C,hC,fun i => ?_⟩
  apply rigid (hw i) (hs i)
  by_contra! hlt
  have lt := prod_lt_prod₀ pos ub ⟨i,mem_univ _,hlt⟩
  rw [← e] at lt
  exact lt.not_ge (hb _ hd)

theorem all_cover (hw : ∀ i, 0 < w i) (hn : t ≤ n) (hc : Goal w n t) {H : Fin r → Family n}
    (hu : UnionBound (n-t) H) (hb : Dom w n t H) : HasCover t H := by
  have big : Dom w n t (fun i => down (H i)) := fun d hd => (hb d hd).trans
    (prod_le_prod₀ (fun i _ => nonneg (hw i) _) (fun i _ => mono (hw i) (down_contains _)))
  obtain ⟨l,hl,C,he,a,ha,hs⟩ := hc _ hu.downward
    (fun i => ne_of_pos (row_pos hw (big.pos hw hn) i)) (fun i => down_closed _) big
  exact ⟨l,hl,C,he,a,ha,fun i => (down_contains _).trans (hs i)⟩

theorem upper (hw : ∀ i, 0 < w i) (hn : t ≤ n) (hc : Goal w n t)
    {H : Fin r → Family n} (hu : UnionBound (n-t) H) :
    ∃ d ∈ data r n t, total w H ≤ nval w n d := by
  by_cases h : Dom w n t H
  · obtain ⟨d,hd,e,_⟩ := exact_cover hw hn h (all_cover hw hn hc hu h)
    exact ⟨d,hd,e.ge⟩
  unfold Dom at h
  push Not at h
  obtain ⟨d,hd,hlt⟩ := h
  exact ⟨d,hd,hlt.le⟩

theorem from_shifted (hw : ∀ i, 0 < w i) (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (h : ∀ H : Fin r → Family n, UnionBound (n-t) H → (∀ i, (H i).Nonempty) →
      (∀ i, Downward (H i)) → (∀ i, Right (H i)) → Dom w n t H → HasCover t H) :
    Goal w n t := by
  intro F hu _ hd hbig
  obtain ⟨G,hg,hright⟩ := shift_exists F
  have inv (q : ℝ) := hg.invariants hu hd q
  obtain ⟨hc,hd',_⟩ := inv 1
  have big : Dom w n t G := by
    have e : total w G = total w F := prod_congr rfl fun i _ => (inv (w i)).2.2 i
    intro d hd; rw [e]; exact hbig d hd
  have ne (i) := ne_of_pos (row_pos hw (big.pos hw hn) i)
  obtain ⟨d,hdd,_,V,hv,he⟩ := exact_cover hw hn big (h G hc ne hd' hright big)
  obtain ⟨h1,h2,h3⟩ := mem_data.mp hdd
  obtain ⟨W,hW,hf⟩ := hg.recover hr hu hd (by omega) (by rw [hv,h3]; omega) he
  exact ⟨n-d.1,by omega,W,by omega,d.2,by omega,fun i => (hf i).subset⟩

/-! ### Sections at the last label -/

theorem nval_lift {d : ℕ × (Fin r → ℕ)} (hd : d.1 ≤ n) :
    nval w (n+1) d = (∏ i, (1+w i)) * nval w n d := by
  unfold nval
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [show n+1-d.1 = n-d.1+1 by omega, pow_succ]
  ring

theorem data_lift {d : ℕ × (Fin r → ℕ)} (hd : d ∈ data r n t) : d ∈ data r (n+1) t := by
  obtain ⟨h1,h2,h3⟩ := mem_data.mp hd
  exact mem_data.mpr ⟨h1,by omega,h3⟩

variable {G : Fin r → Family (n+1)}

theorem slice_bound (hw : ∀ i, 0 < w i) (ht : t ≤ n) (ih : Goal w n t)
    (hu : UnionBound (n+1-t) G) (hbig : Dom w (n+1) t G) (j : Fin r) :
    (∏ i, (1+w i) * weight (w i) (slice G j i)) ≤ total w G := by
  rw [show n+1-t = n-t+1 by omega] at hu
  obtain ⟨d,hd,h⟩ := upper hw ht ih (H := slice G j) (hu.sections j)
  rw [prod_mul_distrib]
  apply le_trans (mul_le_mul_of_nonneg_left h (prod_nonneg fun i _ => by linarith [hw i]))
  rw [← nval_lift (mem_data.mp hd).2.1]
  exact hbig d (data_lift hd)

theorem all_free (hw : ∀ i, 0 < w i) (ht : t ≤ n) (ih : Goal w n t)
    (hu : UnionBound (n+1-t) G) (hd : ∀ i, Downward (G i)) (hbig : Dom w (n+1) t G)
    (j : Fin r) (hj : weight (w j) (absent (G j)) ≤ weight (w j) (present (G j))) :
    ∀ i, present (G i) = absent (G i) := by
  have hle (i) (_ : i ∈ univ) :
      weight (w i) (G i) ≤ (1+w i) * weight (w i) (slice G j i) := by
    rw [section_weight,slice]
    split
    · subst i; linarith
    linarith only [mul_le_mul_of_nonneg_left (mono (hw i) (hd i).nested) (hw i).le]
  have hp (i) (_ : i ∈ univ) := row_pos hw (hbig.pos hw (by omega)) i
  intro i
  apply rigid (hw i) (hd i).nested
  by_cases he : i = j
  · subst i; exact hj
  by_contra! hlt
  apply (slice_bound hw ht ih hu hbig j).not_gt
  apply prod_lt_prod₀ hp hle
  refine ⟨i,mem_univ _,?_⟩
  rw [section_weight,slice,ite_eq_right he]
  linarith only [mul_lt_mul_of_pos_left hlt (hw i)]

theorem free_induction (hw : ∀ i, 0 < w i) (ht : t ≤ n) (ih : Goal w n t)
    (hu : UnionBound (n+1-t) G) (hn : ∀ i, (G i).Nonempty) (hd : ∀ i, Downward (G i))
    (hbig : Dom w (n+1) t G)
    (j : Fin r) (hj : weight (w j) (absent (G j)) ≤ weight (w j) (present (G j))) :
    HasCover t G := by
  have he := all_free hw ht ih hu hd hbig j hj
  have hs : UnionBound (n-t) (fun i => absent (G i)) := by
    rw [show n+1-t = n-t+1 by omega] at hu
    simpa [he] using hu.sections j
  have ne (i) : (absent (G i)).Nonempty := by
    have := card_pos.mpr (hn i)
    rw [section_card,he] at this
    exact card_pos.mp (by omega)
  have hg : Dom w n t (fun i => absent (G i)) := by
    intro d hdd
    have h := hbig d (data_lift hdd)
    have eq (i) : weight (w i) (G i) = (1+w i) * weight (w i) (absent (G i)) := by
      rw [section_weight,he]; ring
    unfold total at h
    simp_rw [eq] at h
    rw [prod_mul_distrib,nval_lift (mem_data.mp hdd).2.1] at h
    exact le_of_mul_le_mul_left h (prod_pos fun i _ => by linarith [hw i])
  obtain ⟨l,hl,C,hC,a,ha,hsub⟩ := ih _ hs ne (fun i => (hd i).absent) hg
  exact ⟨l+1,by omega,liftSet C,by rw [liftSet,card_map];omega,a,by omega,
    fun i => lift_cover C _ (he i) (hsub i)⟩

/-- Either the last label is free in every row, or the ratios of present to absent weight are at
most one number `z < 1` satisfying the section inequality. -/
theorem section_ratio (hw : ∀ i, 0 < w i) (hr : 0 < r) (ht : t ≤ n) (ih : Goal w n t)
    (hu : UnionBound (n+1-t) G) (hn : ∀ i, (G i).Nonempty) (hd : ∀ i, Downward (G i))
    (hbig : Dom w (n+1) t G) :
    HasCover t G ∨ ∃ z, z < 1 ∧ z * ∏ i, (1+w i) ≤ ∏ i, (1+z*w i) ∧
      ∀ i, weight (w i) (present (G i)) ≤ z*weight (w i) (absent (G i)) := by
  have an (i) : 0 < weight (w i) (absent (G i)) := by
    obtain ⟨X,hx⟩ := hn i
    apply positive (hw i)
    refine ⟨∅, mem_absent.mpr ?_⟩
    simpa [liftSet] using hd i X hx ∅ (empty_subset _)
  let R := fun i => weight (w i) (present (G i)) / weight (w i) (absent (G i))
  obtain ⟨j,_,hj⟩ := exists_max_image univ R ⟨⟨0,hr⟩,mem_univ _⟩
  have le (i) : weight (w i) (present (G i)) ≤ R j*weight (w i) (absent (G i)) :=
    (div_le_iff₀ (an i)).mp (hj i (mem_univ _))
  by_cases he : weight (w j) (absent (G j)) ≤ weight (w j) (present (G j))
  · exact Or.inl (free_induction hw ht ih hu hn hd hbig j he)
  refine Or.inr ⟨R j,(div_lt_one (an j)).mpr (lt_of_not_ge he),?_,le⟩
  have b := slice_bound hw ht ih hu hbig j
  rw [prod_mul_distrib] at b
  have e : ∏ i, weight (w i) (slice G j i) = R j * ∏ i, weight (w i) (absent (G i)) := by
    rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (fun i => weight (w i) (absent (G i)))
      (mem_univ j), ← mul_assoc, div_mul_cancel₀ _ (an j).ne']
    congr 1
    · simp [slice]
    · exact prod_congr rfl fun i hi => by rw [slice, ite_eq_right (mem_erase.mp hi).1]
  have u : total w G ≤ (∏ i, (1+R j*w i)) * ∏ i, weight (w i) (absent (G i)) := by
    rw [← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => nonneg (hw i) _) fun i _ => ?_
    rw [section_weight]
    linarith [mul_le_mul_of_nonneg_left (le i) (hw i).le]
  rw [e] at b
  apply le_of_mul_le_mul_right _ (prod_pos (s := univ) fun i _ => an i)
  linarith

end
end Unequal
