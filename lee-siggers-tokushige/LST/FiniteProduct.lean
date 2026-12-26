module

public import LST.FiniteRatios

@[expose] public section

namespace LST
variable {t i j m n : ℕ} {p z u a b c d P R : ℝ} {A B : Family n}

theorem strict_arc (hc : 0 < c) (hc' : c ≤ 1) (hu : 0 ≤ u) (hu' : u < 1)
    (hl : a*R < P*b) (hr : c*(a+P)*R ≤ P*b) :
    (a+u*P)*(b+R*(1-arc c u)) < (a+P)*b := by
  have hd := arcDen_pos hc hc' hu
  have he : c*(a+u*P)*R < P*b*arcDen c u := by
    have := sub_pos.mpr hu'
    unfold arcDen
    linear_combination (1-u)*c*hl + u*hr
  unfold arc
  field_simp
  have e := mul_lt_mul_of_pos_left he (sub_pos.mpr hu')
  unfold arcDen at *
  linarith only [e]

namespace Law
variable (h : Law t p z)
include h

theorem ordered (hn : n = t+i+j+1) (hij : i < j) (hi : eta t i ≤ z)
    (hu : 0 ≤ u) (hu' : u < 1) :
    level p n (i+1) u * graph t p z n i j u < H p n (i+1) * total t p z n j := by
  obtain ⟨e,f⟩ := h.endpoints hn hij hi
  rw [H_step] at f
  rw [level_succ,H_step,graph]
  exact strict_arc (h.cp i j) (h.cu i j).le hu hu' e f

theorem below_knot (hn : n = t+i+j) (hij : i ≤ j) (hi : eta t i ≤ z)
    (hc : Partners t A B) (ha : μ p A < H p n i) :
    μ p A * μ p B < H p n i * total t p z n j := by
  induction i generalizing j with
  | zero =>
    rw [H_zero] at ha
    exact (ha.not_ge (μ_min h.pos h.unit hc.ai hc.an)).elim
  | succ i ih =>
    have h1 := (h.em (Nat.lt_succ_self i)).le.trans hi
    have h2 : n = t+i+j+1 := by omega
    rcases lt_or_ge (μ p A) (H p n i) with e|e
    · have e1 := ih (by omega : n = t+i+(j+1)) (by omega) h1 e
      have e2 := h.ordered h2 hij h1 (le_refl 0) zero_lt_one
      rw [level_succ,graph,zero_mul,add_zero,arc_zero,sub_zero,mul_one,← total_step] at e2
      exact e1.trans e2
    · have hp := atom_pos h.pos h.unit (by omega : i+1 ≤ n)
      rw [H_step] at ha
      let v := (μ p A-H p n i)/atom p n (i+1)
      have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr e) hp.le
      have hv' : v < 1 := (div_lt_one hp).mpr (by linarith)
      have ex : level p n (i+1) v = μ p A := by
        rw [level_succ,show v * atom p n (i+1) = _ from div_mul_cancel₀ _ hp.ne'];ring
      have e1 := h.capped h2 h1 hc hv hv'.le ex.le
      have e2 := h.ordered h2 hij h1 hv hv'
      rw [ex] at e2
      exact (mul_le_mul_of_nonneg_left e1 (μ_bounds h.pos h.unit _).1).trans_lt e2

theorem even_product (hn : n = t+2*i) (hi : eta t i ≤ z)
    (hc : Partners t A B) (ho : μ p A ≤ μ p B) :
    μ p A * μ p B ≤ G p t i ^ 2 ∧ (μ p A * μ p B = G p t i ^ 2 → Common t i A B) := by
  have hs : ∀ k < i, eta t k ≤ z := fun _ e => (h.em e).le.trans hi
  have eg : G p t i ^ 2 = H p n i * H p n i := by rw [hn,G,sq]
  rw [eg]
  rcases lt_or_ge (μ p A) (H p n i) with ha|ha
  · have e := h.below_knot (by omega : n = t+i+i) le_rfl hi hc ha
    rw [h.flat_total hi (Nat.le_succ _)] at e
    exact ⟨e.le,fun eq => (e.ne eq).elim⟩
  have hb : μ p B ≤ H p n i := by
    cases i with
    | zero => exact hc.symm.size h.pos h.unit (by omega)
    | succ i =>
      have e := h.capped (by omega : n = t+i+(i+1)+1) (hs i (by omega)) hc zero_le_one le_rfl
        (by rw [level_one];exact ha)
      simpa [graph,h.flat_total hi (Nat.le_succ _)] using e
  have ea := le_antisymm (ho.trans hb) ha
  have eb := le_antisymm hb (ha.trans ho)
  exact ⟨by rw [ea,eb],fun _ => (h.even hn hs hc ea eb).resolve_right (fun e => e.1.not_ge hi)⟩
end Law

theorem symmetric_arc (ha : 0 < a) (ha' : a < 1) (hu : 0 ≤ u) (hu' : u ≤ 1) (b P : ℝ) :
    (b+u*P)*(b+(1-arc (a*a) u)*P) ≤ max (b*(b+P)) ((b+a/(1+a)*P)^2) := by
  have hd := arcDen_pos (mul_pos ha ha) ((mul_le_of_le_one_left ha.le ha'.le).trans ha'.le) hu
  let W := u*(1-u)*(1+a)^2/arcDen (a*a) u
  have hw : 0 ≤ W := div_nonneg (by have := sub_nonneg.mpr hu';positivity) hd.le
  have hw' : W ≤ 1 := by
    rw [show W = _ from rfl,div_le_one hd]
    unfold arcDen;linarith only [sq_nonneg (a-(1+a)*u)]
  have e : (b+u*P)*(b+(1-arc (a*a) u)*P) =
      (1-W)*(b*(b+P)) + W*((b+a/(1+a)*P)^2) := by
    unfold W arc
    generalize e : arcDen (a*a) u = d at hd ⊢
    apply mul_left_cancel₀ hd.ne'
    field_simp;rw [← e];unfold arcDen;ring
  rw [e]
  exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hw'))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hw)).trans_eq (by ring)
end LST
