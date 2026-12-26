module
public import KSUlocalInternal
@[expose] public section
namespace ULocal
open KS KSRandom Finset KSAttachment URect KSRect
noncomputable section
variable {n B : ℕ} {c g δ η κ ζ : ℝ}

def charged (P : Board n → Prop) (W : Finset (Fin n)) (B : ℕ) (δ η ζ κ : ℝ) :=
  ∀ s, P s → manyEdges W κ s ∧
    (tame δ η W (U.net s) → ∃ T : Finset (Fin n), (T.card:ℝ) ≤ ζ*n ∧
      ∃ N : Slots W W → Finset (Slots W W), (∀ x, (N x).card ≤ B*W.card) ∧
      (∀ x y, y ∈ N x ↔ x ∈ N y) ∧
      ∀ z, P z → tame δ η W (U.net z) →
        outside (U.net z) W W = outside (U.net s) W W →
        δ*W.card ≤ ((crude W T N (firstSample (U.net z) W W)).card:ℝ))

theorem sample_glue (W : Finset (Fin n)) (o z u : Board n) :
    firstSample (U.net (glue W W W o z u)) W W = proj (slot W) z := by
  classical
  ext x
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := x
  have ne : i ≠ j := by rintro rfl; exact hi hj
  rw [proj,mem_filter]
  simp [firstSample,U.net,glue,ne,hi,slot]

theorem many_glue (W : Finset (Fin n)) (o z u : Board n) :
    manyEdges W κ (glue W W W o z u) → manyEdges W κ u := by
  have eq : inside W (U.net (glue W W W o z u)) = inside W (U.net u) := by
    classical
    ext ⟨i,j⟩
    simp only [inside,mem_filter,mem_product]
    by_cases h : i ∈ W ∧ j ∈ W
    · simp [U.net,glue,h.1,h.2]
    simp [h]
  unfold manyEdges
  rw [eq]
  exact id

theorem mass_nonneg' {I : Type} [Fintype I] [DecidableEq I] {p : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1) (F : Finset I → Prop) : 0 ≤ mass p F := by
  rw [← avg_ind]
  simpa only [avg_const] using avg_mono hp hq (f := fun _ => 0)
    (g := fun z => ind (F z)) (fun z => (ind_bounds _).1)

theorem mass_tame (W : Finset (Fin n)) (P : Board n → Prop)
    (hc : 0 < c) (hn : 0 < (n:ℝ)) (hp : c/n < 1) (hg : 0 ≤ g)
    (small : B*W.card*((c/n)*Real.exp g) ≤ 1)
    (thin : ζ*n*((c/n)*Real.exp g) ≤ 1)
    (plan : charged P W B δ η ζ κ) :
    mass (c/n) (fun s => P s ∧ tame δ η W (U.net s)) ≤
      mass (c/n) (manyEdges W κ) *
        Real.exp ((W.card:ℝ) * (1 - δ/4*g + c*Real.exp 1)) := by
  let F := fun s => P s ∧ tame δ η W (U.net s)
  let p := c/(n:ℝ)
  have hp0 := div_nonneg hc.le hn.le
  have pos := mass_nonneg' hp0 hp.le (manyEdges W κ)
  rw [← avg_ind,glue_avg W W W p (fun s => ind (F s))]
  refine le_trans ?_ (avg_const (V := Fin n × Fin n) p _).le
  apply avg_mono hp0 hp.le
  intro o
  by_cases ex : ∃ z u, F (glue W W W o z u)
  swap
  · push Not at ex
    have zero (z u : Board n) : ind (F (glue W W W o z u)) = 0 := ind_no (ex z u)
    simp only [zero,avg_const]
    exact mul_nonneg pos (Real.exp_pos _).le
  obtain ⟨z₀,u₀,h⟩ := ex
  obtain ⟨T,ht,N,deg,sym,b⟩ := (plan _ h.1).2 h.2
  have hh := crude_bound W T N deg sym hc hn hp hg small
    ((mul_le_mul_of_nonneg_right ht (by positivity)).trans thin) (δ:=δ)
  let Y := fun s => δ*W.card ≤ ((crude W T N s).card:ℝ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh pos)
  rw [← avg_ind p Y,← proj_avg p (slot W),← avg_mul]
  apply avg_mono hp0 hp.le
  intro z
  rw [← avg_ind p (manyEdges W κ),← avg_mul_right]
  apply avg_mono hp0 hp.le
  intro u
  by_cases ca : F (glue W W W o z u)
  swap
  · rw [ind_no ca]
    exact mul_nonneg (ind_bounds _).1 (ind_bounds _).1
  have eq (z u : Board n) : outside (U.net (glue W W W o z u)) W W =
      outside (U.net o) W W := by simpa using outside_glue W W o z u
  have y := b _ ca.1 ca.2 ((eq z u).trans (eq z₀ u₀).symm)
  rw [sample_glue] at y
  have j := many_glue W o z u (plan _ ca.1).1
  rw [ind_yes ca,ind_yes j,ind_yes (show Y (proj (slot W) z) from y),mul_one]

theorem joint_bound (W : Finset (Fin n)) (P : Board n → Prop)
    (hc : 0 < c) (hn : 0 < (n:ℝ)) (hp : c/n < 1) (hg : 0 ≤ g) (hd : 0 < δ)
    (margin : 6+3*c+c*Real.exp 1 ≤ δ/4*g)
    (small : B*W.card*((c/n)*Real.exp g) ≤ 1)
    (thin : ζ*n*((c/n)*Real.exp g) ≤ 1) (he : 0 < η) (cut : η * Real.exp g ≤ 1)
    (hκ : 0 < κ) (low : κ*n ≤ W.card) (hx : Real.exp g ≤ (n:ℝ)/W.card)
    (plan : charged P W B δ η ζ κ) :
    ((n:ℝ)/W.card)^W.card * mass (c/n) P ≤
      2*Real.exp (-4*W.card) := by
  let A := fun s => P s ∧ tame δ η W (U.net s)
  let F := fun s => manyEdges W κ s ∧ ¬tame δ η W (U.net s)
  have b := cover (div_nonneg hc.le hn.le) hp.le (A := P) (B := F) ({()} : Finset Unit)
    (fun _ => A) (by
      intro s hs
      by_cases h : tame δ η W (U.net s)
      · exact .inr ⟨(),by simp,hs,h⟩
      exact .inl ⟨(plan _ hs).1,h⟩)
  rw [sum_singleton] at b
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
  rw [mul_add,two_mul]
  apply add_le_add
  · refine (mass_untame W hc hn hp hκ low hx hg hd he cut).trans ?_
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith [mul_pos hc (Real.exp_pos 1)]) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left (mass_tame W P hc hn hp hg small thin plan)
    (by positivity)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    (mass_minimum W hc hn hp hκ low ((Real.one_le_exp hg).trans hx)) (by positivity)).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right margin (Nat.cast_nonneg W.card : (0:ℝ) ≤ W.card)]

end
end ULocal
