module

public import TT.Sample

@[expose] public section

/-! Adapted from the companion two-point proof, the two-point module Step.
 The strict step when every row has a nonempty present section and the
last coordinate matters in every row. -/
namespace TT
open Finset Cells
noncomputable section
variable {n : ℕ} {F : Fin 3 → Family (n+1)}

theorem transformed {M V W : ℝ} (hV : 0 < V) (hW : 0 ≤ W)
    (he : M = P*W+Q*V) (n : ℕ) :
    normPow (e n) M * R (deg n) (Q*V/M) = normPow (e n) W - normPow (e n) V ∧
    normPow (e n) M * (A (deg n) (Q*V/M)-1) = normPow (e n) W - normPow (e n) M := by
  have hp := P_pos
  have hq := Q_pos
  have hM : 0 < M := by rw [he]; positivity
  have h1 : (1-Q*V/M)/P = W/M := by field_simp; linarith
  have h2 : Q*V/M/Q = V/M := by change Q*V/M/Q = _; field_simp
  have id (x : ℝ) (hx : 0 ≤ x) : normPow (e n) M * (x/M)^(e n) = normPow (e n) x := by
    unfold normPow
    rw [← Real.mul_rpow (by positivity) (by positivity),show M/P^3*(x/M)=x/P^3 by field_simp]
  unfold R A T root
  unfold e at id ⊢
  rw [h1,h2,mul_sub,id W hW,id V hV.le,mul_sub,id W hW,mul_one]
  exact ⟨rfl,rfl⟩

theorem single_switch (B : ℝ) (U V : Vector3) (j : Fin 3) :
    total B (fun i => if i = j then V i else U i) =
      total B U - normPow B (U j) + normPow B (V j) := by
  unfold total
  rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add _ (fun i => normPow B (U i)) (mem_univ j)]
  simp only [ite_true,add_sub_cancel_right]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [ite_eq_right (mem_erase.mp hi).1]

theorem contradiction_step (hn : 6 ≤ n)
    (hr : ∀ i, Right (F i)) (hf : ∀ i, Downward (F i))
    (hv : ∀ i, (present (F i)).Nonempty)
    (V M W : Vector3) (hV : ∀ i, V i = mass Q (present (F i)))
    (he : ∀ i, M i = P*W i+Q*V i) (hvw : ∀ i, V i < W i)
    (hm : ∀ i, M i ≤ mass Q (F i)) (hs : total (e (n+1)) M = 3)
    (ih : ∀ j, total (e n) (fun i => if i = j then V i else W i) ≤ 3) : False := by
  have hb := epos (n+1)
  have hbb := e_decr n
  have hB := hb.trans_le hbb
  have hp := P_pos
  have hq := Q_pos
  have vmin (i) : P^n ≤ V i := by
    obtain ⟨X,hx⟩ := hv i
    have hsub : ({∅} : Family n) ⊆ present (F i) :=
      singleton_subset_iff.mpr ((hf i).present _ hx _ (empty_subset _))
    rw [hV]
    simpa [mass,Q_add] using mass_mono Q_pos Q_lt_one hsub
  have vp (i) := (pow_pos hp n).trans_le (vmin i)
  have vm (i) : V i < M i := by
    rw [he,Q]
    nlinarith [hvw i]
  have mw (i) : M i < W i := by
    rw [he,Q]
    nlinarith [hvw i,P_lt_one]
  have mp (i) := (vp i).trans (vm i)
  have wm : total (e n) M < total (e n) W :=
    total_strict hB (fun i => (mp i).le) (fun i => (mw i).le) (mw 0)
  have h3 : 3 ≤ total (e n) M := by
    by_contra! h
    exact h.ne ((mean_transfer hb hbb (fun i => (mp i).le) h.le).2 hs.ge)
  let D := total (e n) W - 3
  have hd : 0 < D := sub_pos.mpr (h3.trans_lt wm)
  let u := fun i => normPow (e (n+1)) (M i)
  let a := fun i => Q*V i/M i
  have eq (i) := transformed (vp i) ((mp i).trans (mw i)).le (he i) n
  have hD (i) : D ≤ normPow (e n) (M i) * R (deg n) (a i) := by
    rw [(eq i).1]
    specialize ih i
    rw [single_switch] at ih
    unfold D
    linarith
  have marg (i) := entry (hr i) (hm i) (mp i) (vmin i) (hV i) (vm i) (hD i)
  obtain ⟨i,j,k,hij,hjk,hsum⟩ := order_three u
  have ht : u i + u j + u k = 3 := (hsum u).symm.trans hs
  have hu : mass Q (F i) ≤ 1 := by
    have he' : F i ⊆ star ∅ := by intro X _; simp [star]
    simpa [mass_star] using mass_mono Q_pos Q_lt_one he'
  have hmax : P^3 * u i ^ deg (n+1) ≤ 1 := by
    have h : u i ^ deg (n+1) = M i/P^3 := root_pow (deg_pos _) (div_nonneg
      (mp i).le (pow_nonneg hp.le _))
    rw [h,mul_div_cancel₀ _ (pow_pos hp 3).ne']
    exact (hm i).trans hu
  obtain ⟨l,h,cell,hl,hh⟩ := cover hn (by linarith : 1 ≤ u i) hmax
  have bad := exclude (deg_pos n) hd cell (marg i) (marg j) (marg k) hl hh hij hjk ht
  rw [(eq i).2,(eq j).2,(eq k).2] at bad
  unfold D total at bad
  unfold total at h3
  rw [hsum] at bad
  rw [hsum] at h3
  linarith

theorem step_nonempty (hn : 6 ≤ n)
    (hr : ∀ i, Right (F i)) (hf : ∀ i, Downward (F i))
    (hv : ∀ i, (present (F i)).Nonempty)
    (ih : ∀ j, total (e n) (fun i => if i = j then mass Q (present (F i))
      else mass Q (absent (F i))) ≤ 3)
    (hfail : 3 ≤ total (e (n+1)) (fun i => mass Q (F i))) :
    ∀ i, present (F i) = absent (F i) := by
  have hb := epos (n+1)
  have hbb := e_decr n
  have hB := hb.trans_le hbb
  let V := fun i => mass Q (present (F i))
  let U := fun i => mass Q (absent (F i))
  let M := fun i => mass Q (F i)
  have he (i) : M i = P*U i+Q*V i := by unfold M U V; rw [mass_split,Q_add]
  have hp := P_pos
  have hq := Q_pos
  have vle (i) : V i ≤ U i := mass_mono Q_pos Q_lt_one (hf i).nested
  have vn (i) : 0 ≤ V i := mass_nonneg Q_pos.le Q_lt_one.le _
  have mn (i) : 0 ≤ M i := mass_nonneg Q_pos.le Q_lt_one.le _
  have mlt (i) : M i ≤ U i := by rw [he,Q]; nlinarith [vle i,P_lt_one]
  have eq : ∀ i, V i = U i := by
    by_cases hx : ∃ j, V j = U j
    · obtain ⟨j,hj⟩ := hx
      have h0 : total (e n) U ≤ 3 := by
        have hf' : (fun i => if i = j then V i else U i) = U := by
          funext i; split <;> grind
        rw [← hf']
        exact ih j
      have h1 := (mean_transfer hb hbb (fun i => (vn i).trans (vle i)) h0).1
      intro i
      by_contra hn
      have hlt : M i < U i := by rw [he,Q]; nlinarith [(vle i).lt_of_ne hn,P_lt_one]
      exact (total_strict hb mn mlt hlt).not_ge (h1.trans hfail)
    push Not at hx
    have hlt (i) : V i < U i := (vle i).lt_of_ne (hx i)
    have h0 : total (e n) V < 3 := by
      let L := fun i => if i = (0:Fin 3) then V i else U i
      have hs : ∀ i, V i ≤ L i := by intro i; unfold L; split; exact le_rfl; exact vle i
      exact (total_strict hB vn hs (show V 1 < L 1 from hlt 1)).trans_le (ih 0)
    have h1 : total (e (n+1)) V < 3 := lt_of_not_ge fun h =>
      h0.ne ((mean_transfer hb hbb vn h0.le).2 h)
    obtain ⟨Z,hz,hz'⟩ := interpolate hb h1 hfail
      (show ∀ i, V i < M i by intro i; rw [he,Q]; nlinarith [hlt i])
    let W := fun i => (Z i-Q*V i)/P
    have hw (i) : Z i = P*W i+Q*V i := by
      unfold W; rw [mul_div_cancel₀ _ hp.ne']; ring
    have hw' (i) : V i < W i := by
      apply (lt_div_iff₀ hp).mpr
      unfold Q
      linarith [(hz' i).1]
    have hw'' (i) : W i ≤ U i := by
      apply (div_le_iff₀ hp).mpr
      linarith [(hz' i).2,he i]
    exfalso
    apply contradiction_step hn hr hf hv V Z W (fun _ => rfl) hw hw'
      (fun i => (hz' i).2) hz
    intro j
    apply le_trans _ (ih j)
    apply total_mono hB.le
    · intro i
      split
      · exact vn i
      exact (vn i).trans (hw' i).le
    intro i
    split
    · exact le_rfl
    exact hw'' i
  intro i
  apply Subset.antisymm (hf i).nested
  by_contra h
  exact (mass_strict Q_pos Q_lt_one ⟨(hf i).nested,h⟩).ne (eq i)

end
end TT
