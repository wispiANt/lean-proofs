module
public import Fusible.COrbit
public import Fusible.MonP
public import Mathlib.Tactic.LinearCombination

/-! Closed-bottom MON for canonical depth. The count descent and GC walk are
from MonP.same_cell_mono', walk and mainStep. Heights indexing frames and gaps
are untouched. Only actual nonterminal orbit steps get +1; terminals get 0. -/
@[expose] public section
namespace FusibleNumber.TheoremC.DepthMon
open GapA2 Cell MonP
noncomputable section

def DepthAt (u Y : ℚ) : Prop :=
  ∀ t ρ : ℚ, IsFusible t → IsFusible ρ → InW Y ρ → t < Y+1 →
    (¬ IsSucc Y ∨ Y+1-2*gapOf Y ≤ t) → t<u → ρ<u →
    Pw (Edef Y t) (Edef Y ρ) → depth t ≤ depth ρ

private theorem cell_depth {u v Z : ℚ} {p : ℕ} (ih : IH u) (hv : IsFusible v) (vu : v<u)
    (v2 : 2 ≤ v) (iv : InIv Z (Z+gapOf Z) v p) :
    IsFusible (partner Z (Z+gapOf Z) v p) ∧ depth v = depth (partner Z (Z+gapOf Z) v p) + 1 := by
  have hm := (cell_exact ih hv vu iv).1
  have lt := (descent_value iv).2.2.2.2
  have ht := (smaller_orbit ih _ hm (lt.trans vu)).1
  rw [← T_eq iv] at ht ⊢
  exact ⟨T_eq iv ▸ hm, depth_step v2 ht⟩

private theorem sameDepth {u Y tb tr Z : ℚ} (hIH : IH u) (hMonZ : DepthAt u Z) (hY : IsFusible Y)
    (hb : IsFusible tb) (hr : IsFusible tr) (hbu : tb < u) (hru : tr < u)
    (hWb : InWc Y tb) (hWr : InWc Y tr) (hZb : IsBase tb Z) (hZr : IsBase tr Z)
    (hP : Pw (Edef Y tb) (Edef Y tr)) (hb2 : 2 ≤ tb) (hr2 : 2 ≤ tr) : depth tb ≤ depth tr := by
  obtain ⟨pb, hpb⟩ := cell_iv hZb
  obtain ⟨pr, hpr⟩ := cell_iv hZr
  obtain ⟨hFb, hHb⟩ := cell_depth hIH hb hbu hb2 hpb
  obtain ⟨hFr, hHr⟩ := cell_depth hIH hr hru hr2 hpr
  obtain ⟨-, -, -, hWb', hltb⟩ := descent_value hpb
  obtain ⟨-, -, -, hWr', hltr⟩ := descent_value hpr
  obtain ⟨Nb, hNb, hcb⟩ := cell_lemma' hY hWb hZb hpb
  obtain ⟨Nr, hNr, hcr⟩ := cell_lemma' hY hWr hZr hpr
  have hNN : Nb = Nr := by
    have hg := gapOf_pos Z
    have : (Nb : ℚ) * gapOf Z = Nr * gapOf Z := by linarith
    exact_mod_cast mul_right_cancel₀ hg.ne' this
  subst hNN
  have := hMonZ _ _ hFb hFr hWr' hWb'.2 (Or.inr hWb'.1.le) (by linarith) (by linarith) (Pw_descent (pc Nb) _ hcb hcr hP)
  omega
private theorem walkDepth {u Y Z' t : ℚ} {N : ℕ} {w : ℚ} (hIH : IH u)
    (hrec : ∀ F, IsFusible F → F < Y → DepthAt u F) (hZY : Z' < Y)
    (hN : 2 ≤ N) (hNe : Even N) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hP : Pw ((N : ℚ) + Edef Z' t) ((N : ℚ) - 1 + w))
    (ht : IsFusible t) (htu : t < u) (ht2 : 2 ≤ t) :
    ∀ n : ℕ, ∀ (j : ℕ) (F ρj : ℚ), hmax F = n → IsFusible F → F ≤ Z' →
      gapOf F = 2 ^ j * gapOf Z' → Z' - F = (2 ^ (j + 1) - 2) * gapOf Z' →
      IsFusible ρj → InW F ρj → ρj < u →
      (∀ i, cnt (Edef F ρj) i = cnt w (i - 1) - (1 + j)) → t < F + 1 →
      depth t ≤ depth ρj := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro j F ρj hn hF hFZ hgF hZF hρF hWρ hρu hcnt htF
  have hg' := gapOf_pos Z'
  have hFv : F = Z' - (2 ^ (j + 1) - 2) * gapOf Z' := by linarith
  have hpj : (1 : ℚ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hpj1 : (2 : ℚ) ^ (j + 1) = 2 * 2 ^ j := by ring
  -- GC premise at frame j: V = v - (2^(j+1) - 2) > 0
  have hv : (2 : ℚ) ^ (j + 1) - 2 < Edef Z' t := by
    unfold Edef; rw [lt_div_iff₀ hg']; linarith
  have hv0 : 0 < Edef Z' t := by linarith
  have hEt : Edef F t = (Edef Z' t - ((2 : ℚ) ^ (j + 1) - 2)) / 2 ^ j := by
    unfold Edef; rw [hgF, hFv]; field_simp; ring
  have hPF : Pw (Edef F t) (Edef F ρj) := by
    intro i hi
    rw [hcnt] at hi ⊢
    rw [hEt, cnt_scale]
    have := gc_counts N hN hNe (Edef Z' t) w hv0 hw0 hw1 hP j hv (i - 1) (by omega)
    omega
  have hρ2 : 2 ≤ ρj := ht2.trans (Edef_le_iff.mp (Pw_le
    (div_pos (by linarith : 0 < F+1-t) (gapOf_pos F))
    (div_pos (by linarith [hWρ.2] : 0 < F+1-ρj) (gapOf_pos F)) hPF))
  have hFY : F < Y := by linarith
  by_cases hin : F + 1 - 2 * gapOf F < t
  · exact hrec F hF hFY t ρj ht hρF hWρ htF (Or.inr hin.le) htu hρu hPF
  by_cases hs : IsSucc F
  swap
  · exact hrec F hF hFY t ρj ht hρF hWρ htF (Or.inl hs) htu hρu hPF
  obtain ⟨F', hF', hFF, hgF', hhF⟩ := succ_facts hs
  have hgF'0 := gapOf_pos F'
  have hF'lt : F' < F := by linarith
  have hbase : IsBase ρj F' := base_of_succ hF' hFF hgF' (InW.wc hWρ)
  push Not at hin
  by_cases hte : F' + 1 ≤ t
  · -- `t` at the left end of the cell of `F'`: same cell as `ρ_j`
    have hbt : IsBase t F' := ⟨hF', by linarith, fun w' _ hwt => by linarith⟩
    exact sameDepth hIH (hrec F' hF' (by linarith)) hF ht hρF htu hρu
      ⟨by linarith, htF⟩ (InW.wc hWρ) hbt hbase hPF ht2 hρ2
  · push Not at hte
    obtain ⟨p, hp⟩ := cell_iv hbase
    obtain ⟨hFr, hHr⟩ := cell_depth hIH hρF hρu hρ2 hp
    obtain ⟨-, -, -, hW', hlt'⟩ := descent_value hp
    obtain ⟨Nc, hNc, hc⟩ := cell_lemma' hF (InW.wc hWρ) hbase hp
    have hNc0 : Nc = 0 := by
      have h0 : (Nc : ℚ) * gapOf F' = 0 := by linarith
      have : (Nc : ℚ) = 0 := (mul_eq_zero.mp h0).resolve_right hgF'0.ne'
      exact_mod_cast this
    subst hNc0
    have hlam : ((hmax F : ℤ) - hmax F') = 1 := by rw [hhF]; push_cast; ring
    have hc' : ∀ i, cnt (Edef F' (partner F' (F' + gapOf F') ρj p)) i = cnt w (i - 1) - (1 + (j + 1)) := by
      intro i
      rw [hc i, hlam, show i + 1 - 1 = i by ring, hcnt i, pc_zero]
      omega
    have hg2 : gapOf F' = 2 ^ (j + 1) * gapOf Z' := by
      linear_combination hgF' + 2 * hgF
    have hZF2 : Z' - F' = (2 ^ (j + 1 + 1) - 2) * gapOf Z' := by
      linear_combination hZF + hFF + hgF' + 2 * hgF
    have := ihn (hmax F') (by omega) (j + 1) F' _ rfl hF' (by linarith) hg2 hZF2 hFr hW'
      (by linarith) hc' hte
    omega
private theorem step {u Y : ℚ} (hIH : IH u) (hY : IsFusible Y)
    (hrec : ∀ F, IsFusible F → F < Y → DepthAt u F) : DepthAt u Y := by
  intro t ρ ht hρ hWρ htY hdisj htu hρu hP
  have hG := gapOf_pos Y
  have ht0 := ht.nonneg
  have hEt0 : 0 < Edef Y t := div_pos (by linarith) hG
  have hEr0 : 0 < Edef Y ρ := div_pos (by linarith [hWρ.2]) hG
  have htρ : t ≤ ρ := Edef_le_iff.mp (Pw_le hEt0 hEr0 hP)
  by_cases term : t<2
  · simp [depth_low term]
  have ht2 := le_of_not_gt term
  have hρ2 := ht2.trans htρ
  have hY0 : 0 < Y := by linarith
  have hh : 0 < hmax Y := by
    rcases Nat.eq_zero_or_pos (hmax Y) with h | h
    · have := FusH.eq_zero (h ▸ fusH_hmax hY); linarith
    · exact h
  have hlow : IsFusible (Y - 2 * gapOf Y) := by rw [two_gapOf]; exact (fusH_hmax hY).sub hh
  have hlow0 := hlow.nonneg
  obtain ⟨Z', hZ'F, hZ'le, hZ'max⟩ := exists_pred (t := ρ - 1) (by linarith [hWρ.1])
  have hZ : IsBase ρ Z' := ⟨hZ'F, hZ'le, hZ'max⟩
  obtain ⟨h1, h2, h4, -⟩ := cell_setup hY hWρ hZ
  have hρs := base_lt_succ hZ
  have hg' := gapOf_pos Z'
  have hZY : Z' < Y := by linarith
  by_cases hsame : Z' + 1 ≤ t
  · -- same cell
    have hbt : IsBase t Z' := ⟨hZ'F, by linarith, fun w hw hwt => hZ'max w hw (by linarith)⟩
    exact sameDepth hIH (hrec Z' hZ'F hZY) hY ht hρ htu hρu ⟨by linarith, by linarith⟩
      (InW.wc hWρ) hbt hZ hP ht2 hρ2
  push Not at hsame
  by_cases hs : IsSucc Y
  · -- a successor's window is one cell
    exfalso
    obtain ⟨p, hp, hYp, hgp, -⟩ := succ_facts hs
    have hlo : Y + 1 - 2 * gapOf Y ≤ t := hdisj.resolve_left (not_not.mpr hs)
    have hpZ : p ≤ Z' := by linarith
    rcases hpZ.lt_or_eq with hlt | heq
    · exact no_between hp hZ'F hlt (by linarith)
    · subst heq; linarith
  -- non-successor anchor: `h(Z') ≥ h(Y)`, so `N = (Y - Z')/m(Z')` is even
  have hhZ : hmax Y ≤ hmax Z' := by
    by_contra hc
    push Not at hc
    have hh1 : hmax Y = hmax Z' + 1 := by omega
    apply hs
    refine ⟨Z', hZ'F, ?_⟩
    have : gapOf Z' = 2 * gapOf Y := by unfold gapOf; rw [hh1, pow_succ (2 : ℚ) (hmax Z' + 1)]; field_simp
    linarith
  obtain ⟨p, hp⟩ := cell_iv hZ
  obtain ⟨N1, hN1, -, -, hratio, hEρ, hA, hB, -, hE1, -⟩ := cell_lemma hY hWρ hZ hp
  have hEven : Even (N1 + 1) := by
    obtain ⟨A, hA'⟩ := (fusH_hmax hY).dyadic (hmax Z') hhZ
    obtain ⟨B, hB'⟩ := (fusH_hmax hZ'F).dyadic_self
    have hp2 : (0 : ℚ) < 2 ^ hmax Z' := by positivity
    have e : ((N1 : ℚ) + 1) = 2 * ((A : ℚ) - B) := by
      have h3 : (A : ℚ) / 2 ^ hmax Z' - B / 2 ^ hmax Z' = ((N1 : ℚ) + 1) / (2 * 2 ^ hmax Z') := by
        rw [← hA', ← hB']
        have := hN1
        unfold gapOf at this
        rw [pow_succ] at this
        rw [this]; field_simp; ring
      field_simp at h3
      linarith
    have ez : ((N1 : ℤ) + 1) = 2 * (A - B) := by exact_mod_cast e
    exact ⟨(N1 + 1) / 2, by omega⟩
  have hN2 : 2 ≤ N1 + 1 := by
    obtain ⟨r, hr⟩ := hEven; omega
  set lam : ℤ := (hmax Y : ℤ) - hmax Z' with hlam
  have hEt : Edef Y t = 2 ^ lam * ((((N1 + 1 : ℕ) : ℚ)) + Edef Z' t) := by
    rw [← hratio]
    unfold Edef
    rw [hN1]; push_cast; field_simp; ring
  have hEρ' : Edef Y ρ = 2 ^ lam * ((((N1 + 1 : ℕ) : ℚ)) - 1 + cellRest Z' ρ) := by
    rw [hEρ]; push_cast; ring
  have hP' : Pw ((((N1 + 1 : ℕ) : ℚ)) + Edef Z' t) ((((N1 + 1 : ℕ) : ℚ)) - 1 + cellRest Z' ρ) :=
    Pw_unscale lam (by rw [← hEt, ← hEρ']; exact hP)
  have hX0 : 0 < cellRest Z' ρ := lt_trans (by positivity) hA
  have hX1 : cellRest Z' ρ ≤ 1 :=
    hB.trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  obtain ⟨hFr, hHr⟩ := cell_depth hIH hρ hρu hρ2 hp
  obtain ⟨-, -, -, hW', hlt'⟩ := descent_value hp
  have hc0 : ∀ i, cnt (Edef Z' (partner Z' (Z' + gapOf Z') ρ p)) i = cnt (cellRest Z' ρ) (i - 1) - (1 + 0) := by
    intro i
    have := cnt_descent 0 0 hA hB i
    simp only [zpow_zero, one_mul, Nat.cast_zero, zero_add, add_zero, pc_zero] at this
    rw [hE1, this]
  have := walkDepth hIH hrec hZY hN2 hEven hX0 hX1 hP' ht htu ht2 (hmax Z') 0 Z' _ rfl hZ'F le_rfl
    (by simp) (by norm_num) hFr hW' (by linarith) hc0 hsame
  omega
/-- MON-P and MON* together, by well-founded induction on the base. -/
theorem main {u : ℚ} (hIH : IH u) : ∀ Y, IsFusible Y → DepthAt u Y := by
  intro Y hY
  have key : ∀ s : {z : ℚ // IsFusible z}, DepthAt u s.1 := fun s =>
    wellFounded_lt.induction s (fun s ih => step hIH s.2 (fun F hF hlt => ih ⟨F, hF⟩ hlt))
  exact key ⟨Y, hY⟩

#print axioms main
end
end FusibleNumber.TheoremC.DepthMon
