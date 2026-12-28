module

public import Joined.WindowRepairs.Certificate
public import Joined.WindowRepairs.HighScore
public import Joined.WindowRepairs.Moments
public import Joined.WindowRepairs.Pairs
public import Joined.WindowRepairs.Slots

@[expose] public section

/-! 18.6, steps 3 and 4: the pools with a first row in `F` and other rows of `supp f` in the
interval. -/

namespace WindowRepairs

open Finset Filter Window WindowHomogeneous
open scoped BigOperators Topology

variable {N : ℕ} {v : Fin N → ℝ} {d m k n n₀ : ℕ} {β β₁ τ C w a e M : ℝ} {X P U : Row N}

/-- The rows of a good partition. -/
def Fine (A F : Family N) (v : Fin N → ℝ) (β a w : ℝ) : List (Row N) → Prop
  | [] => False
  | X :: t => (X ∈ F ∧ RowOk v β X) ∧ ∀ Y ∈ t, Slot v β a w Y ∧ Y ∈ A

/-- A good pool. -/
def GoodPool (A F : Family N) (v : Fin N → ℝ) (β a w : ℝ) (d m : ℕ) (U : Row N) : Prop :=
  ∃ t, IsDraw d m U t ∧ Fine A F v β a w t

theorem sum_scores_le {v : Fin N → ℝ} (ha : 0 ≤ a) (he : a+w ≤ e) : ∀ t : List (Row N),
    (∀ Y ∈ t, InSlot v a w Y) → 0 ≤ (t.map (score v)).sum ∧ (t.map (score v)).sum ≤ t.length*e
  | [], _ => by simp
  | X :: t, h => by
    have h₁ := h X List.mem_cons_self
    have h₂ := sum_scores_le ha he t fun Y hY => h Y (List.mem_cons_of_mem _ hY)
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    push_cast
    constructor
    · linarith [h₁.1,h₂.1]
    · linarith [h₁.2,h₂.2]

/-- The score of a good pool. -/
theorem good_score {A F : Family N} (ha : 0 ≤ a) (he : a+w ≤ e) (hU : U.card = (k+1)*d)
    {t : List (Row N)} (ht : IsDraw d (k+1) U t) (hf : Fine A F v β a w t) :
    ∃ X ∈ F, score v X ≤ score v U ∧ score v U ≤ score v X+k*e := by
  cases t with
  | nil => exact hf.elim
  | cons X t =>
    have h₁ := ht.sum_eq v hU
    have h₂ := sum_scores_le ha he t fun Y hY => (hf.2 Y hY).1.1
    have h₃ : t.length = k := ht.2.2.length
    rw [h₃] at h₂
    simp only [List.map_cons,List.sum_cons] at h₁
    exact ⟨X,hf.1.1,by linarith [h₂.1],by linarith [h₂.2]⟩

/-- On one pool the good draws are few unless the pool has many rows of `F`. -/
theorem good_upper {A F : Family N} (hs : Small v d (k+2) β β₁ τ (2*C+1) w) (hτ : 0 ≤ τ)
    (ha : 0 ≤ a) (he : a+w ≤ e) (hme : (k+2:ℕ)*e ≤ 1) (hF : ∀ X ∈ F, |score v X| ≤ C)
    (hU : U.card = (k+2)*d) :
    seqAvg d (k+2) U (fun t => ind (Fine A F v β a w t)) ≤
      ((Kp β₁ τ w)^k*√(k+1))*((rowAvg d U fun X => ind (X ∈ F))*ind (GoodPool A F v β a w d (k+2) U))+
        ind (β*(k+2:ℕ) < |sq v U-(k+2:ℕ)|) := by
  classical
  have hw := hs.w_pos
  have he₀ : 0 ≤ e := by linarith
  have hK := Kp_pos_le hτ hs
  have hC : 0 ≤ 2*C+1 := hs.C_nonneg
  have hQ : 0 ≤ (Kp β₁ τ w)^k*√(k+1) := by positivity
  have hp : 0 ≤ rowAvg d U fun X => ind (X ∈ F) := rowAvg_nonneg fun _ _ _ => ind_nonneg _
  by_cases hg : GoodPool A F v β a w d (k+2) U
  swap
  · refine le_trans (le_of_eq ?_) (add_nonneg (mul_nonneg hQ (mul_nonneg hp (ind_nonneg _)))
      (ind_nonneg _))
    exact (seqAvg_congr fun t ht => ind_false fun hf => hg ⟨t,ht,hf⟩).trans
      (seqAvg_const hU.ge 0)
  rw [ind_true hg,mul_one]
  by_cases hsq : β*(k+2:ℕ) < |sq v U-(k+2:ℕ)|
  · rw [ind_true hsq]
    have h₁ : seqAvg d (k+2) U (fun t => ind (Fine A F v β a w t)) ≤ 1 :=
      (seqAvg_mono fun t _ => ind_le_one _).trans_eq (seqAvg_const hU.ge 1)
    have := mul_nonneg hQ hp
    linarith
  rw [ind_false hsq,add_zero]
  push Not at hsq
  obtain ⟨t,ht,hf⟩ := hg
  obtain ⟨X₀,hX₀,h₁,h₂⟩ := good_score ha he hU ht hf
  have h₃ := _root_.abs_le.mp (hF X₀ hX₀)
  have h₄ : ((k+1:ℕ):ℝ)*e ≤ 1 := by push_cast at hme ⊢; linarith
  rw [← rowAvg_mul]
  refine rowAvg_mono fun X hX hc => ?_
  have hcard : (k+1)*d ≤ (U \ X).card := card_sdiff_row hU.ge hX hc
  by_cases hXF : X ∈ F ∧ RowOk v β X
  swap
  · refine le_trans (le_of_eq ?_) (mul_nonneg hQ (ind_nonneg _))
    exact (seqAvg_congr fun t _ => ind_false fun hf => hXF hf.1).trans (seqAvg_const hcard 0)
  rw [ind_true hXF.1,mul_one]
  refine (seqAvg_mono fun t _ => ind_mono fun hf Y hY => (hf.2 Y hY).1).trans
    (slot_upper (m := k+2) (C := 2*C+1) hs hτ ha he hme ?_)
  have h₅ := _root_.abs_le.mp (hF X hXF.1)
  have h₆ := _root_.abs_le.mp hsq
  have h₇ := _root_.abs_le.mp hXF.2
  refine ⟨?_,by omega,?_,?_⟩
  · rw [card_sdiff_of_subset hX,hU,hc,Nat.succ_mul (k+1)]; omega
  · rw [sq_sdiff v hX,_root_.abs_le]
    push_cast at h₆ ⊢
    constructor <;> nlinarith [h₆.1,h₆.2,h₇.1,h₇.2]
  · rw [score_sdiff v hX,_root_.abs_le]
    push_cast
    constructor <;> nlinarith

/-- **18.6, step 3**: the mean density of `F` in good pools. -/
theorem good_mean {r : ℕ} {A F : Family N} (h : Scores r d v τ) (hN : 18432 ≤ N) (hr : 5 ≤ r)
    (hkr : n₀+(k+2) ≤ r) (hs : Small v d (k+2) β β₁ τ (2*C+1) w)
    (hR : Room v d (k+2) β β₁ τ C a w e M n₀) (hF : ∀ X ∈ F, |score v X| ≤ C)
    (hK : 0 ≤ Kl β₁ τ w M) (hK₁ : Kl β₁ τ w M ≤ 1) :
    (Kl β₁ τ w M)^(k+1)*dens d F ≤
      ((Kp β₁ τ w)^k*√(k+1))*rowAvg ((k+2)*d) univ (fun U => (rowAvg d U fun X => ind (X ∈ F))*
        ind (GoodPool A F v β a w d (k+2) U))+
      rowAvg ((k+2)*d) univ (fun U => ind (β*(k+2:ℕ) < |sq v U-(k+2:ℕ)|))+
      (k+1:ℕ)*(2*(dens d F)^(3/4:ℝ)*(rowAvg d univ fun X => ind (¬RowOk v β X))^(1/2:ℝ)+
        2*(dens d F)^(3/4:ℝ)*(dens d (failing A v d a))^(1/2:ℝ))+
      rowAvg d univ (fun X => ind (¬RowOk v β X)) := by
  classical
  have hτ := h.tau_nonneg
  have hd := h.d_pos
  have hcu : (univ : Row N).card = r*d := by rw [card_univ,Fintype.card_fin,h.card]
  have hmd : (k+2)*d ≤ (univ : Row N).card := by
    rw [hcu]; exact Nat.mul_le_mul_right _ (by omega)
  have hdN : 5*d ≤ N := by rw [h.card]; exact Nat.mul_le_mul_right _ hr
  set L := (Kl β₁ τ w M)^(k+1)
  have hL : 0 ≤ L := pow_nonneg hK _
  have hL₁ : L ≤ 1 := pow_le_one₀ hK hK₁
  let bad : Row N → ℝ := fun X => ind (¬RowOk v β X)
  let fail : Row N → ℝ := fun X => ind (X ∈ failing A v d a)
  have h₁ : L*dens d F ≤ seqAvg d (k+2) univ (fun t => ind (Fine A F v β a w t))+
      ((k+1:ℕ)*(rowAvg d univ (fun X => ind (X ∈ F)*rowAvg d (univ \ X) bad)+
        rowAvg d univ (fun X => ind (X ∈ F)*rowAvg d (univ \ X) fail)))+rowAvg d univ bad := by
    unfold dens
    rw [← rowAvg_mul]
    change _ ≤ rowAvg d univ _+_+_
    rw [← rowAvg_add,← rowAvg_mul,← rowAvg_add,← rowAvg_add]
    refine rowAvg_mono fun X hX hc => ?_
    have hcard : (k+1)*d ≤ (univ \ X).card := card_sdiff_row hmd hX hc
    have hcard₁ : d ≤ (univ \ X).card := (Nat.le_mul_of_pos_left _ (by omega)).trans hcard
    have hb : 0 ≤ rowAvg d (univ \ X) bad := rowAvg_nonneg fun _ _ _ => ind_nonneg _
    have hf : 0 ≤ rowAvg d (univ \ X) fail := rowAvg_nonneg fun _ _ _ => ind_nonneg _
    have hsn : 0 ≤ seqAvg d (k+1) (univ \ X) (fun t => ind (Fine A F v β a w (X :: t))) :=
      seqAvg_nonneg hcard fun _ _ => ind_nonneg _
    by_cases hXF : X ∈ F
    swap
    · rw [ind_false hXF]
      have := ind_nonneg (¬RowOk v β X)
      simp only [bad]; simp only [mul_zero,zero_mul,add_zero]; linarith
    rw [ind_true hXF]
    by_cases hok : RowOk v β X
    swap
    · have : bad X = 1 := ind_true hok
      rw [this]
      have : 0 ≤ ((k+1:ℕ):ℝ)*(1*rowAvg d (univ \ X) bad+1*rowAvg d (univ \ X) fail) := by
        positivity
      linarith
    have hfar : Far v d (k+2) C e (k+1) (r-(k+2)+(k+1)) (univ \ X) := by
      have hrk : r-(k+2)+(k+1) = r-1 := by omega
      have hr₁ : ((r-1:ℕ):ℝ) = r-1 := by rw [Nat.cast_sub (by omega)]; simp
      have he₀ : 0 ≤ e := (add_nonneg hR.start hR.w_nonneg).trans hR.finish
      have h₅ := _root_.abs_le.mp hok
      have hu : sq v univ = r-1/d := by
        have := h.norm
        have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
        change ∑ x, (v x)^2 = _
        rw [eq_sub_iff_add_eq,← mul_right_inj' hd',mul_add,this,h.card]
        push_cast; field_simp; ring
      have hd₁ : 0 ≤ 1/(d:ℝ) ∧ 1/(d:ℝ) ≤ 1 := by
        have : (1:ℝ) ≤ d := by exact_mod_cast hd
        exact ⟨by positivity,by rw [div_le_one (by linarith)]; exact this⟩
      rw [hrk]
      refine ⟨?_,?_,?_⟩
      · rw [card_sdiff_of_subset hX,hcu,hc,Nat.sub_mul,one_mul]
      · rw [sq_sdiff v hX,hu,hr₁,_root_.abs_le]
        have := hR.beta
        push_cast
        constructor <;> linarith [h₅.1,h₅.2,hd₁.1,hd₁.2]
      · have h0 : score v univ = 0 := h.zero
        rw [score_sdiff v hX,h0,zero_sub,abs_neg]
        push_cast
        have := hF X hXF
        linarith
    have h₂ := slot_lower hR hK hK₁ (k := k+1) (n := r-(k+2)) (by omega) hfar
    rw [mul_one,one_mul,one_mul]
    refine h₂.trans ?_
    have h₃ := seqAvg_sum (d := d) bad (k := k+1) hcard
    have h₄ := seqAvg_sum (d := d) fail (k := k+1) hcard
    rw [mul_add,← h₃,← h₄]
    have h₅ : 0 ≤ bad X := ind_nonneg _
    refine le_trans ?_ (le_add_of_nonneg_right h₅)
    rw [← seqAvg_add,← seqAvg_add]
    refine seqAvg_mono fun t ht => ?_
    have hbn : 0 ≤ (t.map bad).sum := List.sum_nonneg fun x hx => by
      obtain ⟨Y,_,rfl⟩ := List.mem_map.mp hx; exact ind_nonneg _
    have hfn : 0 ≤ (t.map fail).sum := List.sum_nonneg fun x hx => by
      obtain ⟨Y,_,rfl⟩ := List.mem_map.mp hx; exact ind_nonneg _
    have hin := ind_nonneg (Fine A F v β a w (X :: t))
    change _ ≤ ind (Fine A F v β a w (X :: t))+((t.map bad).sum+(t.map fail).sum)
    by_cases hb : ∃ Y ∈ t, ¬RowOk v β Y
    · obtain ⟨Y,hY,hYb⟩ := hb
      have := one_le_sum (φ := bad) (fun _ => ind_nonneg _) hY (ind_true hYb).ge
      linarith [ind_le_one ((∀ Y ∈ t, Slot v β a w Y) ∨ ∃ Y ∈ t, ¬RowOk v β Y)]
    by_cases hall : ∀ Y ∈ t, Slot v β a w Y
    swap
    · rw [ind_false (not_or.mpr ⟨hall,hb⟩)]; linarith
    by_cases hA : ∀ Y ∈ t, Y ∈ A
    · rw [ind_true (show Fine A F v β a w (X :: t) from
        ⟨⟨hXF,hok⟩,fun Y hY => ⟨hall Y hY,hA Y hY⟩⟩)]
      linarith [ind_le_one ((∀ Y ∈ t, Slot v β a w Y) ∨ ∃ Y ∈ t, ¬RowOk v β Y)]
    · push Not at hA
      obtain ⟨Y,hY,hYA⟩ := hA
      have := one_le_sum (φ := fail) (fun _ => ind_nonneg _) hY
        (ind_true (mem_failing.mpr ⟨(ht.sub Y hY).2,hYA,(hall Y hY).1.1.le⟩)).ge
      linarith [ind_le_one ((∀ Y ∈ t, Slot v β a w Y) ∨ ∃ Y ∈ t, ¬RowOk v β Y)]
  have h₂ : seqAvg d (k+2) univ (fun t => ind (Fine A F v β a w t)) ≤
      ((Kp β₁ τ w)^k*√(k+1))*rowAvg ((k+2)*d) univ (fun U => (rowAvg d U fun X => ind (X ∈ F))*
        ind (GoodPool A F v β a w d (k+2) U))+
      rowAvg ((k+2)*d) univ (fun U => ind (β*(k+2:ℕ) < |sq v U-(k+2:ℕ)|)) := by
    rw [← seqAvg_pool hmd,← rowAvg_mul,← rowAvg_add]
    exact rowAvg_mono fun U _ hU => good_upper hs hτ hR.start hR.finish hR.total hF hU
  have h₃ := two_exclusive hdN hN (φ := fun X => ind (X ∈ F)) (ψ := bad)
    (fun X => ⟨ind_nonneg _,ind_le_one _⟩) (fun X => ⟨ind_nonneg _,ind_le_one _⟩)
  have h₄ := two_exclusive hdN hN (φ := fun X => ind (X ∈ F)) (ψ := fail)
    (fun X => ⟨ind_nonneg _,ind_le_one _⟩) (fun X => ⟨ind_nonneg _,ind_le_one _⟩)
  have h₅ := mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (Nat.cast_nonneg (α := ℝ) (k+1))
  unfold dens at h₁ ⊢
  linarith

end WindowRepairs
