module
public import Rainbow.BlockChoice
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Rainbow
open Classical Finset Real
variable {I X Y : Type} {E : Board I X Y} {R : Finset I} {P : Finset X}
  {F : I → Finset Y} {d L : ℕ} {μ : ℝ}

theorem impossible_cost [Fintype Y] {D : Finset Y} {f : ℕ}
    (hc : R.card = P.card+1) (hd : 1 ≤ d) (dt : d ≤ P.card)
    (cf : ∀ i ∈ R, (F i).card = P.card+d) (w : Y → ℕ)
    (mass : (P.card:ℝ)*(d+(f:ℝ))/3 ≤ ∑ y ∈ univ \ D, (w y:ℝ))
    (opt : ∀ y, ((d:ℝ)+f+w y)^16 / cost R F 1 (insert y D) ≤
      ((d:ℝ)+f)^16 / cost R F 1 D) : False := by
  have ne : R.Nonempty := card_pos.mp (by omega)
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have tp : 0 < (P.card:ℝ) := by exact_mod_cast (show 0 < P.card by omega)
  have cp := cost_pos ne F D
  let u := (d:ℝ)+f
  have up : 0 < u := by unfold u; positivity
  have h : (∑ y ∈ univ \ D, 16*(w y:ℝ)*cost R F 1 D) ≤
      ∑ y ∈ univ \ D, u*(cost R F 1 (insert y D)-cost R F 1 D) :=
    sum_le_sum fun y _ => ratio_step up (Nat.cast_nonneg _) cp (cost_pos ne _ _) (opt y)
  rw [← sum_mul,← mul_sum,← mul_sum] at h
  have tc := total_cost R F 1 D (univ \ D) (by norm_num) sdiff_disjoint cf
  rw [Nat.cast_add] at tc
  have le : (P.card:ℝ)+d ≤ 2*P.card := by exact_mod_cast (show P.card+d ≤ 2*P.card by omega)
  have bound : ((P.card:ℝ)+d)*(exp 1-1) ≤ 4*P.card := by
    nlinarith [mul_le_mul_of_nonneg_left exp_one_lt_three.le (show 0 ≤ (P.card:ℝ)+d by positivity)]
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (tc.trans (mul_le_mul_of_nonneg_right bound cp.le)) up.le)
  rw [← mul_assoc u] at h'
  have a := le_of_mul_le_mul_right h' cp
  change (P.card:ℝ)*u/3 ≤ _ at mass
  linarith [mul_pos tp up]

theorem can_shrink [Fintype Y] (minimality : ∀ g, Stage E R P ∅ g → g ≤ 0) (hc : R.card = P.card+1) (cl : Closed E R P)
    (hd : 1 ≤ d) (dt : d ≤ P.card) (hu : 1 ≤ μ) (hb : Bounded E R μ)
    (hr : Rows E R (P.card+d)) (hf : ∀ i ∈ R, F i ⊆ (E i).image Prod.snd)
    (cf : ∀ i ∈ R, (F i).card = P.card+d) (hl : 17*log (2*P.card) < L)
    (lp : 1 ≤ L) (ld : 2*L ≤ d) :
    ∃ D f, Stage E R P D f ∧ Budget R F L D ∧ (P.card:ℝ) ≤ 16*μ*f := by
  by_contra! small
  have mp : 0 < μ := by linarith
  have ne : 0 < (P.card:ℝ) := by exact_mod_cast (show 0 < P.card by omega)
  have light : ∀ y, 16*(weight E R P y:ℝ) ≤ P.card := by
    intro y
    have empty : trim (trim E ∅) ∅ = E := by funext i; simp [trim]
    -- No reduction of positive size at zero loss is needed in this case.
    have h := minimality
    · have st := stage_step (E:=E) (D:=∅) (Z:=∅) (f:=0) (show R ⊆ R from Subset.rfl)
        (show P ⊆ P from Subset.rfl) le_rfl rfl hc (by rw [empty];exact cl) h y
      rw [empty,zero_add] at st
      have b : Budget R F L (insert y ∅) := by
        intro i _
        exact (card_le_card inter_subset_left).trans (by simpa using lp)
      have h' := small _ _ st b
      unfold weight
      nlinarith [mul_le_mul_of_nonneg_right hu
        (Nat.cast_nonneg (α:=ℝ) (R.filter (Hit E P {y})).card)]
  obtain ⟨D,f,st,b,_,maximal,opt⟩ := block_choice hc cl hd dt F hl
  have sm := (small D f st b).le
  obtain ⟨S,ss,M,ms,Z,hz,hm,cs,closed⟩ := st
  have rows := tracked_rows F (by omega : L ≤ d) hr hf cf D b
  have mass := block_mass hu hb light ss ms hz hm cs ld rows sm
  exact impossible_cost hc hd dt cf _ mass (fun y =>
    opt y _ (stage_step ss ms hz hm cs closed maximal y))

end Rainbow

namespace Rainbow
open Classical Finset
variable {I X Y : Type} {E : Board I X Y} {R : Finset I} {P : Finset X}
  {F : I → Finset Y} {d L : ℕ} {μ : ℝ} {D : Finset Y} {f : ℕ}

theorem stage_output (st : Stage E R P D f) (hb : Bounded E R μ)
    (rows : Rows (trim E D) R (P.card+d)) :
    ∃ (E' : Board I X Y) (S : Finset I) (M : Finset X), M.card + f = P.card ∧ S.card = M.card+1 ∧
      Bounded E' S μ ∧ Rows E' S (M.card+d) ∧ Closed E' S M := by
  obtain ⟨S,ss,M,_,Z,hz,hm,cs,cl⟩ := st
  refine ⟨_,S,M,hm,cs,?_,?_,cl⟩
  · intro b
    apply le_trans _ (hb b)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨his,hb'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ss his,(mem_filter.mp (mem_filter.mp hb').1).1⟩
  · have h : Rows (trim (trim E D) Z) R (P.card+d-f) := by
      apply trim_rows rows
      intro i hi
      exact (card_le_card_of_injOn (t:=Z) Prod.snd (fun _ h => (mem_filter.mp h).2)
        ((rows i hi).2.2.mono (fun _ h => (mem_filter.mp h).1))).trans hz
    rw [show P.card+d-f = M.card+d by omega] at h
    exact fun i hi => h i (ss hi)

end Rainbow
