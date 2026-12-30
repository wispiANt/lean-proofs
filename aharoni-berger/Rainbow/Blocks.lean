module
public import Rainbow.Shrink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Rainbow
open Classical Finset Real
variable {I X Y : Type}

noncomputable def limitSize (μ : ℝ) (t : ℕ) := 1300*μ*log (2*t)^2

theorem log_lower {t : ℕ} (ht : 1 ≤ t) : 1/2 ≤ log (2*t) := by
  have h : (1:ℝ) ≤ t := by exact_mod_cast ht
  linarith [log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ 2*(t:ℝ) by linarith),log_two_gt_d9]

theorem mono_size {μ : ℝ} (hu : 1 ≤ μ) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    limitSize μ s ≤ limitSize μ t := by
  have h : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hs' : (s:ℝ) ≤ t := by exact_mod_cast hst
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ 1300*μ)
  exact pow_le_pow_left₀ (by linarith [log_lower hs])
    (log_le_log (by linarith) (by linarith)) _

theorem saving {μ : ℝ} {s t f : ℕ} (hu : 1 ≤ μ) (hs : 1 ≤ s) (eq : s+f=t)
    (big : (t:ℝ) ≤ 16*μ*f) :
    limitSize μ s + 21*log (2*t) ≤ limitSize μ t := by
  have sp : 0 < (s:ℝ) := by exact_mod_cast hs
  have tp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have mp : 0 < μ := by linarith
  have h := log_le_sub_one_of_pos (show 0 < (2*(s:ℝ))/(2*t) by positivity)
  rw [log_div (by positivity) (by positivity),mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  have a : 1 - log (2*t)+log (2*s) ≤ (s:ℝ)/t := by linarith
  rw [le_div_iff₀ tp] at a
  have eq' : (s:ℝ)+f=t := by exact_mod_cast eq
  have b : 1 ≤ 16*μ*(log (2*t)-log (2*s)) := by
    apply le_of_mul_le_mul_right _ tp
    linarith [congrArg (fun z => μ*z) eq', mul_le_mul_of_nonneg_left a mp.le]
  have c := log_lower hs
  have e := log_lower (show 1 ≤ t by omega)
  unfold limitSize
  linarith [mul_le_mul_of_nonneg_right b (show 0 ≤ log (2*t)+log (2*s) by linarith)]

theorem block_bound [Fintype X] [Fintype Y] (μ : ℝ) (hu : 1 ≤ μ) (t : ℕ) :
    ∀ (E : Board I X Y) (R : Finset I) (P : Finset X) (d : ℕ), P.card = t →
      R.card = P.card+1 → 1 ≤ d → Bounded E R μ → Rows E R (P.card+d) →
      Closed E R P → (d:ℝ) ≤ limitSize μ t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro E R P d ct hc hd hb hr cl
    subst t
    have dt := (linear d).2 E R P hc hr cl
    have tp : 1 ≤ P.card := by omega
    have pos : (0:ℝ) < P.card := by exact_mod_cast tp
    by_cases doneBound : (d:ℝ) ≤ limitSize μ P.card
    · exact doneBound
    have minimality : ∀ g, Stage E R P ∅ g → g ≤ 0 := by
      intro g sg
      by_contra! h
      have he : trim E ∅ = E := by funext i; simp [trim]
      obtain ⟨E',S,M,eq,cs,b,r,c⟩ := stage_output sg hb (d:=d) (by rw [he];exact hr)
      have le := ih M.card (by omega) E' S M d rfl cs hd b r c
      have dp := (linear d).2 E' S M cs r c
      -- The inductive conclusion already gives the desired bound in this case.
      exact doneBound (le.trans (mono_size hu (by omega) (by omega)))
    let L := ⌈18*log (2*P.card)⌉₊
    have lg := log_lower tp
    have lower : 18*log (2*P.card) ≤ L := Nat.le_ceil _
    have upper : (L:ℝ) ≤ 21*log (2*P.card) := by
      have h : (L:ℝ) < 18*log (2*P.card)+1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have lp : 1 ≤ L := by exact_mod_cast (show (1:ℝ) ≤ L by linarith)
    by_cases low : d ≤ 2*L
    · have h : (d:ℝ) ≤ 2*L := by exact_mod_cast low
      unfold limitSize
      nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (log (2*P.card)))]
    have ex : ∀ i, ∃ F : Finset Y, i ∈ R → F ⊆ (E i).image Prod.snd ∧ F.card = P.card+d := by
      intro i
      by_cases hi : i ∈ R
      · obtain ⟨f,hf,cf⟩ := exists_subset_card_eq
          ((hr i hi).1.trans_eq (card_image_iff.mpr (hr i hi).2.2).symm)
        exact ⟨f,fun _ => ⟨hf,cf⟩⟩
      · exact ⟨∅,fun h => False.elim (hi h)⟩
    choose F hf using ex
    have sf := fun i hi => (hf i hi).1
    have cf := fun i hi => (hf i hi).2
    obtain ⟨D,f,st,bigloss,big⟩ := can_shrink minimality hc cl hd dt hu hb hr sf cf
      (by linarith) lp (by omega)
    have rows := tracked_rows F (by omega : L ≤ d) hr sf cf D bigloss
    obtain ⟨E',S,M,eq,cs,b,r,c⟩ := stage_output st hb rows
    have fp : 0 < f := by
      by_contra! h
      rw [show f=0 by omega,Nat.cast_zero,mul_zero] at big
      linarith
    have le := ih M.card (by omega) E' S M (d-L) rfl cs (by omega) b r c
    have dp := (linear (d-L)).2 E' S M cs r c
    rw [Nat.cast_sub (by omega : L ≤ d)] at le
    linarith [saving hu (by omega : 1 ≤ M.card) eq big]

theorem bounded_square_log [Fintype X] [Fintype Y] (E : Board I X Y) (R : Finset I)
    (m : ℕ) (μ : ℝ) (hu : 1 ≤ μ) (hb : Bounded E R μ) (hr : Rows E R m)
    (hm : (R.card:ℝ) + limitSize μ R.card ≤ (m:ℝ)) : Full E R := by
  obtain ⟨s,hs⟩ := maximum_exists E R
  obtain ⟨T,ht,eq⟩ := hs.1
  have le := size_le ht
  by_cases lt : s < R.card
  · have pos : 0 < μ := by linarith
    have ml : R.card ≤ m := by
      have h : 0 ≤ limitSize μ R.card := by unfold limitSize; positivity
      exact_mod_cast (show (R.card:ℝ) ≤ m by linarith)
    obtain ⟨S,sub,P,hp,cs,cl⟩ := component hs lt
    have rows : Rows E S (P.card+(m-s)) := by
      rw [show P.card+(m-s)=m by omega]
      exact fun i hi => hr i (sub hi)
    have b : Bounded E S μ := fun a =>
      le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))) (hb a)
    have c : S.card = P.card+1 := by omega
    have span := (linear (m-s)).2 E S P c rows cl
    have h := block_bound μ hu s E S P (m-s) hp c (by omega) b rows cl
    have b' := h.trans (mono_size hu (by omega) lt.le)
    rw [Nat.cast_sub (by omega : s ≤ m)] at b'
    have l : (s:ℝ) < R.card := by exact_mod_cast lt
    linarith
  exact ⟨T,ht,by omega⟩

end Rainbow
