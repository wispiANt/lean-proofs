module

public import Fusible.ExactRankThree

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos Word Ordered Digits Point value)
noncomputable section

private theorem coarse_grid_neighbors {x : ℚ} {k : ℕ} (g : EnxLimit.Grid x (k+1)) :
    EnxLimit.Grid x k ∨
    (EnxLimit.Grid (x-bit (k+1)) k ∧ EnxLimit.Grid (x+bit (k+1)) k) := by
  obtain ⟨j,e⟩ := g
  rcases Int.emod_two_eq_zero_or_one j with even|odd
  · left
    have h : (j:ℚ)=2*((j/2:ℤ):ℚ) := by exact_mod_cast (show j=2*(j/2) by omega)
    exact ⟨j/2,by rw [e,h,pow_succ]; ring⟩
  · right
    have h : (j:ℚ)=2*((j/2:ℤ):ℚ)+1 := by exact_mod_cast (show j=2*(j/2)+1 by omega)
    constructor
    · refine ⟨j/2,?_⟩
      rw [e,h]
      unfold bit
      rw [pow_succ]
      ring
    · refine ⟨j/2+1,?_⟩
      rw [e,h]
      unfold bit
      rw [pow_succ]
      push_cast
      ring

/-- Every grid of exponent n+1 is completely occupied from n/2 onward.
This is independent of the conjecture and of the height induction. -/
theorem half_step_coarse_saturation (n : ℕ) {x : ℚ} (g : EnxLimit.Grid x (n+1))
    (lo : (n:ℚ)/2≤x) : IsFusible x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨j,e⟩ := g
    have hj : (0:ℤ)≤j := by
      exact_mod_cast (show (0:ℚ)≤j by norm_num at lo e; linarith)
    have f := grid_numerator_one j |>.mpr hj
    change IsFusible ((j:ℚ)/2^1) at f
    rwa [e]
  | succ n rec =>
    let z := x-1/2
    have gz : EnxLimit.Grid z (n+1+1) :=
      gSub g (gPow 1 (n+1+1) (by omega))
    have lb : (n:ℚ)/2≤z := by push_cast at lo; unfold z; linarith
    have gb : EnxLimit.Grid ((n:ℚ)/2) (n+1) :=
      gUp (n := 1) ⟨n,by norm_num⟩ (by omega)
    by_cases coarse : EnxLimit.Grid z (n+1)
    · have ff := rec coarse lb
      have occ := IsFusible.fuse _ _ ff ff (by simp)
      convert occ using 1
      unfold z
      ring
    · obtain ⟨ga,gc⟩ := (coarse_grid_neighbors gz).resolve_left coarse
      have strict := lt_of_le_of_ne lb fun eq => coarse (eq ▸ gb)
      have margin := gStep (gUp gb (Nat.le_succ _)) gz strict
      change (n:ℚ)/2+bit (n+1+1)≤z at margin
      have f := rec ga (by linarith)
      have h := rec gc (by linarith [bit_pos (n+1+1)])
      have step : bit (n+1+1)≤1/4 := Theorem6.bit_le (by omega : 2≤n+1+1)
      have legal : |z-bit (n+1+1)-(z+bit (n+1+1))|<1 := by
        rw [abs_lt]
        constructor <;> linarith [bit_pos (n+1+1)]
      have occ := IsFusible.fuse _ _ f h legal
      convert occ using 1
      unfold z
      ring

private theorem tail_bit_close (e : ℚ) (ep : 0<e) (bound : ℕ) :
    ∃ j, bound<j ∧ bit j<e := by
  obtain ⟨j,jp⟩ := exists_pow_lt_of_lt_one ep (by norm_num : (1/2:ℚ)<1)
  rw [one_div_pow] at jp
  exact ⟨j+bound+1,by omega,(Theorem6.bit_le (show j≤j+bound+1 by omega)).trans_lt jp⟩

private theorem word_slack_left_rank {a : ℕ} {r : Word} (wd : Digits (a::r)) {p : ℕ}
    (slack : (a::r).length+p≤a+2) : HasLeftRank p (Point 1 (a::r)) := by
  have f := (Theorem6.level_one_height wd).1.mpr (by omega)
  induction p generalizing r with
  | zero => exact f
  | succ p rec =>
    refine ⟨f,?_⟩
    intro q lo
    obtain ⟨j,hj,near⟩ := tail_bit_close _ (sub_pos.mpr lo) (Theorem6.endBit (a::r))
    have ww : Digits ((a::r)++[j]) := by
      refine ⟨List.pairwise_append.mpr ⟨wd.1,by simp,?_⟩,?_⟩
      · intro i ii t tt
        simp only [List.mem_singleton] at tt
        subst t
        exact (Theorem6.endBit_bound wd.1 i ii).trans_lt hj
      · intro i ii
        rcases List.mem_append.mp ii with old|new
        · exact wd.2 i old
        · simp only [List.mem_singleton] at new
          omega
    have ss : (a::(r++[j])).length+p≤a+2 := by
      simp only [List.length_cons,List.length_append,List.length_nil] at *
      omega
    have val : Point 1 ((a::r)++[j])=Point 1 (a::r)-bit j := by
      unfold Point
      rw [Theorem6.value_append]
      simp [value]
      ring
    change Point 1 (a::(r++[j]))=Point 1 (a::r)-bit j at val
    exact ⟨Point 1 (a::(r++[j])),by linarith,by linarith [bit_pos j],rec ww ss
      ((Theorem6.level_one_height (r := r++[j]) ww).1.mpr (by omega))⟩

private theorem two_every_left_rank (n : ℕ) : HasLeftRank n (2:ℚ) := by
  cases n with
  | zero => exact Band.two_limit'.1
  | succ n =>
    refine ⟨Band.two_limit'.1,?_⟩
    intro q h
    obtain ⟨j,jp,close⟩ := tail_bit_close _ (sub_pos.mpr h) n
    have d : Digits [j] := by
      refine ⟨by simp [Ordered],?_⟩
      intro i ii
      simp only [List.mem_singleton] at ii
      omega
    have v : Point 1 [j]=(2:ℚ)-bit j := by norm_num [Point,value]
    exact ⟨_,by linarith,by linarith [bit_pos j],word_slack_left_rank d (by simp; omega)⟩

/-- A translate by one of a fusible number at least one has every finite
left rank. No hypothesis about canonical heights is needed. -/
theorem add_one_every_left_rank {y : ℚ} (fy : IsFusible y) (one : 1≤y) :
    ∀ n : ℕ, HasLeftRank n (y+1) := by
  suffices aux : ∀ s : {y : ℚ // IsFusible y}, 1≤s.val → ∀ n, HasLeftRank n (s.val+1) by
    exact aux ⟨y,fy⟩ one
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro low n
    rcases low.eq_or_lt with e|above
    · rw [← e,one_add_one_eq_two]
      exact two_every_left_rank n
    cases n with
    | zero => exact add_one s.property
    | succ n =>
      refine ⟨add_one s.property,?_⟩
      intro q hq
      by_cases sc : IsSucc s.val
      · obtain ⟨p,fp,eq⟩ := sc
        have p1 : 1≤p := by
          have l : Limit (1:ℚ) := by simpa using Theorem6.add_one_limit IsFusible.zero
          apply Theorem6.limit_le_pred l fp
          change (1:ℚ)≤p+gapOf p
          linarith
        have pls : p<s.val := by linarith [gapOf_pos p]
        have r : HasLeftRank n (p+1) := rec ⟨p,fp⟩ pls p1 n
        let top := p+gapOf p+1
        have tq : q<top := by unfold top; linarith
        obtain ⟨j,jp,close⟩ := tail_bit_close _ (sub_pos.mpr tq) (hmax p+1)
        let b := Splits.sj p (j-(hmax p+1))
        have fb := (Splits.sj_fus fp (j-(hmax p+1))).1
        have valb : b=p+2*gapOf p-bit (j-1) := by
          unfold b
          rw [Splits.sj_c,show hmax p+(j-(hmax p+1))=j-1 by omega]
        have small : bit (j-1)≤gapOf p := Theorem6.bit_le (by omega)
        have hgap : gapOf p≤1/2 := Theorem6.bit_le (by omega : 1≤hmax p+1)
        have leg : |b-(p+1)|<1 := by rw [abs_lt]; constructor <;> linarith [gapOf_pos p,bit_pos (j-1)]
        have jbit : bit j=bit (j-1)/2 := by
          conv_lhs => rw [show j=(j-1)+1 by omega,Theorem6.bit_succ]
        have sum : (b+(p+1)+1)/2=top-bit j := by
          rw [valb,jbit]
          unfold top
          ring
        have rh := HasLeftRank.fuse (a := b) (i := 0) fb r leg
        rw [Nat.zero_add] at rh
        exact ⟨(b+(p+1)+1)/2,by rw [sum]; linarith,
          by rw [sum]; unfold top; linarith [bit_pos j],rh⟩
      · have rr := Limit.hasLeftRank (show Limit s.val from ⟨s.property,by linarith,sc⟩)
        obtain ⟨p,lo,hi,fp⟩ := rr.2 (max 1 (q-1)) (max_lt above (by linarith))
        have p1 := (le_max_left 1 (q-1)).trans_lt lo
        have ql := (le_max_right 1 (q-1)).trans_lt lo
        exact ⟨p+1,by linarith,by linarith,rec ⟨p,fp⟩ hi p1.le n⟩

/-- Coarse-grid promotion bounds the numerical size of every finite-rank
candidate at a fixed grid exponent. -/
theorem finite_left_rank_coarse_bound {q : ℚ} {k n : ℕ} (g : EnxLimit.Grid q (k+1))
    (q2 : 2≤q) (finite : ¬HasLeftRank n q) : q<(k:ℚ)/2+1 := by
  by_contra! large
  have fg := half_step_coarse_saturation k (gSub g (gOne (k+1))) (by linarith)
  have rank := add_one_every_left_rank fg (show 1≤q-1 by linarith) n
  exact finite (by simpa using rank)

/-- The proved 11-grid saturation already removes every grid exponent
through eleven from the finite-rank failure search after the first band. -/
theorem finite_rank_failure_not_on_eleven_grid {q : ℚ} {n : ℕ} (fq : IsFusible q)
    (failure : ¬Good q) (finite : ¬HasLeftRank n q) : ¬EnxLimit.Grid q 11 := by
  intro grid
  have qlo : (3073/1024:ℚ)≤q := by
    by_contra! small
    exact failure (good_first_band ⟨q,fq⟩ small)
  have qf := coarse_above_two_succ (a := q-1) (by linarith) (gSub grid (gOne 11))
  have rank := add_one_every_left_rank qf (show 1≤q-1 by linarith) n
  exact finite (by simpa using rank)

/-- If a reflected coarse split has an even floor of rank at least its
height surplus plus one, no additional infinite-rank height bound is
needed at the opposite cell. Smaller Good supplies its endpoint rank. -/
theorem reflected_floor_surplus_budget {P A B : ℚ} {d p : ℕ}
    (ih : IH P) (split : Split P A (B+bit d)) (B1 : 1≤B)
    (fB : IsFusible B) (gB : EnxLimit.Grid B d) (dB : d≤hmax B)
    (A_rank : HasLeftRank (hmax A-d+1) A) (no : ¬HasLeftRank (p+1) P) :
    (hmax A-d)+(hmax B-d)+2≤p := by
  have bheight : d+(hmax B-d)≤hmax B := by omega
  have rB := right_grid_endpoint_left_rank ih B1 fB gB
    (split.operand (Or.inr rfl)).2.le split.right bheight
  have both := split.value ▸ A_rank.fuse rB split.valid
  by_contra! over
  exact no (rank_weaken (show p+1≤(hmax A-d+1)+(hmax B-d+1) by omega) both)

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.half_step_coarse_saturation
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.add_one_every_left_rank
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.finite_left_rank_coarse_bound
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.reflected_floor_surplus_budget
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.finite_rank_failure_not_on_eleven_grid
