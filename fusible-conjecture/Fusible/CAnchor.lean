module
public import Fusible.COrbit
public import Fusible.UpperBands

@[expose] public section
namespace FusibleNumber.TheoremC.Anchor
open GapA2 Cell Splits UpperChain UpperWire EnxLimit
noncomputable section

def lastFrame (F r : ℚ) : ℕ → ℚ
  | 0 => F
  | i+1 => base (orbit i r)

/-- A chain ending above 1 is a prefix of the actual orbit, not a
continuation beyond its terminal. -/
theorem prefixInfo {u F r Y t : ℚ} {i : ℕ} (hc : Chain F r i Y t) (ih : IH u)
    (hF : IsFusible F) (hr : IsFusible r) (lt : r<u) (Y1 : 1 ≤ Y) :
    Y ≤ F ∧ i ≤ depth r ∧ orbit i r = t ∧ lastFrame F r i = Y := by
  induction hc with
  | nil => exact ⟨le_rfl,Nat.zero_le _,rfl,rfl⟩
  | @cons F r G v Y t j st _ rec =>
    obtain ⟨hG,hv,_,vl,_,_,GF⟩ := st.out ih hF hr lt
    obtain ⟨YG,jd,eo,ef⟩ := rec hG hv (vl.trans lt) Y1
    have h2 : 2 ≤ r := by linarith [st.2.1.2.1]
    have bs := base_spec (by linarith : 1 ≤ r)
    have eG : base r = G := le_antisymm (st.2.1.2.2 _ bs.1 bs.2.1) (bs.2.2 _ hG st.2.1.2.1)
    obtain ⟨p,iv,ev⟩ := st.2.2
    have eq : T r = v := (T_eq iv).trans ev.symm
    have hd := depth_step h2 (eq ▸ (smaller_orbit ih _ hv (vl.trans lt)).1)
    rw [eq] at hd
    refine ⟨YG.trans GF.le,by omega,by simpa [orbit,eq] using eo,?_⟩
    cases j with
    | zero => exact eG.trans ef
    | succ j => simpa only [lastFrame,orbit,eq] using ef

/-- `x-2^-K` is a non-successor precisely on the side needed by failed CondC.
Two consecutive grid exponents determine any possible predecessor's height. -/
theorem anchorLimit {x : ℚ} (hx : IsFusible x) (xp : 0<x) (ns : ¬ IsSucc x) {n : ℕ} (hn : 1 ≤ n)
    (nc : ¬ RunWords.CondC x n) :
    IsFusible (x-1/2^(hmax x+n)) ∧ ¬ IsSucc (x-1/2^(hmax x+n)) := by
  let k := hmax x+n
  have xg : Grid x (k-1) := gridF hx (by dsimp [k]; omega)
  have gk : Grid x k := gridF hx (by dsimp [k]; omega)
  refine ⟨limit_sub_grid hx xp ns gk,?_⟩
  rintro ⟨p,hp,ep⟩
  change x-1/2^k = p+gapOf p at ep
  have gY := gSub gk (gPow k k le_rfl)
  have hpk : hmax p+1 = k := by
    rcases lt_trichotomy (hmax p+1) k with small|eq|big
    · have gp : Grid (p+gapOf p) (k-1) := gAdd (gridF hp (by omega)) (gPow _ _ (by omega : hmax p+1 ≤ k-1))
      rw [← ep] at gp
      have gh := gSub xg gp
      rw [show x-(x-1/2^k) = 1/2^k by ring] at gh
      have e : k = (k-1)+1 := by omega
      exact False.elim (not_grid_half (k-1) (by convert gh using 1; rw [← e]))
    · exact eq
    · have gy := gUp gY (show k ≤ hmax p by omega)
      rw [ep] at gy
      have gh := gSub gy (gridF hp le_rfl)
      rw [add_sub_cancel_left] at gh
      exact False.elim (not_grid_half _ gh)
  have gap : gapOf p = 1/2^k := by rw [gapOf,hpk]
  have eq : x-2/2^k = p := by rw [gap] at ep; linear_combination ep
  exact nc (show IsFusible (x-2/2^k) ∧ hmax (x-2/2^k)+1=k by rw [eq]; exact ⟨hp,hpk⟩)

/-- Any frame strictly between the anchor and x has its whole lower edge
at or above the anchor. No ordinate or global base cutoff is assumed. -/
private theorem barrier {F x : ℚ} {k : ℕ} (hx : Grid x k) (hF : IsFusible F)
    (lo : x-1/2^k < F) (hi : F<x) : x-1/2^k ≤ F-2*gapOf F := by
  have hk : k ≤ hmax F := by
    by_contra! bad
    have := gStep (gridF hF bad.le) hx hi
    linarith
  have gy := gUp (gSub hx (gPow k k le_rfl)) hk
  have := gStep gy (gridF hF le_rfl) lo
  rw [two_gap]; linarith

private theorem visit {x : ℚ} {k : ℕ} (gx : Grid x k) (yp : 0 < x-1/2^k) :
    ∀ F : {z : ℚ // IsFusible z}, x-1/2^k ≤ F.val → F.val < x → ∀ v, InW F.val v →
      ∃ j t, Chain F.val v j (x-1/2^k) t := by
  intro F
  induction F using wellFounded_lt.induction with
  | h F rec =>
    intro lo hi v win
    rcases lo.eq_or_lt with eq|sl
    · exact ⟨0,v,eq ▸ Chain.nil _ _⟩
    obtain ⟨G,w,st⟩ := step_exists F.property (by linarith) win
    obtain ⟨glo,ghi,_,_⟩ := cell_setup F.property win st.2.1
    obtain ⟨hG,ww⟩ := step_next st
    have lt : G<F.val := by linarith [gapOf_pos G]
    obtain ⟨j,t,c⟩ := rec ⟨G,hG⟩ lt ((barrier gx F.property sl hi).trans glo) (lt.trans hi) w ww
    exact ⟨j+1,t,Chain.cons st c⟩

/-- Start at a non-successor: the first step loses at least one extra head.
The suffix can lose more, never fewer. -/
theorem reach {x r : ℚ} {k : ℕ} (hx : IsFusible x) (ns : ¬ IsSucc x) (gx : Grid x k)
    (hY : IsFusible (x-1/2^k)) (yp : 0 < x-1/2^k) (lo : x+1-1/2^k ≤ r) (hw : InW x r) :
    ∃ j t A, Chain x r j (x-1/2^k) t ∧ 1 ≤ j ∧ 1 ≤ A ∧ CS x r (x-1/2^k) t j A := by
  have pp : (0:ℚ) < 1/2^k := by positivity
  obtain ⟨G,w,st⟩ := step_exists hx (by linarith) hw
  have yg := st.2.1.2.2 _ hY (show x-1/2^k ≤ r-1 by linarith)
  have lt : G<x := by linarith [(cell_setup hx hw st.2.1).2.1, gapOf_pos G]
  obtain ⟨hf,ww⟩ := step_next st
  obtain ⟨j,t,c⟩ := visit gx yp ⟨G,hf⟩ yg lt w ww
  obtain ⟨A,hA,cs⟩ := step_CS_limit st hx ns
  obtain ⟨B,cs'⟩ := chain_CS c hf
  exact ⟨j+1,t,A+B,Chain.cons st c,by omega,by omega,by simpa [Nat.add_comm 1 j] using cs.comp cs'⟩

/-- One-bit restored deficit at the visited limit: absolute count proof. -/
theorem word {x r Y t b : ℚ} {i A : ℕ} (cs : CS x r Y t i A) (hi : 1 ≤ i) (hA : 1 ≤ A)
    (hB : 0 < Y+1-b) {β : ℤ} (eq : Y+1-b+(2:ℚ)^β = x+1-r) : Pw (Edef Y b) (Edef Y t) := by
  intro τ hτ
  rw [RunLow32.cnt_edef] at hτ
  rw [RunLow32.cnt_edef,RunLow32.cnt_edef]
  rw [show τ-1-((hmax Y:ℤ)+1) = τ-((hmax Y:ℤ)+1)-1 by ring]
  generalize τ-((hmax Y:ℤ)+1) = σ at hτ ⊢
  have h1 := cs σ
  have h2 := cnt_le_add (x+1-r) (σ-i) (i-1)
  rw [show σ-(i:ℤ)+((i-1:ℕ):ℤ) = σ-1 by omega] at h2
  have h3 := RunWords.cnt_add_bit_le hB β (σ-1)
  rw [eq] at h3
  omega

end
end FusibleNumber.TheoremC.Anchor
