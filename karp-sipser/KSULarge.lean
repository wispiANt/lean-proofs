module
public import KSUThin
public import KSUBoost
public import KSUSwitch
public import KSUstatement
@[expose] public section
namespace Pin
open Finset KS KSRandom KSLocal KSApprox KSAttachment KSScalar KSAssembly Filter Topology
noncomputable section
variable {n K : ℕ} {p c q ε η δ z : ℝ}

def extent (E : Net (Fin n)) : ℝ := (D E ∩ live (core E)).card
def restricted (A B : Finset (Fin n)) (s : Board n) : ℝ :=
  let L := live (core (U.net s))
  (min (D (graph A B s) ∩ L).card (Y (graph A B s) ∩ L).card : ℕ)

theorem restricted_small (hc : 0 < c) (hne : c ≠ Real.exp 1) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∃ A B : Finset (Fin n),
      A.card ≤ 2*K ∧ B.card ≤ 2*K ∧ avg (c/n) (restricted A B) ≤ ε*n := by
  have hd : 0 < ε/5 := by positivity
  obtain ⟨K,hK⟩ := thin_mask hc hne hd hd
  obtain ⟨k,t,h⟩ := U.many_good hc hd hd
  let w := (4*K*volume k (2*t+1) : ℕ)
  refine ⟨K,?_⟩
  filter_upwards [valid hc.le,hK,h,(tendsto_rate w).eventually (gt_mem_nhds hd)] with n hn g h1 sm
  obtain ⟨A,B,a,b,h2⟩ := g
  let P := fun s : Board n => ¬ Many c (ε/5) k t n (U.net s)
  let Q := fun s : Board n => (alpha c + ε/5)*n <
    min ((D (graph A B s)).card:ℝ) (Y (graph A B s)).card
  have bd (s : Board n) :
      restricted A B s ≤ 3*(ε/5)*n + ind (P s ∨ Q s)*n := by
    by_cases bad : P s ∨ Q s
    · rw [ind_yes bad,one_mul]
      apply le_add_of_nonneg_of_le (by positivity)
      unfold restricted
      dsimp only
      exact Nat.cast_le.mpr ((min_le_left _ _).trans ((card_le_univ _).trans (Fintype.card_fin n).le))
    rw [ind_no bad,zero_mul,add_zero]
    have l := not_not.mp (not_or.mp bad).1
    have r := le_of_not_gt (not_or.mp bad).2
    have g' : restricted A B s + (good (U.net s) k t).card ≤
        min ((D (graph A B s)).card:ℝ) (Y (graph A B s)).card + w := by
      unfold restricted graph w
      dsimp only
      exact_mod_cast boost_small A B a b s k t
    unfold Many at l
    linarith [(div_lt_iff₀ hn.1).mp sm]
  refine ⟨A,B,a,b,(avg_mono hn.2.1 hn.2.2.le bd).trans ?_⟩
  rw [avg_add,avg_const,avg_mul_right,avg_ind]
  have r := (U.union hn.2.1 hn.2.2.le P Q).trans (add_le_add h1 h2)
  linarith [mul_le_mul_of_nonneg_right r hn.1.le]

theorem square_small (hc : 0 < c) (hne : c ≠ Real.exp 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, avg (c/n) (fun s : Board n => extent (U.net s)^2) ≤ ε*n^2 := by
  have hd : 0 < ε/6 := by positivity
  obtain ⟨K,k⟩ := restricted_small hc hne hd
  filter_upwards [valid hc.le,k,switch hc (show 0 < 4*(K:ℝ)+1 by positivity) hd,
    (tendsto_rate 1).eventually (gt_mem_nhds hd)] with n hn u h v
  obtain ⟨A,B,a,b,r⟩ := u
  have g := h (gap A B) (fun s => ⟨(gap_bounds A B a b s).1,
    (gap_bounds A B a b s).2.trans (by linarith)⟩)
  refine (avg_mono hn.2.1 hn.2.2.le (fun s => boost A B a b s)).trans ?_
  rw [avg_add,avg_add,avg_const,avg_mul]
  apply le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left r (by positivity))) g)
  linarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ hn.1).mp v) hn.1]

theorem large (hc : 0 < c) (hne : c ≠ Real.exp 1) (he : 0 < ε) :
    U.Typical c (fun n E => extent E ≤ ε*n) := by
  intro z hz
  filter_upwards [valid hc.le,square_small hc hne (show 0 < z*ε^2 by positivity)] with n hn u
  have a : 0 < (ε*n)^2 := pow_pos (mul_pos he hn.1) _
  apply le_of_mul_le_mul_right _ a
  rw [← avg_ind,← avg_mul_right]
  refine (avg_mono hn.2.1 hn.2.2.le ?_).trans (u.trans (le_of_eq (by ring)))
  intro s
  by_cases h : extent (U.net s) ≤ ε*n
  · rw [ind_no (not_not.mpr h),zero_mul]; positivity
  rw [ind_yes h,one_mul]
  exact pow_le_pow_left₀ (by positivity) (le_of_not_ge h) _

theorem exact_law (hc : 0 < c) (hne : c ≠ Real.exp 1) (rob : U.Robust c) :
    U.Typical c Exact := by
  intro z hz
  obtain ⟨ε,he,h⟩ := U.small_or_exact hc hne rob (half_pos hz)
  filter_upwards [valid hc.le,h,large hc hne he _ (half_pos hz)] with n hn hs hl
  refine (mass_mono hn.2.1 hn.2.2.le ?_).trans
    ((U.union hn.2.1 hn.2.2.le _ _).trans ((add_le_add hs hl).trans (by linarith)))
  intro s bad
  obtain ⟨S,w,sub,d⟩ := KSDouble.failure_witness (U.sym s) bad
  by_cases h : extent (U.net s) ≤ ε*n
  · exact .inl ⟨S,w,d,(Nat.cast_le.mpr (card_le_card (subset_inter sub w.active))).trans h⟩
  exact .inr h

#print axioms large
#print axioms exact_law
end
end Pin
