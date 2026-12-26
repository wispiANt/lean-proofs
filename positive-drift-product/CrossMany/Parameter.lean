module
public import CrossMany.Working
public import CrossMany.Backward
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal Real
namespace CrossMany
variable {r n t : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ ε s : ℝ}
    {a : Fin r → ℕ}

theorem below_root (hr : 2 ≤ r) (hp : Valid p) (hd : 0 < drift p)
    (hx : Root p θ) (hs : 0 < s) (le : s ≤ θ) : s ≤ ∏ i, (p i+(1-p i)*s) := by
  by_contra! bad
  let f := fun x => x - ∏ i, (p i+(1-p i)*x)
  have c : ContinuousOn f (Set.Icc 0 s) := by unfold f; fun_prop
  have g0 : f 0 < 0 := by simpa [f] using prod_pos (s := univ) (f := p) (fun i _ => (hp i).1)
  obtain ⟨z,⟨u,v⟩,e⟩ := intermediate_value_Ioo hs.le c ⟨g0,sub_pos.mpr bad⟩
  have hz : Root p z := ⟨u,v.trans (le.trans_lt hx.2.1),(sub_eq_zero.mp e).symm⟩
  exact v.not_ge (le.trans_eq ((root_unique hr hp hd).unique hx hz))

local notation "K" => (H r ε:ℝ)
local notation "M" => ((n+1:ℕ):ℝ)
local notation "w" => oddsVec p
local notation "u₀" => fun i => back (p i) (n+1) (a i)

structure Parameter (p : Fin r → ℝ) (θ ε : ℝ) (m : ℕ) (a : Fin r → ℕ) (s : ℝ) : Prop where
  pos : 0 < s
  root : s ≤ θ
  gap : 1/(2*(H r ε:ℝ)) ≤ 1-s
  lower : ∀ i, min θ (back (p i) m (a i)) ≤ s
  upper : ∀ i, s ≤ (1+2*(H r ε:ℝ)^7/m)*back (p i) m (a i+1)

namespace Large
variable (h : Large r ε p θ t n G a)
include h

theorem back_transfer (i j : Fin r) :
    (u₀) i ≤ (1+2*K^7/M)*back (p j) (n+1) (a j+1) := by
  have k0 := h.pos
  dsimp only
  have f := back_nn (h.valid j) (n+1) (a j+1)
  have g : 1 ≤ 1+2*K^7/M := by simp; positivity
  by_cases ai : a i = 0
  · simp only [ai,back_zero]; exact mul_nonneg (by positivity) f
  have ab : 1 ≤ a i := by omega
  by_cases e : i = j
  · subst j
    apply le_trans _ (le_mul_of_one_le_left f g)
    rw [back_inv (h.valid i) ab,back_inv (h.valid i) (show 1 ≤ a i+1 by omega)]
    exact inv_anti₀ (ratio_pos (h.valid i) _ _)
      (ratio_anti (h.valid i) ab (by omega) (h.cap_lt_dim i))
  have y := (h.obs.transfer h.rows h.valid a h.caps.budget e ab).trans
    (h.obs.close h.rows h.valid h.root h.eps h.drift_le h.caps h.dim).1
  have hw : 0 < w j := odds_pos (h.valid j)
  rw [back_eq (h.valid i) ab,back_eq (h.valid j) (show 1 ≤ a j+1 by omega),
    Nat.add_sub_cancel,← mul_div_assoc,le_div_iff₀ (S_pos (odds_pos (h.valid j)) _ _)]
  unfold factor at y
  rw [← mul_div_assoc,div_le_iff₀ (S_pos hw _ _)] at y
  exact y

theorem parameter (hm : H r ε^26 ≤ n+1) : ∃ s, Parameter p θ ε (n+1) a s := by
  have k0 := h.pos
  obtain ⟨i,f,_⟩ := h.active hm
  have ai : 1 ≤ a i := by
    unfold ActiveRow at f
    by_contra! g
    rw [show a i = 0 by omega,Nat.cast_zero,zero_div] at f
    exact f.not_ge (by positivity)
  obtain ⟨j,_,hj⟩ := exists_max_image univ (u₀) ⟨i,mem_univ _⟩
  refine ⟨min θ ((u₀) j),lt_min h.root.1
    ((back_pos (h.valid i) ai).trans_le (hj i (mem_univ _))),min_le_left _ _,?_,
    fun l => min_le_min le_rfl (hj l (mem_univ _)),
    fun l => (min_le_right _ _).trans (h.back_transfer j l)⟩
  apply le_trans _ (sub_le_sub_left (min_le_right _ _) _)
  dsimp only
  rw [back,sub_sub_cancel,div_le_div_iff₀ (by positivity) (S_pos (odds_pos (h.valid j)) _ _),
    one_mul,mul_comm _ (2*K)]
  exact h.exhaust.2 j

theorem moment_prod (q : Parameter p θ ε (n+1) a s) :
    ∏ i, (1+rate (p i) s*(exp (-log s)-1)) ≤ exp (-log s) := by
  rw [exp_neg,exp_log q.pos]
  have pos (i) : 0 < p i+(1-p i)*s := add_pos (h.valid i).1
    (mul_pos (sub_pos.mpr (h.valid i).2) q.pos)
  have e (i) : 1+rate (p i) s*(s⁻¹-1) = (p i+(1-p i)*s)⁻¹ := by
    have := pos i
    have := q.pos
    unfold rate
    field_simp
    ring
  simp_rw [e]
  rw [prod_inv_distrib]
  exact inv_anti₀ q.pos (below_root h.rows h.valid (h.eps.trans_le h.drift_le) h.root q.pos q.root)
end Large
end CrossMany
