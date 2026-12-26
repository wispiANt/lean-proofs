module
public import CrossMany.LogAtom
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal Real
namespace CrossMany

def Calibrated {m : ℕ} (S₀ : PointSet m) (a : ℕ) (w β l e : ℝ) (D : PointSet m → ℤ) : Prop :=
  ∀ x ⊆ S₀, ∃ u : ℕ, (u:ℤ)-a = D x ∧ ∀ j : ℕ, min a u < j → j ≤ max a u →
    x.card ≤ j ∧
    (1-e)*Atom.model a S₀.card j x.card β l ≤ Atom.cell m S₀.card j x.card w (S w m a) ∧
    Atom.cell m S₀.card j x.card w (S w m a) ≤ (1+e)*Atom.model a S₀.card j x.card β l

theorem odds_log {q s : ℝ} (hq : 0 < q ∧ q < 1) (hs : 0 < s ∧ s < 1) :
    log (odds q) + log (1-rate q s) - log (rate q s) = -log s := by
  have w := odds_pos hq
  have p := hs.1
  obtain ⟨v,u⟩ := rate_range hq hs
  have f : 0 < 1-rate q s := by linarith [hq.1]
  have eq : odds q*(1-rate q s)*s = rate q s := by
    rw [rate_odds hq p.le]
    field_simp
    ring
  have g := congrArg log eq
  rw [log_mul (mul_pos w f).ne' p.ne',log_mul w.ne' f.ne'] at g
  linarith

namespace Deep
variable {r n t k : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ ε s : ℝ}
    {a : Fin r → ℕ} (h : Deep r ε p θ t n G a s)
local notation "K" => (H r ε:ℝ)
local notation "M" => ((n+1:ℕ):ℝ)
local notation "w" => oddsVec p
local notation "ℓ" => H r ε ^ 3
local notation "N" => H r ε ^ 18
local notation "D" => heights p θ ε a G k
include h
theorem shift_size : (r:ℝ)*K^3 ≤ K^18 := by
  have v := (cutoff_gaps h.rows h.valid h.root h.eps h.drift_le).1
  linarith [mul_le_mul_of_nonneg_right v (pow_pos h.pos 3).le,h.pow (by decide : 4 ≤ 18)]

theorem calibrated (hk : k ≤ N) (i : Fin r) :
    Calibrated (suffix (n+1) k) (a i) (w i) (rate (p i) s) (-log s) (1/K^10) (D i) := by
  intro x sub
  have k0 := h.pos
  have m0 : 0 < M := by positivity
  have km := (h.prefix_lt hk).le
  have bk := (card_le_card sub).trans_eq (card_suffix km)
  by_cases hi : ActiveRow (H r ε) (n+1) (a i)
  case neg =>
    exact ⟨a i,by simp [heights,hi],fun j hj h' => by omega⟩
  have room := h.room hk i hi
  obtain ⟨lo,up⟩ := heights_range (p := p) (θ := θ) (ε := ε) (a := a) (G := G) (k := k) i x
  let u := (D i x + (a i:ℤ)).toNat
  have e : (u:ℤ)-a i = D i x := by unfold u; omega
  refine ⟨u,e,fun j hj ju => ?_⟩
  have bj : x.card ≤ j := by omega
  rw [card_suffix km]
  have kl : (k:ℝ) ≤ K^18 := by exact_mod_cast hk
  have jk : |(j:ℝ)-a i| ≤ K^18 := by
    have z : (a i:ℝ) ≤ j+r*K^3 := by exact_mod_cast (show a i ≤ j+r*ℓ by omega)
    have y : (j:ℝ) ≤ a i+K^3 := by exact_mod_cast (show j ≤ a i+ℓ by omega)
    rw [abs_le]
    constructor <;> linarith [h.shift_size,h.pow (by decide : 3 ≤ 18)]
  have v := h.space i
  rw [le_sub_comm,div_le_iff₀ m0,sub_mul,one_mul,div_mul_eq_mul_div,one_mul] at v
  have y : 2*K^18 ≤ M/K := by
    rw [le_div_iff₀ k0]
    linarith [h.huge (by decide : 19 ≤ 99),pow_pos k0 19]
  have jm : j-x.card ≤ n+1-k := by
    have q : (j:ℝ)+k ≤ M := by linarith [(abs_le.mp jk).2]
    have : j+k ≤ n+1 := by exact_mod_cast q
    omega
  have bp := h.beta_pos i
  have sp := h.param.pos
  have lp : 0 < -log s := (by positivity : 0 < 1/(2*K)).trans_le h.log_gap
  have b := h.beta_range i hi
  have b1 : rate (p i) s < 1 := by linarith [b.2,show 0 < 1/(2*K) by positivity]
  refine ⟨bj,Atom.comparison h.big m0 (h.cap_lt_dim i).le km bk bj jm (odds_pos (h.valid i))
    (S_pos (odds_pos (h.valid i)) _ _) lp bp b1 (odds_log (h.valid i) ⟨sp,h.s1⟩)
    ?_ ?_ ?_ jk kl ?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left b.1 m0.le)
    rw [mul_one_div,le_div_iff₀ (by positivity)]
    linarith [h.huge (by decide : 90 ≤ 99),pow_pos k0 90]
  · apply le_trans _ (mul_le_mul_of_nonneg_left b.2 m0.le)
    rw [mul_one_div,le_div_iff₀ (by positivity)]
    linarith [h.huge (by decide : 51 ≤ 99),pow_pos k0 51]
  · obtain ⟨v,u⟩ := abs_le.mp (h.close i).1
    rw [neg_div'] at v
    have q := mul_le_mul_of_nonneg_right v m0.le
    have g := mul_le_mul_of_nonneg_right u m0.le
    rw [sub_mul,div_mul_cancel₀ _ m0.ne',div_mul_cancel₀ _ m0.ne'] at q g
    rw [abs_le]
    constructor <;> linarith [h.pow (by decide : 9 ≤ 18)]
  rw [neg_neg,exp_log sp]
  apply (h.atom_close i hi).trans
  rw [div_le_div_iff₀ m0 (by positivity)]
  linarith [h.huge (by decide : 67 ≤ 99),pow_pos k0 67]
end Deep
end CrossMany
