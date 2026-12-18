module

public import FW.Rectangle

@[expose] public section

/-! From a checked tree to the entire ordered normalized domain. -/
namespace FW.Cells
noncomputable section

def pairLimit (n : ℕ) := if n = 28 then 2*S else pair n n

def minimumMass (n : ℕ) := p^(n-1)/S^(n-2)

structure Domain (n : ℕ) (B b : Exp) (r : Start) (tree : Tree) : Prop where
  ex : Exponents B b
  singleton : val (w n 0)^b.real + 2*val (up (pairLimit n) 2)^b.real < 3*(P^2)^b.real
  high : 1/(P^2)^b.real ≤ val (xmax r)
  low : n ≠ 28 → val (zmin n r) ≤ val (minimumMass n)^b.real/(P^2)^b.real
  valid : visit n B b S (xmax r) (zmin n r) S tree = true

variable {n : ℕ} {B b : Exp} {r : Start} {tree : Tree}

theorem domain (hc : check n B b r tree = true) : Domain n B b r tree := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,hb⟩,hb'⟩,hB⟩,he⟩,_⟩,hs⟩,ht⟩,hm⟩,hv⟩,hh⟩,hg⟩,hz⟩,_⟩,_⟩,hc⟩ := hc
  have hbd := hb.trans hb'
  have hBd : 0 < B.b := by omega
  have hpos := P_pos
  have hlo : val r.lo ≤ (P^2)^b.real := lower_power hbd hm m_bracket.1
  have hhi : (P^2)^b.real ≤ val (r.hi+1) := upper_power hbd hh (sq_nonneg _) m_bracket.2
  have hl : 0 < r.lo := by omega
  refine ⟨⟨hb,hbd,hBd,?_,?_⟩,?_,?_,?_,hc⟩
  · exact (div_le_one (by exact_mod_cast hBd : (0:ℝ) < B.b)).mpr (by exact_mod_cast hB.le)
  · unfold ratio
    rw [one_le_div (by positivity)]
    exact_mod_cast (show B.b*b.a ≤ B.a*b.b by rw [Nat.mul_comm B.b];exact he)
  · have hs' := upper_power hbd hs (val_nn _) le_rfl
    have ht' : val (up (pairLimit n) 2)^b.real ≤ val (r.t+1) :=
      upper_power hbd ht (val_nn _) le_rfl
    have hlt : val (r.s+1) + 2*val (r.t+1) < 3*val r.lo := by
      unfold val
      rw [← mul_div_assoc, ← add_div, ← mul_div_assoc]
      exact (div_lt_div_iff_of_pos_right S_pos).mpr (by exact_mod_cast hg)
    linarith only [hs',ht',hlt,hlo]
  · have h := upper_div S hl
    rw [val_S] at h
    exact (div_le_div₀ zero_le_one le_rfl (val_pos hl) hlo).trans h
  intro hn
  unfold zmin
  rw [ite_eq_right hn,Nat.mul_comm S r.v]
  have hv' : val r.v ≤ val (minimumMass n)^b.real := lower_power hbd hv le_rfl
  exact (lower_div _ (Nat.succ_pos _)).trans
    (div_le_div₀ ((val_nn _).trans hv') hv' (by positivity) hhi)

theorem exclude_domain {u v z a f g D : ℝ} (hc : check n B b r tree = true)
    (hu : v ≤ u) (hv : z ≤ v) (hs : u+v+z = 3)
    (hmax : u ≤ 1/(P^2)^b.real)
    (hmin : n ≠ 28 → val (minimumMass n)^b.real/(P^2)^b.real ≤ z)
    (hm : Marginal n b u a) (hm' : Marginal n b v f) (hm'' : Marginal n b z g)
    (hp : 0 < D) (hd : D ≤ loss B b u a) (hd' : D ≤ loss B b v f)
    (hd'' : D ≤ loss B b z g)
    (hbudget : u^ratio B b + v^ratio B b + z^ratio B b - 3 +
      excess B b u a + excess B b v f + excess B b z g ≤ D) : False := by
  have h := domain hc
  have hb := hmax.trans h.high
  refine exclude h.ex h.valid (by rw [val_S];linarith) hb ?_ (by rw [val_S];linarith)
    hu hv hs hm hm' hm'' hp hd hd' hd'' hbudget
  by_cases hn : n = 28
  · rw [zmin,ite_eq_left hn]
    by_cases he : 2*xmax r ≤ 3*S
    · rw [val_sub he,show 3*S=S+S+S by omega,show 2*xmax r=xmax r+xmax r by omega,
        val_add,val_add,val_add,val_S]
      linarith
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge he)]
    have : 0 < zmin n r := by
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
      exact hc.1.1.1.2
    rw [zmin,ite_eq_left hn,Nat.sub_eq_zero_of_le (le_of_not_ge he)] at this
    omega
  exact (h.low hn).trans (hmin hn)

end
end FW.Cells
