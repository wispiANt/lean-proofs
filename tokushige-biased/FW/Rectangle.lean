module

public import FW.Leaf

@[expose] public section

/-! Real interpretation of a row and of a whole verified tree. -/
namespace FW.Cells
noncomputable section

structure Exponents (B b : Exp) : Prop where
  bn : 0 < b.a
  bd : 0 < b.b
  Bd : 0 < B.b
  le : B.real ≤ 1
  ratio_ge : 1 ≤ ratio B b

def hit (n : ℕ) := if n = 28 then 0 else q*p^(n-1)/S^(n-1)

/-- Interface to the combinatorial marginal estimates, before any interpolation
back to a family. The units in the two bounds are real probabilities. -/
structure Marginal (n : ℕ) (b : Exp) (u a : ℝ) : Prop where
  lo : 0 ≤ a
  hi : a ≤ 1-P
  rank_le : ∀ t k : ℕ, 0 < t → k ≤ n → val t ≤ P^2*u^b.real⁻¹ → val (rank n t k) ≤ a
  hit_le : val (hit n) ≤ a*(P^2*u^b.real⁻¹)

variable {B b : Exp} {n d l h : ℕ} {r : Row} {D a u : ℝ}

theorem power_ratio (h0 : 0 ≤ u) :
    (u ^ b.real⁻¹)^B.real = u ^ ratio B b := by
  rw [← Real.rpow_mul h0]
  unfold Exp.real ratio
  rw [inv_div,div_mul_div_comm,Nat.cast_mul,Nat.cast_mul,mul_comm (b.b:ℝ),
    mul_comm (b.a:ℝ)]

theorem row_bounds (he : Exponents B b) (hr : row n B b l h r = true)
    (hl : val l ≤ u) (hh : u ≤ val h) (hm : Marginal n b u a) :
    let X := u^ratio B b
    let R := A P B.real a-T P B.real a
    0 < r.xl ∧ val r.xl ≤ X ∧ R ≤ val (r.A-r.T) ∧ X*R ≤ val (gap r) ∧
    val (gain B b l h r) ≤ tangent (ratio B b) u := by
  simp only [row,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv,hV⟩,hxl⟩,hxh⟩,hX⟩,hx⟩,hml⟩,hmu⟩,hk⟩,_⟩,hA⟩,ha⟩,ht⟩,hAT⟩,ht'⟩,hf⟩ := hr
  have h0 := (val_nn _).trans hl
  have hi : (Exp.mk b.b b.a).real = b.real⁻¹ := by simp [Exp.real]
  have hv' := lower_power he.bn hv hl
  have hV' := upper_power he.bn hV h0 hh
  rw [hi] at hv' hV'
  have hx1 := lower_power he.Bd hxl hv'
  have hx2 := upper_power he.Bd hX (Real.rpow_nonneg h0 _) hV'
  rw [power_ratio h0] at hx1 hx2
  rw [Nat.sub_add_cancel hxh] at hx2
  let ml := m*r.v/S
  let mu := up (mh*(r.V+1)) S
  let j := max (rank n ml r.k) (hit n*S/mu)
  have hlow : val ml ≤ P^2*u^b.real⁻¹ :=
    (lower_mul _ _).trans (mul_le_mul m_bracket.1 hv' (val_nn _) (sq_nonneg _))
  have hhigh : P^2*u^b.real⁻¹ ≤ val mu :=
    (mul_le_mul m_bracket.2 hV' (Real.rpow_nonneg h0 _) (val_nn _)).trans (upper_mul _ _)
  have hj : val j ≤ a := by
    have h1 := hm.rank_le ml r.k hml hk hlow
    have h2 := (lower_div (hit n) hmu).trans
      ((div_le_iff₀ (val_pos hmu)).mpr
        (hm.hit_le.trans (mul_le_mul_of_nonneg_left hhigh hm.lo)))
    unfold j
    rcases le_total (rank n ml r.k) (hit n*S/mu) with he|he
    · rw [max_eq_right he]; exact h2
    rw [max_eq_left he]; exact h1
  have hjs : j ≤ S := by
    by_contra! h
    have h' : val S < val j := div_lt_div_of_pos_right (by exact_mod_cast h) S_pos
    linarith [hm.hi,P_pos,val_S]
  have ha' : (1-a)/P ≤ val (up ((S-j)*S) p) := by
    apply le_trans _ (upper_div _ (show 0 < p by decide))
    rw [val_sub hjs,val_S]
    exact div_le_div₀ (by linarith [hm.hi,P_pos]) (by linarith)
      (val_pos (by decide)) critical_bracket.1
  have ht0 : val (j*S/(q+1)) ≤ a/(1-P) :=
    (lower_div j (show 0 < q+1 by decide)).trans
      (div_le_div₀ hm.lo hj (sub_pos.mpr P_lt_one) q_bracket.2)
  have hA' := upper_power he.Bd ha (div_nonneg (by linarith [hm.hi,P_pos]) P_pos.le) ha'
  rw [Nat.sub_add_cancel hA] at hA'
  have hT' := lower_power he.Bd ht ht0
  have hR : A P B.real a-T P B.real a ≤ val (r.A-r.T) := by
    rw [val_sub hAT.le]
    exact sub_le_sub hA' hT'
  refine ⟨hx,hx1,hR,?_,?_⟩
  · exact ((mul_le_mul_of_nonneg_left hR (Real.rpow_nonneg h0 _)).trans
      (mul_le_mul_of_nonneg_right hx2 (val_nn _))).trans (upper_mul _ _)
  apply tangent_floor he.bn he.Bd he.ratio_ge hl hh
  have hj' := lower_power he.bn ht' le_rfl
  rw [hi] at hj'
  rw [← power_ratio (val_nn _)]
  exact lower_power he.Bd hf hj'

def loss (B b : Exp) (u a : ℝ) :=
  u^ratio B b * (A P B.real a-T P B.real a)

def excess (B b : Exp) (u a : ℝ) :=
  u^ratio B b * (A P B.real a-1)

theorem exclude {x X z Z : ℕ} {tree : Tree} {v w' a' a'' : ℝ}
    (he : Exponents B b) (hc : visit n B b x X z Z tree = true)
    (hx : val x ≤ u) (hX : u ≤ val X) (hz : val z ≤ w') (hZ : w' ≤ val Z)
    (hu : v ≤ u) (hv : w' ≤ v) (hs : u+v+w' = 3)
    (hm : Marginal n b u a) (hm' : Marginal n b v a') (hm'' : Marginal n b w' a'')
    (hp : 0 < D) (hd : D ≤ loss B b u a) (hd' : D ≤ loss B b v a')
    (hd'' : D ≤ loss B b w' a'')
    (hbudget : u^ratio B b + v^ratio B b + w'^ratio B b - 3 +
      excess B b u a + excess B b v a' + excess B b w' a'' ≤ D) : False := by
  have h0 := (val_nn _).trans hz
  unfold val at hx hX hz hZ
  have hS := S_pos
  obtain ⟨l,L,m,M,k,K,r,t,s,hl,hL,hm1,hM,hk,hK,hr,ht,hs',d,rfl,_,gr,gt,gs,hscore⟩ :=
    coverage (mul_le_mul_of_nonneg_right hu hS.le) (mul_le_mul_of_nonneg_right hv hS.le)
      (mul_nonneg h0 hS.le) (by linarith only [congrArg (fun x => x*(S:ℝ)) hs]) hc
      ((div_le_iff₀ hS).mp hx) ((le_div_iff₀ hS).mp hX)
      ((div_le_iff₀ hS).mp hz) ((le_div_iff₀ hS).mp hZ)
  obtain ⟨h1,h2,h3,h4,h5⟩ := row_bounds he hr ((div_le_iff₀ hS).mpr hl)
    ((le_div_iff₀ hS).mpr hL) hm
  obtain ⟨i1,i2,i3,i4,i5⟩ := row_bounds he ht ((div_le_iff₀ hS).mpr hm1)
    ((le_div_iff₀ hS).mpr hM) hm'
  obtain ⟨j1,j2,j3,j4,j5⟩ := row_bounds he hs' ((div_le_iff₀ hS).mpr hk)
    ((le_div_iff₀ hS).mpr hK) hm''
  have hgap : D ≤ val (min (gap r) (min (gap t) (gap s))) := by
    unfold val
    rw [Nat.cast_min,Nat.cast_min,le_div_iff₀ hS,le_min_iff,le_min_iff]
    exact ⟨(le_div_iff₀ hS).mp (hd.trans h4),(le_div_iff₀ hS).mp (hd'.trans i4),
      (le_div_iff₀ hS).mp (hd''.trans j4)⟩
  have g := apply_grid he.Bd he.le gr h1 h2 hm.lo hm.hi hgap hd h3
  have g' := apply_grid he.Bd he.le gt i1 i2 hm'.lo hm'.hi hgap hd' i3
  have g'' := apply_grid he.Bd he.le gs j1 j2 hm''.lo hm''.hi hgap hd'' j3
  refine score_false hscore hgap hp (g := u^ratio B b + v^ratio B b + w'^ratio B b - 3)
    ?_ g g' g'' hbudget
  change val (_ + _ + _) ≤ _
  rw [val_add,val_add]
  unfold tangent at h5 i5 j5
  linarith only [h5,i5,j5,congrArg (fun x => ratio B b*x) hs]

end
end FW.Cells
