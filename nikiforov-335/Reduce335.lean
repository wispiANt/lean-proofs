module

public import Bounds335
public import Balanced335
public import Round335
public import Finish335

@[expose] public section

noncomputable section
open Classical Filter SimpleGraph
namespace Trees335

variable {s h n : ℕ} {G : SimpleGraph (Fin n)}

theorem compare_model {k : ℕ} (_tree : G.IsTree) (win : Maximum n k (ky k G))
    {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (ht : H.IsTree) (size : Nat.card W = n) :
    ky k H ≤ ky k G := by
  obtain ⟨T,t,e⟩ := realize H ht size k
  rw [← e]
  exact win.2 T t

theorem even_competitor (hn : 0 < n) (tree : G.IsTree)
    (win : Maximum n (2*(s+1)) (ky (2*(s+1)) G))
    {u : ℝ} (hu : 0 ≤ u) (mass : ((s:ℝ)+1)*u^2 = ((n-1:ℕ):ℝ))
    (large : ((s:ℝ)+1)^2 < u^2) :
    u^2 * sqLoss (positives G) (s+1) u 0 ≤ ((s:ℝ)+1)^5 := by
  let d := Round.degrees s (n-1) (u^2)
  obtain ⟨card,small⟩ := Round.competitor (m := n-1) hu hu
    (show (s:ℝ)*u^2+u^2 = ((n-1:ℕ):ℝ) by linarith) le_rfl large
  have eq : Nat.card (Center.Node d) = n := card.trans (by omega)
  have comp := compare_model tree win (Center.tree d) eq
  have size : Fintype.card (Fin n) = Fintype.card (Center.Node d) := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,eq]
  apply le_trans (mul_le_mul_of_nonneg_left
    (even_transfer tree (Center.tree d) size hu comp) (sq_nonneg _))
  rw [even_repack]
  exact small

theorem odd_competitor (hn : 0 < n) (tree : G.IsTree)
    (win : Maximum n (2*s+1) (ky (2*s+1) G))
    {v : ℝ} (hv : 0 ≤ v) (mass : (4*(s:ℝ)+1)*v^2 = ((n-1:ℕ):ℝ))
    (large : ((s:ℝ)+1)^2 < v^2) :
    v^2 * sqLoss (positives G) s (2*v) v ≤ ((s:ℝ)+1)^5 := by
  let d := Round.degrees s (n-1) ((2*v)^2)
  obtain ⟨card,small⟩ := Round.competitor (m := n-1) (by positivity : 0 ≤ 2*v) hv
    (show (s:ℝ)*(2*v)^2+v^2 = ((n-1:ℕ):ℝ) by linarith) (by nlinarith) large
  have eq : Nat.card (Center.Node d) = n := card.trans (by omega)
  have comp := compare_model tree win (Center.tree d) eq
  have size : Fintype.card (Fin n) = Fintype.card (Center.Node d) := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,eq]
  exact le_trans (mul_le_mul_of_nonneg_left
    (odd_transfer tree (Center.tree d) size hv comp) (sq_nonneg _)) small

theorem eventually_mass (r : ℝ) (hr : 0 < r) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K < ((n-1:ℕ):ℝ) / r := by
  obtain ⟨N,hN⟩ := exists_nat_gt (K*r)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  exact (lt_div_iff₀ hr).mpr (hN.trans_le (by exact_mod_cast (show N ≤ n-1 by omega)))

theorem tiny {x L M δ : ℝ} (hδ : 0 < δ) (hx : 1 < x)
    (big : M/δ < x) (small : x * L ≤ M) :
    L < δ := by
  by_contra! h
  exact (not_lt_of_ge small) (((div_lt_iff₀ hδ).mp big).trans_le
    (mul_le_mul_of_nonneg_left h (by linarith)))

theorem even_phase (h : ℕ) (hh : 0 < h) :
    ∀ᶠ n : ℕ in atTop, structureAt (2*h) n := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  let r : ℝ := (s:ℝ)+1
  let D : ℝ := 2 * Real.sqrt (r*r^5) + 1
  let δ := min 1 (invBudget (s+1+1))⁻¹
  have pos : 0 < r := by unfold r; positivity
  have hd : 0 < D := by unfold D; positivity
  have hδ : 0 < δ := lt_min zero_lt_one (inv_pos.mpr (invBudget_pos _))
  obtain ⟨M,hm⟩ := exists_nat_gt (2*(r*(D+1)))
  have m1 : 1 ≤ M := by
    have : (0:ℝ) < M := lt_trans (by positivity) hm
    exact_mod_cast this
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (Even.rigidity (s+1) M (by exact_mod_cast m1))
  obtain ⟨L,hL⟩ := exists_nat_gt ((r*(D+1))^2)
  filter_upwards [eventually_ge_atTop 2, eventually_mass r pos (r^5/δ),
    eventually_mass r pos (r^2), eventually_ge_atTop ((max L N)*(s+1)+1)] with n hn big large hn'
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let q := (n-1)/(s+1)
  let t := (n-1)%(s+1)
  have qbig : max L N ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < s+1)).mpr (by omega)
  have tlt : t < s+1 := Nat.mod_lt _ (by omega)
  have card : t + (s+1)*q = n-1 := Nat.mod_add_div _ _
  let u := Real.sqrt (((n-1:ℕ):ℝ)/r)
  have u2 : u^2 = ((n-1:ℕ):ℝ)/r := Real.sq_sqrt (by positivity)
  have mass : r*u^2 = ((n-1:ℕ):ℝ) := by rw [u2,mul_div_cancel₀ _ pos.ne']
  have one : 1 ≤ r := by unfold r; simp
  rw [← u2] at big large
  unfold structureAt
  rw [show 2*(s+1)/2 = s+1 by omega]
  dsimp only
  intro G ht win
  simp only [show 2*(s+1)%2 = 0 by omega,ite_true]
  have small := even_competitor (by omega) ht win (Real.sqrt_nonneg _) mass large
  have lo : 1 < u^2 := by nlinarith
  have lt := tiny hδ lo big small
  obtain ⟨_,⟨C,cov,hc⟩,_⟩ := rigidity_of_small_loss ht (s+1) (s+1) u 0
    (.inl ⟨rfl,rfl⟩) (lt.le.trans (min_le_right _ _)) ((lt.trans_le (min_le_left _ _)).trans lo)
  rw [← Set.fintypeCard_eq_ncard] at hc
  have cr : (Fintype.card C : ℝ) = r := by simp [hc,r]
  have bound (i : ℕ) : ((positives G)[i]?.getD 0)^2 ≤ q + D := by
    have sh := squared_offsets ht (s := s+1) (a := u) (b := 0) (C := r*r^5)
      (by simpa [r] using mass) (by
        rw [Fintype.card_fin, ← mass, mul_assoc]
        exact mul_le_mul_of_nonneg_left small pos.le) i
    have up : u^2 ≤ (q:ℝ)+1 := by
      apply le_of_mul_le_mul_left _ pos
      rw [mass]
      unfold r
      exact_mod_cast (show n-1 ≤ (s+1)*(q+1) by rw [Nat.mul_add]; omega)
    simp only [ite_self] at sh
    unfold D
    split_ifs at sh <;> linarith [(abs_le.mp sh).2]
  have qa : r*(D+1) < Real.sqrt (q+D) := by
    have sq : (r*(D+1))^2 < (q:ℝ)+D :=
      hL.trans ((show (L:ℝ) ≤ q by exact_mod_cast (show L ≤ q by omega)).trans_lt (by linarith))
    exact Real.lt_sqrt_of_sq_lt sq
  obtain ⟨ind,b⟩ := even_cover_bound C ht cov q (by rw [hc,Fintype.card_fin];omega)
    hd (by rw [cr]; exact qa) bound
  refine hN q (by omega) t tlt n (by omega) G ht win C cov hc ind ?_
  intro i
  have e := b i
  rw [cr] at e
  exact_mod_cast e.trans hm.le
