module
public import Critical.Regular
public import Critical.Integer
public import Critical.Odds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Set
namespace Critical
variable {n r t : ℕ} {q a h : ℝ}

/-- Theorem 3 in omission coordinates. -/
def RankBound : Prop :=
  ∀ {r n t : ℕ}, 2 ≤ r → r ≤ t → t ≤ n →
    ∀ q : Fin r → ℝ, (∀ i, q i ∈ Ioo (0 : ℝ) 1) → (∑ i, q i) = 1 →
    ∀ U : Fin r → Family n, (∀ i, (U i).Nonempty) → UnionBound (n-t) U →
    let s := ∑ i, rank n (q i) (μ (q i) (U i))
    s ≤ ((n-t : ℕ) : ℝ) ∧ (s = ((n-t : ℕ) : ℝ) ↔ Balls t U)

def B (n : ℕ) (q u v : ℝ) :=
  (F n q (u-1+v)-F n q (u-1))/(F n q u-F n q (u-1))

def slope (n : ℕ) (q u : ℝ) := logOdds q - logOdds ((u+1)/((n : ℝ)+1))

def GapBound (n : ℕ) (q : ℝ) : Prop :=
  ∀ u ∈ Ioo (0 : ℝ) n, ∀ v ∈ Ioo (0 : ℝ) 1, B n q u v < chord (slope n q u) v

def mix (n : ℕ) (q a h : ℝ) :=
  (1-q)*F n q a + q*F n q (a-1+h)

def pool (n : ℕ) (q a h : ℝ) := rank (n+1) q (mix n q a h)

theorem mix_mem (hq : q ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) (n-1 : ℝ))
    (hh : h ∈ Icc (0 : ℝ) 1) : mix n q a h ∈ Icc (0 : ℝ) 1 := by
  have A := F_mem (n := n) hq (show a ∈ Icc (-1 : ℝ) n by constructor <;> linarith [ha.1,ha.2])
  have D := F_mem (n := n) hq (show a-1+h ∈ Icc (-1 : ℝ) n by
    constructor <;> linarith [ha.1,ha.2,hh.1,hh.2])
  have p := sub_pos.mpr hq.2
  unfold mix
  exact ⟨add_nonneg (mul_nonneg p.le A.1) (mul_nonneg hq.1.le D.1),
    by nlinarith [mul_le_mul_of_nonneg_left A.2 p.le, mul_le_mul_of_nonneg_left D.2 hq.1.le]⟩

theorem pool_zero (hq : q ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) (n-1 : ℝ)) :
    pool n q a 0 = a := by
  unfold pool mix
  rw [add_zero, ← pascal hq ⟨ha.1, by linarith [ha.2]⟩]
  exact rank_F hq ⟨by linarith [ha.1], by push_cast; linarith [ha.2]⟩

theorem pool_between (hq : q ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) (n-1 : ℝ))
    (hh : h ∈ Ioc (0 : ℝ) 1) : pool n q a h ∈ Ioo a (a+h) := by
  have A := ha.1
  have D := ha.2
  have H := hh.1
  have K := hh.2
  have g := F_strict n hq
  have G := F_strict (n+1) hq
  obtain ⟨hu,he⟩ := rank_spec (n+1) hq (mix_mem hq ha (Ioc_subset_Icc_self hh))
  have h₀ : a ∈ Icc (-1 : ℝ) (↑(n+1 : ℕ)) := by push_cast; constructor <;> linarith
  have h₁ : a+h ∈ Icc (-1 : ℝ) (↑(n+1 : ℕ)) := by push_cast; constructor <;> linarith
  refine ⟨(G.lt_iff_lt h₀ hu).mp ?_, (G.lt_iff_lt hu h₁).mp ?_⟩
  · rw [he, pascal hq ⟨A, by linarith⟩]
    exact add_lt_add_right (mul_lt_mul_of_pos_left
      (g ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)) hq.1) _
  rw [he, pascal hq ⟨by linarith,by linarith⟩,mix,show a+h-1 = a-1+h by ring]
  exact add_lt_add_left (mul_lt_mul_of_pos_left
    (g ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)) (sub_pos.mpr hq.2)) _

/-- Lemma 6 reduced to the strict estimate of Lemma 4. -/
theorem pool_lt (gap : GapBound n q) (hq : q ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) (n-1 : ℝ)) (hh : h ∈ Ioc (0 : ℝ) 1) :
    let u := pool n q a h
    u-a < pooled ((u+1)/((n : ℝ)+1)) q h := by
  intro u
  have A : a < u := (pool_between hq ha hh).1
  have D : u < a+h := (pool_between hq ha hh).2
  have hu : u ∈ Ioo (0 : ℝ) n := ⟨ha.1.trans_lt A, by linarith [hh.2,ha.2]⟩
  have pos : 0 < (n : ℝ)+1 := by positivity
  have hb : (u+1)/((n : ℝ)+1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [hu.1]) pos, (div_lt_one pos).mpr (by linarith [hu.2])⟩
  refine pool_of_gap hb hq (B n q u) (sub_pos.mpr A) (by linarith) hh.2 ?_ (gap u hu)
  have e : F (n+1) q u = mix n q a h :=
    (rank_spec (n+1) hq (mix_mem hq ha (Ioc_subset_Icc_self hh))).2
  rw [pascal hq (Ioo_subset_Icc_self hu),mix] at e
  have hn := (sub_pos.mpr (F_step hq (Ioo_subset_Icc_self hu))).ne'
  unfold B
  rw [show u-1+(1-(u-a)) = a by ring, show u-1+(h-(u-a)) = a-1+h by ring,
    ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hn]
  linarith

theorem pool_continuous (hq : q ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) (n-1 : ℝ)) :
    ContinuousOn (pool n q a) (Icc 0 1) := by
  have ca : ContinuousOn (fun h => F n q (a-1+h)) (Icc (0 : ℝ) 1) :=
    (F_continuous n hq).comp (by fun_prop : ContinuousOn (fun h => a-1+h) (Icc (0 : ℝ) 1))
      (fun _ hh => ⟨by linarith [ha.1,hh.1],by linarith [ha.2,hh.2]⟩)
  have cm : ContinuousOn (mix n q a) (Icc 0 1) :=
    continuousOn_const.add (continuousOn_const.mul ca)
  exact (rank_continuous (n+1) hq).comp cm (fun _ => mix_mem hq ha)

/-- The barrier argument of section 2.4. Any crossing suffices. -/
theorem pool_sum_lt {q a : Fin r → ℝ} (hr : 2 ≤ r) (ht : r ≤ t)
    (hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1) (sq : (∑ i, q i) = 1)
    (gap : ∀ i, GapBound n (q i)) (ha : ∀ i, a i ∈ Icc (0 : ℝ) (n-1 : ℝ))
    (hh : h ∈ Ioc (0 : ℝ) 1) (child : ∑ i, a i ≤ (n : ℝ)+1-t-h) :
    ∑ i, pool n (q i) (a i) h < (n : ℝ)+1-t := by
  let u := fun (v : ℝ) i => pool n (q i) (a i) v
  let s := fun v => ∑ i, u v i
  have cont : ContinuousOn s (Icc 0 h) := by
    apply continuousOn_finsetSum
    exact fun i _ => (pool_continuous (hq i) (ha i)).mono (Icc_subset_Icc_right hh.2)
  have small : s 0 < (n : ℝ)+1-t := by
    simp only [s, u, fun i => pool_zero (hq i) (ha i)]
    linarith [hh.1]
  by_contra! big
  obtain ⟨v,hv,e⟩ := intermediate_value_Icc hh.1.le cont
    (show (n : ℝ)+1-t ∈ Icc (s 0) (s h) from ⟨small.le,big⟩)
  have h₀ : 0 < v := lt_of_le_of_ne hv.1 (fun z => small.ne (z.symm ▸ e))
  have vh : v ∈ Ioc (0 : ℝ) 1 := ⟨h₀,hv.2.trans hh.2⟩
  let b := fun i => (u v i+1)/((n : ℝ)+1)
  have pos : 0 < (n : ℝ)+1 := by positivity
  have hb (i) : b i ∈ Ioo (0 : ℝ) 1 := by
    have H : u v i ∈ Ioo (a i) (a i+v) := pool_between (hq i) (ha i) vh
    exact ⟨div_pos (by linarith [H.1,(ha i).1]) pos,
      (div_lt_one pos).mpr (by linarith [H.2,(ha i).2,vh.2])⟩
  have sb : ∑ i, b i ≤ 1 := by
    unfold b
    rw [← Finset.sum_div, div_le_one pos, Finset.sum_add_distrib]
    change s v + _ ≤ _
    rw [e]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith [show (r : ℝ) ≤ t by exact_mod_cast ht]
  have : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  have inc : ∑ i, (u v i - a i) < ∑ i, pooled (b i) (q i) v :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i _ => pool_lt (gap i) (hq i) (ha i) vh)
  rw [Finset.sum_sub_distrib] at inc
  have H : s v - ∑ i, a i < v :=
    inc.trans_le (pooled_sum_le hb hq sb sq.le (Ioc_subset_Icc_self vh))
  linarith [hv.2]

end Critical
