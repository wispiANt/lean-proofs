module

public import Myers.Two

@[expose] public section

/-! The scan estimate on an arbitrary subset, and the cost of raising the
threshold in a list of distinct compressed positions. -/
open Finset
namespace Myers.Retain

variable {n : ℕ} (π : Equiv.Perm (Fin n))

def valAt (V : Finset (Fin n)) (t : ℕ) (v : Fin n) :=
  bonus t (deg (Red π) V v) (deg (Blue π) V v)

theorem deg_map {k : ℕ} (r : Fin n → Fin n → Prop) (s : Fin k → Fin k → Prop)
    [DecidableRel r] [DecidableRel s] (f : Fin k ↪ Fin n)
    (hf : ∀ i j, r (f i) (f j) ↔ s i j) (i : Fin k) :
    deg r (univ.map f) (f i) = deg s univ i := by
  simp [deg, filter_map, hf]

theorem scan (W : Finset (Fin n)) :
    F 2 #W + ∑ v ∈ W, valAt π W (#W/2) v ≤ mono π 2 W := by
  let f := W.orderIsoOfFin rfl
  let g := (W.map π.toEmbedding).orderIsoOfFin (card_map _)
  let e := Finset.equivMap π.toEmbedding W
  let σ := f.toEquiv.trans (e.trans g.symm.toEquiv)
  let j := (W.orderEmbOfFin rfl).toEmbedding
  have hj : univ.map j = W := W.map_orderEmbOfFin_univ rfl
  have hpos (i k) : j i < j k ↔ i < k := f.lt_iff_lt
  have hval (i k) : π (j i) < π (j k) ↔ σ i < σ k := by
    change e (f i) < e (f k) ↔ g.symm (e (f i)) < g.symm (e (f k))
    exact g.symm.lt_iff_lt.symm
  have hr (i k) : Red π (j i) (j k) ↔ Red σ i k := and_congr (hpos i k) (hval i k)
  have hb (i k) : Blue π (j i) (j k) ↔ Blue σ i k := and_congr (hpos i k) (hval k i)
  have hr' := deg_map _ _ j hr
  have hb' := deg_map _ _ j hb
  have tr := tot_map _ _ j hr 2 univ
  have tb := tot_map _ _ j hb 2 univ
  rw [hj] at hr' hb' tr tb
  have he : (∑ v ∈ W, valAt π W (#W/2) v) =
      ∑ i, bonus (#W/2) (a σ i) (b σ i) := by
    conv_lhs => enter [1]; rw [← hj]
    rw [sum_map]
    simp only [valAt, hr', hb', a, b]
  rw [he, mono, tr, tb, ← mono, mono_eq σ 2 (by decide)]
  exact scan_bound σ

theorem deg_sum (V : Finset (Fin n)) (v : Fin n) :
    deg (Red π) V v + deg (Blue π) V v = #{x ∈ V | x < v} := by
  unfold deg
  rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ r b => lt_asymm r.2 b.2)]
  congr 1
  ext x
  simp only [mem_union,mem_filter,Red,Blue]
  have := π.injective
  grind

theorem extra_step (V : Finset (Fin n)) (i : ℕ) :
    ∑ v ∈ V, valAt π V (i+1) v ≤ (∑ v ∈ V, valAt π V i v) + i := by
  let g (k : ℕ) := if i < k ∧ k ≤ 2*i then 1 else 0
  have le : ∑ v ∈ V, g #{x ∈ V | x < v} ≤ i := by
    apply (sum_index_le V g #V le_rfl).trans
    unfold g
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    calc
      _ ≤ #(Ioc i (2*i)) := card_le_card fun x hx => mem_Ioc.mpr (mem_filter.mp hx).2
      _ = i := by rw [Nat.card_Ioc]; omega
  refine le_trans ?_ (Nat.add_le_add_left le _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← deg_sum π]
  unfold valAt bonus g
  split_ifs <;> omega

theorem extra (V : Finset (Fin n)) (u t : ℕ) :
    ∑ v ∈ V, valAt π V t v ≤ (∑ v ∈ V, valAt π V u v) + (t.choose 2 - u.choose 2) := by
  rcases le_total t u with h|h
  · exact (sum_le_sum (s := V) (f := valAt π V t) (g := valAt π V u)
      (fun v _ => by unfold valAt bonus; omega)).trans (Nat.le_add_right _ _)
  induction t,h using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have e := extra_step π V t
    have := Nat.choose_le_choose 2 ht
    rw [Nat.choose_succ_succ', Nat.choose_one_right, show 1+1 = (2:ℕ) by rfl]
    omega

theorem F_step (z : ℕ) : F 2 (z+1) = F 2 z + (z/2).choose 2 := by
  unfold F
  rcases Nat.mod_two_eq_zero_or_one z with h|h
  · rw [show (z+1)%2 = 1 by omega, show (z+1)/2 = z/2 by omega,h,Nat.choose_succ_succ']
    omega
  · rw [show (z+1)%2 = 0 by omega, show (z+1)/2 = z/2 + 1 by omega,h]
    simp only [zero_mul,add_zero,Nat.choose_succ_succ']
    omega

theorem gap (z t : ℕ) :
    z*t.choose 2 + (t.choose 2 - (z/2).choose 2) ≤ F 2 z + 4*(t+1).choose 3 := by
  have a := F_support 2 z t (by decide)
  have b := F_support 2 (z+1) t (by decide)
  rw [F_step, Nat.succ_mul] at b
  norm_num at a b
  omega

end Myers.Retain
