module
public import Packing
public import Sweep

@[expose] public section
noncomputable section
namespace Valtr.Sweep
open Finset
variable (w : Sweep)

def load (s : Slot) : ℝ := (w.row s).card

lemma load_sum (s : Slot) :
    w.load s = ∑ p ∈ w.P, if p ∈ w.row s then (1:ℝ) else 0 := by
  classical
  rw [← sum_filter,show w.P.filter (· ∈ w.row s) = w.row s by
    ext; simp [row],sum_const,nsmul_eq_mul,mul_one]
  rfl

lemma mass : ∑ s ∈ w.slots, w.load s = (w.n:ℝ)^2 := by
  classical
  simp_rw [w.load_sum]
  rw [sum_comm]
  have g (p) (hp : p ∈ w.P) :
      ∑ s ∈ w.slots, (if p ∈ w.row s then (1:ℝ) else 0) = w.n := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    simpa [hits] using congrArg (Nat.cast : ℕ → ℝ) (w.diagonal hp)
  rw [sum_congr rfl g,sum_const,nsmul_eq_mul,w.hd.1,sq]

/-- Double count ordered triples (slot, point, point), including the diagonal. -/
lemma second (S : Finset Slot) :
    ∑ s ∈ S, w.load s ^ 2 =
      ∑ p ∈ w.P, ∑ q ∈ w.P, ((w.hits S p q).card:ℝ) := by
  classical
  have k (p q : Pt) : ((w.hits S p q).card:ℝ) =
      ∑ s ∈ S, (if p ∈ w.row s then (1:ℝ) else 0) *
        (if q ∈ w.row s then (1:ℝ) else 0) := by
    simp only [ite_mul,one_mul,zero_mul,← ite_and]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp_rw [k]
  conv_rhs =>
    arg 2
    ext p
    rw [sum_comm]
  rw [sum_comm (s := w.P) (t := S)]
  apply sum_congr rfl
  intro s _
  simp_rw [← mul_sum,← sum_mul,w.load_sum,sq]

def C (H R : ℝ) := 1 + 9*R^2 + 288*H*R

/-- The cutoff is used only on pairs sharing a slot in S. The diagonal contributes
at most n per center, irrespective of the cutoff. -/
lemma moment {S : Finset Slot} (sub : S ⊆ w.slots) {R : ℝ} (hr : 0 ≤ R)
    (cut : ∀ s ∈ S, ∀ p ∈ w.row s, ∀ q ∈ w.row s, p ≠ q → gap p q ≤ R*w.t) :
    ∑ s ∈ S, w.load s ^ 2 ≤ C w.H R * (w.n:ℝ)^2 := by
  classical
  rw [w.second]
  have per (p) (hp : p ∈ w.P) :
      ∑ q ∈ w.P, ((w.hits S p q).card:ℝ) ≤ C w.H R * w.n := by
    let U := (w.P.erase p).filter fun q => gap p q ≤ R*w.t
    have u {q} (h : q ∈ U) := mem_erase.mp (mem_filter.mp h).1
    have cost := local_cost (S := U) (p := p) hr w.tp w.Hp
      (fun q h => ⟨(w.hd.2 p hp q (u h).2 (u h).1.symm).1,(mem_filter.mp h).2⟩)
      (fun q h r k ne => (w.hd.2 q (u h).2 r (u k).2 ne).1)
    have diag : ((w.hits S p p).card:ℝ) ≤ w.n := by
      have g : w.hits S p p ⊆ w.hits w.slots p p := filter_subset_filter _ sub
      exact_mod_cast (card_le_card g).trans_eq (w.diagonal hp)
    rw [← sum_erase_add _ _ hp,← sum_subset (show U ⊆ w.P.erase p from filter_subset _ _) ?_]
    · apply le_trans (add_le_add ((sum_le_sum (fun q h =>
        w.hit_count sub hp (u h).2 (u h).1.symm)).trans cost) diag)
      rw [w.tn,C]
      linarith
    · intro q hq h
      have emp : w.hits S p q = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro s hs
        obtain ⟨a,b,c⟩ := mem_filter.mp hs
        exact h (mem_filter.mpr ⟨hq,cut s a p b q c (mem_erase.mp hq).1.symm⟩)
      simp [emp]
  apply le_trans (sum_le_sum per)
  rw [sum_const,nsmul_eq_mul,w.hd.1]
  exact le_of_eq (by ring)

lemma cs (S : Finset Slot) :
    (∑ s ∈ S, w.load s)^2 ≤ S.card * ∑ s ∈ S, w.load s^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) w.load

lemma cpos : 0 < C w.H w.D := by
  have := w.Hp
  have := w.Dp
  unfold C
  positivity

/-- The short slots carry less than half the mass by Cauchy–Schwarz. Apply it
again to the remaining mass using the full second moment. -/
lemma many {η : ℝ} (he : 0 < η) (heq : η = 1/(1024*w.H))
    (hw : w.H = 64*(2*w.D+2)) :
    ∃ G ⊆ w.slots, (w.n:ℝ)^2 / (4*C w.H w.D) ≤ G.card ∧ ∀ s ∈ G, w.Good η s := by
  classical
  let G := w.slots.filter (w.Good η)
  let U := w.slots.filter (fun s => ¬ w.Good η s)
  have gu : G ⊆ w.slots := filter_subset _ _
  have uu : U ⊆ w.slots := filter_subset _ _
  have bad := w.moment uu he.le (by
    intro s hs p hp q hq _
    exact le_of_not_ge (fun g => (mem_filter.mp hs).2 ⟨p,hp,q,hq,g⟩))
  have small : C w.H η < 2 := by
    have h : 1024*w.H*η = 1 := by rw [heq,mul_one_div_cancel (by linarith [w.hh])]
    have g : η ≤ 1/1024 := by nlinarith [w.hh]
    unfold C
    nlinarith
  have nn : 0 < (w.n:ℝ)^2 := pow_pos w.np _
  have strict := bad.trans_lt (mul_lt_mul_of_pos_right small nn)
  have ratio : (2*w.D+2)/w.H = 1/64 := by
    rw [div_eq_iff w.Hp.ne']
    linarith
  have card : (U.card:ℝ) ≤ 1/64 * (w.n:ℝ)^2 := by
    apply le_trans (Nat.cast_le.mpr (card_le_card uu))
    rw [← ratio]
    exact w.slot_count
  have bound := (w.cs U).trans (mul_le_mul card strict.le
    (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
  have low : (w.n:ℝ)^2 / 2 ≤ ∑ s ∈ G, w.load s := by
    have total : (∑ s ∈ G, w.load s) + ∑ s ∈ U, w.load s = (w.n:ℝ)^2 :=
      (sum_filter_add_sum_filter_not w.slots (w.Good η) w.load).trans w.mass
    have lim : ∑ s ∈ U, w.load s ≤ (w.n:ℝ)^2 / 2 := by
      by_contra! h
      nlinarith [pow_lt_pow_left₀ h (by positivity) (show (2:ℕ) ≠ 0 by decide)]
    linarith
  have full := w.moment gu w.Dp.le (by
    intro s _ p hp q hq ne
    exact (w.hd.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 ne).2)
  have k := (pow_le_pow_left₀ (by positivity) low 2).trans
    ((w.cs G).trans (mul_le_mul_of_nonneg_left full (Nat.cast_nonneg _)))
  refine ⟨G,gu,?_,fun _ hs => (mem_filter.mp hs).2⟩
  rw [div_le_iff₀ (mul_pos (by norm_num) w.cpos)]
  apply le_of_mul_le_mul_right _ nn
  linarith

end Valtr.Sweep
