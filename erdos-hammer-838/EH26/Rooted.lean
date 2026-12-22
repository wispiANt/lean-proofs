module

public import EH26.Fibers

/-! Group chains by first or last point. Every subsequent sublist inherits
the bounds, even when the two directions pick different extrema. -/

@[expose] public section
namespace EH26.Splice
open EH26.Geo Erdos838.Geometry

def EndRule (r : List Point → Point) : Prop := ∀ xs, xs ≠ [] → r xs ∈ xs

open Classical in
noncomputable def rooted (xs : List Point) (r : List Point → Point) (t : Dir) (p : Point) :=
  ((chains xs t).filter fun l => decide (r l = p)).length

noncomputable def rank (xs : List Point) (r : List Point → Point) (t : Dir) (p : Point) :=
  (rooted xs r t p).log2

theorem root_bound (xs : List Point) (r : List Point → Point) (t : Dir) (p : Point) :
    rank xs r t p ≤ (count xs t).log2 := log_mono (List.length_filter_le ..)

theorem root_total {xs ys : List Point} (o : Ordered xs) (s : ys.Sublist xs)
    {r : List Point → Point} (hr : EndRule r) (t : Dir) (a : Nat)
    (b : ∀ p ∈ ys, rank xs r t p ≤ a) :
    count ys t ≤ ys.length * 2^(a+1) := by
  classical
  apply by_color (chains ys t) r ys
  · intro l hl
    obtain ⟨u,v,_⟩ := mem_chains.mp hl
    exact u.subset (hr l v)
  · intro p hp
    have u : ((chains ys t).filter (fun x => r x == p)).length ≤ rooted xs r t p := by
      apply cover ((chains_nd (o.sublist s) t).filter _)
      intro l hl
      obtain ⟨w,z⟩ := List.mem_filter.mp hl
      obtain ⟨w,v,h⟩ := mem_chains.mp w
      exact List.mem_filter.mpr ⟨mem_chains.mpr ⟨w.trans s,v,h⟩,decide_eq_true (eq_of_beq z)⟩
    have v : rooted xs r t p < 2^(rank xs r t p + 1) := Nat.lt_log2_self
    exact Nat.le_trans (Nat.le_trans u (Nat.le_of_lt v))
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (b _ hp)))


noncomputable def bill (xs : List Point) (r : List Point → Point) (p : Point) :=
  rank xs r .cup p + rank xs r .cap p

theorem thin {xs : List Point} (o : Ordered xs) {r : List Point → Point} (hr : EndRule r)
    (pos : 0 < xs.length) {B : Nat} (b : ∀ p ∈ xs, bill xs r p ≤ B) :
    ∃ ys, ys.Sublist xs ∧ xs.length ≤ ((count xs .cup).log2+1)*ys.length ∧
      (cost ys).log2 ≤ B+2*xs.length.log2+4 := by
  obtain ⟨a,_,large⟩ := frequent xs (rank xs r .cup)
    (List.range ((count xs .cup).log2+1))
    (fun p _ => List.mem_range.mpr (Nat.lt_succ_of_le (root_bound ..))) pos
  rw [List.length_range] at large
  let ys := xs.filter fun p => rank xs r .cup p == a
  have s : ys.Sublist xs := List.filter_sublist
  have eq : ∀ p ∈ ys, rank xs r .cup p = a :=
    fun p hp => eq_of_beq (List.mem_filter.mp hp).2
  have hp : 0 < ys.length := by
    by_cases h : ys.length = 0
    · change xs.length ≤ _ * ys.length at large
      rw [h,Nat.mul_zero] at large
      omega
    omega
  have lim (p) (h : p ∈ ys) : a + rank xs r .cap p ≤ B := by
    rw [← eq p h]; exact b _ (s.subset h)
  obtain ⟨p,h⟩ := List.exists_mem_of_length_pos hp
  have al := lim p h
  have u := root_total o s hr .cup a (fun p h => Nat.le_of_eq (eq p h))
  have v := root_total o s hr .cap (B-a) (fun p h => by have := lim p h; omega)
  refine ⟨ys,s,large,?_⟩
  have t : ys.length ≤ 2^(xs.length.log2+1) :=
    Nat.le_trans s.length_le (Nat.le_of_lt Nat.lt_log2_self)
  have z := log_mono (Nat.mul_le_mul (Nat.le_trans u (Nat.mul_le_mul_right _ t))
    (Nat.le_trans v (Nat.mul_le_mul_right _ t)))
  rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add,Nat.log2_two_pow] at z
  unfold cost
  omega

end EH26.Splice
