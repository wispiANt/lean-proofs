module

public import EH26.ExtractReduce

/-! A single finite batch gives a single family for *all* repetitions,
once the individual weights are small enough. -/

@[expose] public section
namespace EH26.Extract
open Erdos838.Core EH25.Opt Geo.Words.Game
open scoped Classical

structure Batch (k : Nat) (z : Rat) (m : Nat) (w : Rat) (xs : List Row) : Prop where
  valid : ∀ r ∈ xs, r.Valid k
  game : Available k (xs.map Row.code)
  nonneg : 0 ≤ w
  mass : (xs.length:Rat)*w ≤ 1
  large : target k ≤ w * total xs (stat k m 0)
  suffix : ∀ j, 1 ≤ j → j < k → w * total xs (stat k m j) ≤ price k j + eta k
  bill : w * total xs (tariff k) * discount k ≤ min z (1/2) + 2*eta k

def Supply (k : Nat) (z : Rat) : Prop :=
  ∀ N M : Nat, ∃ m ≥ M, ∃ w xs, (N:Rat)*w ≤ eta k ∧ Batch k z m w xs

theorem select {k : Nat} {z : Rat} (hk : 8 ≤ k) (s : Supply k z) :
    ∃ u ∈ Family.all k, Marked u ∧ ∃ p, u.menu.Domain p ∧
      ∃ m, 0 < m ∧ volumeError (cap k) m ≤ eta k ∧
        target k - eta k ≤ u.menu.d.charge (atom m) p 0 ∧
        (∀ j, 1 ≤ j → j < k → u.menu.d.charge (atom m) p j ≤ price k j + eta k) ∧
        bill u p * discount k ≤ min z (1/2) + 2*eta k := by
  obtain ⟨D,cut⟩ := cutoff k
  obtain ⟨M,hM,acc⟩ := precision hk
  let pool := Code.codes k (cap k)
  obtain ⟨m,hm,w,xs,tiny,h⟩ := s (pool.length * D * (2*cap k)) M
  have pm := Nat.lt_of_lt_of_le hM hm
  let as := xs.map Row.code
  let frequent := fun a => decide (D ≤ as.count a)
  let keep := fun r : Row => frequent r.code
  let ys := xs.filter keep
  let ds := xs.filter (fun r => !keep r)
  have hy : ys.Sublist xs := List.filter_sublist
  have hd : ds.Sublist xs := List.filter_sublist
  have part (f : Row → Rat) : total ys f + total ds f = total xs f := by
    rw [← EH25.Geo.total_append]
    exact Compress.total_perm _ (List.filter_append_perm keep xs)
  have monotone (f : Row → Rat) (nn : ∀ r ∈ xs, 0 ≤ f r) :
      w * total ys f ≤ w * total xs f := by
    have b := total_le ds (fun _ => 0) f (fun r hr => nn r (hd.subset hr))
    rw [total_const,Rat.mul_zero] at b
    rw [← part]
    exact Rat.mul_le_mul_of_nonneg_left (by grind) h.nonneg
  have count : ds.length ≤ pool.length * D := by
    rw [← List.length_map (f:=Row.code)]
    apply small_length
    · intro a ha
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
      exact (h.valid _ (hd.subset hr)).1
    · intro a ha
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
      have b := (List.mem_filter.mp hr).2
      simp only [keep,frequent,Bool.not_eq_true',decide_eq_false_iff_not] at b
      apply Nat.le_trans ((hd.map Row.code).count_le _)
      change as.count r.code ≤ D
      omega
  have loss : w * total ds (stat k m 0) ≤ eta k := by
    have a := total_le ds (stat k m 0) (fun _ => 2*(cap k:Rat))
      (fun r hr => (stat_bounds (h.valid _ (hd.subset hr)) pm 0).2)
    rw [total_const] at a
    have b := Rat.mul_le_mul_of_nonneg_left a h.nonneg
    have e := Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right (2*cap k) count)) h.nonneg
    simp only [Rat.natCast_mul,Rat.natCast_ofNat] at e tiny
    grind
  have high : target k - eta k ≤ w * total ys (stat k m 0) := by
    have l := h.large
    rw [← part] at l
    grind
  let u := Family.mk k (pool.filter frequent)
  have inside (r) (hr : r ∈ ys) : r.code ∈ u.types :=
    List.mem_filter.mpr ⟨(h.valid _ (hy.subset hr)).1,(List.mem_filter.mp hr).2⟩
  have hu : u ∈ Family.all k := by
    refine (Family.all_iff ..).mpr ⟨rfl,List.filter_sublist,?_⟩
    intro bad
    have nil : ys = [] := List.eq_nil_iff_forall_not_mem.mpr (fun r hr =>
      by have := inside r hr; rw [bad] at this; contradiction)
    rw [nil,total,Rat.mul_zero] at high
    have := slack hk
    have := eta_pos hk
    grind
  have mark := cut u hu as h.game (fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2)
  have low := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr hy.length_le) h.nonneg) h.mass
  obtain ⟨p,hp,r,c⟩ := compress hu hk pm ys (fun a ha => h.valid _ (hy.subset ha))
    inside w h.nonneg low
  refine ⟨u,hu,mark,p,hp,m,pm,acc m hm,?_,?_,?_⟩
  · rw [r 0 (by omega)]; exact high
  · intro j hj hj'
    rw [r j hj']
    exact Rat.le_trans (monotone _ (fun _ hr => (stat_bounds (h.valid _ hr) pm _).1))
      (h.suffix j hj hj')
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
      (Rat.le_trans c (monotone _ (fun r _ => tariff_nonneg k r)))
      (Rat.le_of_lt (slack hk).2.2.1)) h.bill

end EH26.Extract
