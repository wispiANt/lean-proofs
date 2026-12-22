module

public import Erdos838.Model

@[expose] public section
namespace Erdos838.Core

variable {ι : Type} {h : Rat → Rat} {c L slack ℓ : Rat}

/-- Anchor at unit mass and upper supporting line at uniform mass.
The intercept multiplied by the alphabet size is at most u. -/
structure Anchors (h : Rat → Rat) (n : Nat) (ℓ : Rat) : Prop where
  zero : h 0 = 0
  one : h 1 = 0
  uniform : ∃ u v : Rat, (n : Rat)*v ≤ u ∧ ∀ x, 0 ≤ x → x ≤ 1 → h x ≤ (ℓ-u)*x + v

private theorem sum_nonnegative (is : List ι) (x : ι → Rat) (hx : ∀ i ∈ is, 0 ≤ x i) :
    0 ≤ total is x := by
  have z := total_le is (fun _ => 0) x hx
  rwa [total_const, Rat.mul_zero] at z

private theorem split_entropy (is : List ι) (x : ι → Rat)
    (a : AtomBound h c L slack) (z : h 0 = 0)
    (hx : ∀ i ∈ is, 0 ≤ x i) (ht : total is x ≤ 1) :
    h (total is x) ≤ entropy is h x := by
  induction is with
  | nil => unfold entropy; rw [total,total,z]; exact Rat.le_refl
  | cons i is ih =>
    have p := hx i (by simp)
    have q : ∀ j ∈ is, 0 ≤ x j := fun j hj => hx j (by simp [hj])
    have s := sum_nonnegative _ _ q
    rw [total] at ht ⊢
    have e := a.increment _ _ p s ht
    specialize ih q (by grind)
    unfold entropy at ih ⊢
    rw [total]
    grind

private theorem single_mass [DecidableEq ι] (is : List ι) (x : ι → Rat) (b : ι)
    (hu : is.Nodup) (hb : b ∈ is) :
    merge is id x b = x b := by
  induction is with
  | nil => simp at hb
  | cons i is ih =>
    obtain ⟨hi,hu'⟩ := List.nodup_cons.mp hu
    unfold merge
    rw [total]
    by_cases he : i = b
    · subst i
      rw [if_pos (show id b = b from rfl)]
      have hz : total is (fun j => if id j = b then x j else 0) = 0 := by
        clear ih hb hu hu'
        induction is with
        | nil => rfl
        | cons j is ih =>
          simp only [List.mem_cons, not_or] at hi
          rw [total, if_neg (show id j ≠ b from Ne.symm hi.1), ih hi.2, Rat.zero_add]
      rw [hz,Rat.add_zero]
    · rw [if_neg (show id i ≠ b from he), Rat.zero_add]
      exact ih hu' (by simpa [Ne.symm he] using hb)

theorem identity_entropy [DecidableEq ι] (is : List ι) (x : ι → Rat)
    (hu : is.Nodup) :
    entropy is h (merge is id x) = entropy is h x := by
  apply Rat.le_antisymm
  · apply total_le
    intro i hi
    simp only [single_mass is x i hu hi]
    exact Rat.le_refl
  · apply total_le
    intro i hi
    simp only [single_mass is x i hu hi]
    exact Rat.le_refl


theorem entropy_merge [DecidableEq ι] (is : List ι) (x : ι → Rat) (g : ι → ι)
    (a : AtomBound h c L slack) (z : h 0 = 0)
    (hx : ∀ i ∈ is, 0 ≤ x i) (ht : total is x ≤ 1)
    (hu : is.Nodup) (hg : ∀ i ∈ is, g i ∈ is) :
    entropy is h (merge is g x) ≤ entropy is h x := by
  unfold entropy
  rw [← merge_total is is g (fun i => h (x i)) hu hg]
  apply total_le
  intro b _
  have hb := (merge_range is g x hx ht b).2
  have hn : ∀ i ∈ is, 0 ≤ if g i = b then x i else 0 := by
    intro i hi
    split
    · exact hx i hi
    · exact Rat.le_refl
  refine Rat.le_trans (split_entropy is _ a z hn hb) ?_
  apply total_le
  intro i _
  change h (if g i = b then x i else 0) ≤ if g i = b then h (x i) else 0
  split
  · exact Rat.le_refl
  · rw [z]; exact Rat.le_refl

theorem entropy_range [DecidableEq ι] (is : List ι) (x : ι → Rat) (g : ι → ι)
    (a : AtomBound h c L slack) (z : Anchors h is.length ℓ)
    (hx : ∀ i ∈ is, 0 ≤ x i) (ht : total is x = 1)
    (hu : is.Nodup) (hg : ∀ i ∈ is, g i ∈ is) :
    0 ≤ entropy is h (merge is g x) ∧ entropy is h (merge is g x) ≤ ℓ := by
  have hm := (merge_total is is g x hu hg).trans ht
  have hb := merge_range is g x hx (by rw [ht]; exact Rat.le_refl)
  have ha := split_entropy is (merge is g x) a z.zero (fun i _ => (hb i).1)
    (by rw [hm]; exact Rat.le_refl)
  rw [hm,z.one] at ha
  obtain ⟨u,v,huv,hl⟩ := z.uniform
  have e := total_le is (fun i => h (merge is g x i)) (fun i => (ℓ-u)*merge is g x i + v)
    (fun i _ => hl _ (hb i).1 (hb i).2)
  rw [total_add,total_mul,total_const,hm] at e
  unfold entropy at *
  exact ⟨ha,by grind⟩

theorem Design.range_of_anchors {κ : Type} [DecidableEq κ] (d : Design ι κ)
    (p : Assignment ι κ) (hp : d.Admissible p) {B δ : Rat} {J : Nat}
    (a : d.Controls h B ℓ c L slack δ J) (z : Anchors h (padded d.letters).length ℓ) :
    d.Range h p ℓ := by
  intro j i hi
  obtain ⟨hx,ht⟩ := hp.2.2 i hi
  have nonneg := pad_nonneg d.letters (p.law i) hx ht
  have mass := pad_total d.letters (p.law i)
  have f := entropy_range _ _ id a.atoms z nonneg mass a.distinct (fun _ ha => ha)
  have r := entropy_range _ _ _ a.atoms z nonneg mass a.distinct (a.labels i hi j)
  have m := entropy_merge _ _ _ a.atoms z.zero nonneg (by rw [mass]; exact Rat.le_refl)
    a.distinct (a.labels i hi j)
  rw [← identity_entropy _ (pad d.letters (p.law i)) a.distinct] at m
  unfold Design.suffixH Design.finalH Design.priorH partitionH
  split <;> grind

def denominator (d b t : Nat) := max d (b+1) * 2^t

theorem denominator_pos (d b t : Nat) : 0 < denominator d b t := by
  unfold denominator
  exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide))

theorem denominator_bound (d b t n : Nat) (hn : n ≤ max d (b+1)) :
    (n : Rat)*(1/denominator d b t) ≤ delta t := by
  have h := Rat.natCast_le_natCast.mpr
    (Nat.mul_le_mul_right (2^t) hn)
  rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] at h
  have hj := Rat.natCast_pos.mpr (denominator_pos d b t)
  have ht : 0 < (2:Rat)^t := Rat.pow_pos (by decide)
  have hk : (n:Rat)*(2:Rat)^t ≤ (denominator d b t : Rat) := by
    unfold denominator
    rw [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat]
    exact h
  apply Rat.le_of_mul_le_mul_right _ hj
  rw [Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hj), Rat.mul_one]
  apply Rat.le_of_mul_le_mul_left _ ht
  unfold delta
  rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt ht), Rat.one_mul, Rat.mul_comm]
  exact hk

end Erdos838.Core
