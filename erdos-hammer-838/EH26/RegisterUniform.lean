module

public import EH26.RegisterJoint

/-! Uniformity in each first-register class and the count identity
needed in the branch-likelihood comparison. -/

@[expose] public section
namespace EH26.Registers.Joint
open Erdos838.Core Erdos838.Extraction EH25.Geo
variable {X I : Type} [DecidableEq I] {a : Account X I} {T : I → Type} {L : ∀ i, Law (T i)}
    {p : Pruning (X × Nat)} {q : Nat} (w : Joint a T L p q)

theorem uniform (i : I) (positive : 0 < a.weight i)
    (band : T i → Nat) (shared : ∀ t z, Occurs (w.tree i t) z → z.2 = band t)
    (f : Nat → Rat) :
    (q:Rat)*(L i).mean (f ∘ band) = total (List.range q) f := by
  have t := w.disintegrate i (fun z => f z.2)
  have e (t : T i) : (w.tree i t).mean (fun z => f z.2) = (f ∘ band) t := by
    rw [← (w.tree i t).constant ((f ∘ band) t)]
    apply congr_mean
    intro z hz
    exact congrArg f (shared _ _ hz)
  simp only [e,total_const] at t
  have eq : a.weight i = (part a.xs a.cls i).length := freq_len _ _ _
  apply mul_cancel_p _ positive
  rw [← eq] at t
  unfold Function.comp
  grind

private theorem delta {ys : List Nat} (u : ys.Nodup) {i : Nat} (m : i ∈ ys) :
    total ys (fun j => if j = i then 1 else 0) = 1 := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨h,n⟩ := List.nodup_cons.mp u
    rw [total]
    rcases List.mem_cons.mp m with e|m
    · subst y
      rw [if_pos rfl,total_eq _ _ (fun _ => 0)
        (fun j hj => if_neg (by intro e; subst j; contradiction)),total_const,
        Rat.mul_zero,Rat.add_zero]
    · rw [if_neg (show y ≠ i by intro e; subst y; contradiction),Rat.zero_add,ih n m]

theorem balanced (i : I) (positive : 0 < a.weight i)
    (ts : List (T i)) (nt : 0 < ts.length) (real : L i = empirical ts nt)
    (band : T i → Nat) (shared : ∀ t z, Occurs (w.tree i t) z → z.2 = band t)
    (j : Nat) (hj : j < q) :
    (q:Rat)*freq ts band j = ts.length := by
  have e := w.uniform i positive band shared (fun x => if x = j then 1 else 0)
  rw [real,empirical_mean,delta List.nodup_range (List.mem_range.mpr hj)] at e
  change (q:Rat)*((ts.length:Rat)⁻¹*freq ts band j) = 1 at e
  have h := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr nt))
  have z := congrArg ((ts.length:Rat)*·) e
  grind

/-- Each tree has N equally weighted row occurrences. On every row
the slot probability is the product of the path's branch probabilities
for this band. -/
theorem marginal {Y : Type} (i : I)
    (ts : List (T i)) (nt : 0 < ts.length) (real : L i = empirical ts nt)
    (rows : T i → List Y) (N : Nat)
    (leaf : T i → Y → X × Nat)
    (law : ∀ t ∈ ts, ∀ f : X × Nat → Rat,
      (N:Rat)*(w.tree i t).mean f = total (rows t) (fun y => f (leaf t y)))
    (charge : X → Nat → Rat) (obs : T i → Y → Rat)
    (matchRow : ∀ t ∈ ts, ∀ y ∈ rows t, obs t y = charge (leaf t y).1 (leaf t y).2)
    (f : Rat → Rat) :
    ((N*ts.length:Nat):Rat) * total (part a.xs a.cls i) (fun x =>
      total (List.range q) (fun j => f (charge x j))) =
    ((q*(part a.xs a.cls i).length:Nat):Rat) * total ts (fun t =>
      total (rows t) (fun x => f (obs t x))) := by
  let g := fun z : X × Nat => f (charge z.1 z.2)
  have d := w.disintegrate i g
  have h (t : T i) (ht : t ∈ ts) :
      total (rows t) (fun x => f (obs t x)) = (N:Rat)*(w.tree i t).mean g := by
    rw [law t ht g]
    exact total_eq _ _ _ fun y hy => congrArg f (matchRow t ht y hy)
  rw [real,empirical_mean,Account.weight,freq_len] at d
  rw [total_eq ts _ _ h,total_mul,Rat.natCast_mul,Rat.natCast_mul,← d]
  have := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr nt))
  grind

end EH26.Registers.Joint
