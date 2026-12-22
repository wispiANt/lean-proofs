module

public import EH25.GeoSlot

/-!
A finite alternative to specifying sampled arrangement triangles.
Greedily hit heavy separating pairs. Inside each resulting sign class
a packet with h generating vertices has splitting weight ≤ h ε times
the total weight, by comparing the generators to a fixed anchor.
-/

@[expose] public section
namespace EH25.Geo.Cutting
open Erdos838.Core

variable {X R : Type}

def charged (rs : List R) (w : R → Rat) (test : R → Bool) :=
  total rs (fun r => if test r then w r else 0)

theorem pick (rs : List R) (w f : R → Rat) (a : Rat) (nz : rs ≠ [])
    (p : ∀ r ∈ rs, 0 < w r)
    (bound : total rs (fun r => w r * f r) ≤ a*total rs w) :
    ∃ r ∈ rs, f r ≤ a := by
  apply Classical.byContradiction
  intro no
  have strict (us : List R) (sub : ∀ r ∈ us, r ∈ rs) (ne : us ≠ []) :
      a * total us w < total us (fun r => w r*f r) := by
    induction us with
    | nil => contradiction
    | cons r us ih =>
      have hr := sub r (by simp)
      have h := Rat.mul_lt_mul_of_pos_left
        (Rat.not_le.mp (show ¬ f r ≤ a from fun e => no ⟨r,hr,e⟩)) (p _ hr)
      rw [total,total]
      by_cases e : us = []
      · subst us; rw [total,total]; grind
      · specialize ih (fun t ht => sub t (by simp [ht])) e
        grind
  exact Rat.not_lt.mpr bound (strict rs (fun _ h => h) nz)

theorem hit (rs : List R) (xs : List X) (w : R → Rat) (test : X → R → Bool)
    (ε : Rat) (nz : rs ≠ []) (p : ∀ r ∈ rs, 0 < w r)
    (heavy : ∀ x ∈ xs, ε*total rs w ≤ charged rs w (test x)) :
    ∃ r ∈ rs, ((xs.filter fun x => !test x r).length:Rat) ≤ (1-ε)*xs.length := by
  let f := fun x r => if !test x r then w r else (0:Rat)
  have one (x : X) (hx : x ∈ xs) : total rs (f x) ≤ (1-ε)*total rs w := by
    have eq : total rs (f x) + charged rs w (test x) = total rs w := by
      unfold charged
      rw [← total_add]
      apply total_eq
      intro r _
      unfold f
      cases test x r <;> simp <;> grind
    have := heavy x hx
    grind
  apply pick rs w (fun r => ((xs.filter fun x => !test x r).length:Rat)) _ nz p
  have e : total rs (fun r => w r * ((xs.filter fun x => !test x r).length:Rat)) =
      total xs (fun x => total rs (f x)) := by
    rw [total_swap xs rs f]
    apply total_eq
    intro r _
    rw [← indicator, ← total_mul]
    apply total_eq
    intro x _
    unfold f
    split <;> simp
  rw [e]
  have h := total_mono_bound xs _ _ one
  grind

/-- A greedy hitting list, with an explicit bound on the number missed. -/
theorem cover (rs : List R) (xs : List X) (w : R → Rat) (test : X → R → Bool)
    (ε : Rat) (nz : rs ≠ []) (p : ∀ r ∈ rs, 0 < w r) (hε : ε ≤ 1)
    (heavy : ∀ x ∈ xs, ε*total rs w ≤ charged rs w (test x)) (s : Nat) :
    ∃ us : List R, us.length = s ∧ (∀ r ∈ us, r ∈ rs) ∧ ∃ missed : List X,
      (missed.length:Rat) ≤ (1-ε)^s*xs.length ∧
      ∀ x ∈ xs, (∀ r ∈ us, test x r = false) → x ∈ missed := by
  induction s generalizing xs with
  | zero => exact ⟨[],rfl,by simp,xs,by rw [Rat.pow_zero,Rat.one_mul];exact Rat.le_refl,
      fun _ h _ => h⟩
  | succ s ih =>
    obtain ⟨r,hr,le⟩ := hit rs xs w test ε nz p heavy
    obtain ⟨us,size,sub,miss,small,all⟩ := ih (xs.filter fun x => !test x r)
      (fun x hx => heavy x (List.mem_filter.mp hx).1)
    refine ⟨r::us,by simp [size],by grind,miss,?_,?_⟩
    · have u := Rat.mul_le_mul_of_nonneg_left le
        (Rat.pow_nonneg (n:=s) (show 0 ≤ 1-ε by grind))
      rw [Rat.pow_succ,Rat.mul_assoc]
      exact Rat.le_trans small u
    · intro x hx e
      apply all x (List.mem_filter.mpr ⟨hx,by simp [e r (by simp)]⟩)
      exact fun y hy => e y (by simp [hy])

def pairs (xs : List X) := xs.flatMap fun x => xs.map (Prod.mk x)

def differs (side : R → X → Bool) (p : X × X) (r : R) :=
  side r p.1 != side r p.2

/-- For any finite set of weighted dichotomies and any finite population,
every pair in a common sampled sign class has small separation weight. -/
theorem pairs_cover (rs : List R) (xs : List X) (w : R → Rat) (side : R → X → Bool)
    (ε : Rat) (nz : rs ≠ []) (p : ∀ r ∈ rs, 0 < w r) (hε : ε ≤ 1) (s : Nat)
    (room : (1-ε)^s*((pairs xs).length:Rat) < 1) :
    ∃ us : List R, us.length = s ∧ (∀ r ∈ us, r ∈ rs) ∧
      ∀ x ∈ xs, ∀ y ∈ xs, (∀ r ∈ us, side r x = side r y) →
      charged rs w (differs side (x,y)) ≤ ε*total rs w := by
  let bad := (pairs xs).filter fun z => decide (ε*total rs w ≤ charged rs w (differs side z))
  have heavy : ∀ z ∈ bad, ε*total rs w ≤ charged rs w (differs side z) :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  obtain ⟨us,size,sub,miss,small,all⟩ := cover rs bad w (differs side) ε nz p hε heavy s
  refine ⟨us,size,sub,?_⟩
  intro x hx y hy eq
  apply Classical.byContradiction
  intro no
  have badxy : (x,y) ∈ bad := List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩,
     decide_eq_true (Rat.le_of_lt (Rat.not_le.mp no))⟩
  have hm := all (x,y) badxy (fun r hr => by simp [differs,eq r hr])
  have one := Rat.natCast_le_natCast.mpr
    (show 1 ≤ miss.length from List.length_pos_of_mem hm)
  have le : bad.length ≤ (pairs xs).length := List.length_filter_le _ _
  have bound := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr le)
    (Rat.pow_nonneg (n:=s) (show 0 ≤ 1-ε by grind))
  have t := Rat.le_trans one (Rat.le_trans small bound)
  grind

/-- Weighted union bound. -/
theorem union (rs : List R) (xs : List X) (w : R → Rat)
    (event : R → Bool) (test : X → R → Bool)
    (p : ∀ r ∈ rs, 0 ≤ w r)
    (spec : ∀ r ∈ rs, event r → ∃ x ∈ xs, test x r) :
    charged rs w event ≤ total xs (fun x => charged rs w (test x)) := by
  unfold charged
  rw [total_swap xs rs (fun x r => if test x r then w r else 0)]
  apply total_le
  intro r hr
  have z := p r hr
  induction xs with
  | nil =>
    have n : ¬event r := fun e => by simpa using spec r hr e
    rw [if_neg n,total]
    exact Rat.le_refl
  | cons x xs ih =>
    rw [total]
    have rest : 0 ≤ total xs (fun x => if test x r then w r else 0) := by
      apply total_nonneg
      intro y _
      split <;> grind
    split
    · rename_i e
      obtain ⟨y,hy,t⟩ := spec r hr e
      rcases List.mem_cons.mp hy with rfl|hy
      · rw [if_pos t];grind
      · have h : w r ≤ total xs (fun y => if test y r then w r else 0) := by
          have q : 1 ≤ (xs.filter (fun x => test x r)).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hy,t⟩)
          have u := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr q) z
          rw [← indicator, ← total_right] at u
          have v : total xs (fun x => (if test x r then (1:Rat) else 0)*w r) ≤
              total xs (fun x => if test x r then w r else 0) := by
            apply total_le
            intro y _
            split <;> simp <;> exact Rat.le_refl
          simpa using Rat.le_trans u v
        split <;> grind
    · split <;> grind

end EH25.Geo.Cutting
