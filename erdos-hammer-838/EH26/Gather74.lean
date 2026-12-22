module

public import EH26.Column67Signs

/-! Finite sums over symbol names. One cleared row per original
entry, read in two ordered groups whose leading terms agree, gives equal
linear types on the whole list of entries. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Gather74
open Std Lean.Grind Linear Group54 Describe60 MixedForms66 Column67
open Sweep.Scalar.Field.Uni
open scoped Classical
variable {J U G M : Type} [IntModule G] [IntModule M]

theorem agg_add (js : List J) (f g : J → G) :
    aggregate js (fun j => f j + g j) = aggregate js f + aggregate js g := by
  induction js with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons j js ih =>
    change _ + aggregate js _ = (_ + aggregate js _) + (_ + aggregate js _)
    rw [ih]; grind

theorem agg_scale (js : List J) (f : J → G) (n : Nat) :
    aggregate js (fun j => n • f j) = n • aggregate js f := by
  induction js with
  | nil => exact (NatModule.nsmul_zero _).symm
  | cons j js ih =>
    change _ + aggregate js _ = n • (_ + aggregate js _)
    rw [ih,NatModule.nsmul_add]

theorem agg_congr {js : List J} {f g : J → G} (h : ∀ j ∈ js, f j = g j) :
    aggregate js f = aggregate js g := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change _ + aggregate js _ = _ + aggregate js _
    rw [h j List.mem_cons_self,ih fun k hk => h k (List.mem_cons_of_mem _ hk)]

theorem agg_zero {js : List J} {f : J → G} (h : ∀ j ∈ js, f j = 0) : aggregate js f = 0 := by
  rw [agg_congr h]
  induction js with
  | nil => rfl
  | cons j js ih =>
    exact (AddCommMonoid.zero_add _).trans (ih fun k hk => h k (List.mem_cons_of_mem _ hk))

theorem agg_map (us : List U) (r : U → J) (f : J → G) :
    aggregate (us.map r) f = aggregate us (fun u => f (r u)) := by
  simp only [aggregate,List.foldr_map]

theorem agg_spike {js : List J} (nd : js.Nodup) (j : J) (y : G) :
    aggregate js (fun k => if k = j then y else 0) = if j ∈ js then y else 0 := by
  induction js with
  | nil => simp [aggregate]
  | cons a js ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    change (if a = j then y else 0) + aggregate js _ = _
    rw [ih tail]
    by_cases e : a = j
    · subst a; simp [out,AddCommMonoid.add_zero]
    simp [e,Ne.symm e,AddCommMonoid.zero_add]

/-- Only the names in the image of `r` contribute. -/
theorem collapse {js : List J} (nd : js.Nodup) (us : List U) (ud : us.Nodup) (r : U → J)
    (inj : ∀ u v, r u = r v → u = v) (mem : ∀ u ∈ us, r u ∈ js) (f : J → G)
    (zero : ∀ j ∈ js, (∀ u ∈ us, r u ≠ j) → f j = 0) :
    aggregate js f = aggregate us (fun u => f (r u)) := by
  induction us generalizing f with
  | nil => exact agg_zero fun j hj => zero j hj (by simp)
  | cons u us ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp ud
    let g := fun j => if j = r u then 0 else f j
    have split : aggregate js f =
        aggregate js (fun j => if j = r u then f (r u) else 0) + aggregate js g := by
      rw [← agg_add]
      apply agg_congr
      intro j _
      unfold g
      by_cases e : j = r u
      · simp [e,AddCommMonoid.add_zero]
      simp [e,AddCommMonoid.zero_add]
    rw [split,agg_spike nd,if_pos (mem u List.mem_cons_self),
      ih tail (fun v hv => mem v (List.mem_cons_of_mem _ hv)) g ?_]
    · change _ = f (r u) + aggregate us _
      congr 1
      apply agg_congr
      intro v hv
      exact if_neg fun e => out ((inj v u e) ▸ hv)
    intro j hj h
    unfold g
    split
    · rfl
    · next ne =>
      exact zero j hj fun v hv => (List.mem_cons.mp hv).elim (fun e => e ▸ Ne.symm ne) (h v)

/-! ### Equal linear types from equal leading terms -/

inductive Twin {X Y : Type} (P : X → Y → Prop) : List X → List Y → Prop where
  | nil : Twin P [] []
  | cons {x y xs ys} : P x y → Twin P xs ys → Twin P (x::xs) (y::ys)

namespace Twin
variable {X Y I : Type} {P : X → Y → Prop}

theorem append {a c : List X} {b d : List Y} (h : Twin P a b) (k : Twin P c d) :
    Twin P (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact k
  | cons h _ ih => exact .cons h ih

theorem flat (is : List I) (f : I → List X) (g : I → List Y)
    (h : ∀ i ∈ is, Twin P (f i) (g i)) : Twin P (is.flatMap f) (is.flatMap g) := by
  induction is with
  | nil => exact .nil
  | cons i is ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (h i List.mem_cons_self).append (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- Entry by entry, with the second list generated from positions. -/
theorem range (xs : List X) (g : Nat → Y) (h : ∀ i (hi : i < xs.length), P xs[i] (g i)) :
    Twin P xs ((List.range xs.length).map g) := by
  induction xs generalizing g with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    exact .cons (h 0 (by simp)) (ih (g ∘ Nat.succ) fun i hi => h (i+1) (by simpa using hi))

end Twin

/-- A single cleared row describes both entries. -/
def Both (js : List J) (V : J → List G) (W : J → List M) (x : G) (y : M) :=
  ∃ k : Nat, 0 < k ∧ ∃ c : J → Row, eval js V c = k • x ∧ eval js W c = k • y

theorem reads {js : List J} {V : J → List G} {W : J → List M} {X : List G} {Y : List M}
    (h : Twin (Both js V W) X Y) : ∃ cs, Reads js V cs X ∧ Reads js W cs Y := by
  induction h with
  | nil => exact ⟨[],.nil _ _,.nil _ _⟩
  | cons h _ ih =>
    obtain ⟨k,hk,c,a,b⟩ := h
    obtain ⟨cs,u,v⟩ := ih
    exact ⟨(k,c)::cs,u.cons hk a,v.cons hk b⟩

variable [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]
  [LE M] [LT M] [LawfulOrderLT M] [IsLinearOrder M] [OrderedAdd M]

theorem negative_iff (x : G) : x < 0 ↔ polarity x = some false := by
  unfold polarity
  split
  · next e => simp [e,Preorder.lt_irrefl]
  · next e => split <;> simp <;> grind

theorem types {js : List J} {V : J → List G} {W : J → List M} {X : List G} {Y : List M}
    (h : Twin (Both js V W) X Y)
    (lead : ∀ c : J → Row, polarity (eval js V c) = polarity (eval js W c)) :
    cone X = cone Y := by
  obtain ⟨cs,u,v⟩ := reads h
  funext p
  obtain ⟨pos,a⟩ := u.2 p
  have b := (v.2 p).2
  have e := lead (clear p cs).2
  rw [a,b,polarity_scale pos,polarity_scale pos] at e
  exact propext ((negative_iff _).trans (Iff.trans (by rw [e]) (negative_iff _).symm))

/-- The leading-term rule with separation needed only below a term that
survives. -/
theorem leading (js : List J) (x : J → G) (a : J → R)
    (sep : js.Pairwise fun i j => x i ≠ 0 → Tiny (magnitude (x j)) (magnitude (x i)))
    (ok : ∀ j ∈ js, polarity (a j) = polarity (x j)) :
    first js a = polarity (aggregate js x) := by
  induction js with
  | nil => simp [first,aggregate,polarity]
  | cons i js ih =>
    obtain ⟨less,tail⟩ := List.pairwise_cons.mp sep
    have next := ih tail fun j hj => ok j (List.mem_cons_of_mem i hj)
    change (polarity (a i)).or (first js a) = polarity (x i + aggregate js x)
    rw [ok i List.mem_cons_self]
    by_cases z : x i = 0
    · rw [z,AddCommMonoid.zero_add,next]
      simp [polarity]
    have pos : 0 < magnitude (x i) := by unfold magnitude; split <;> grind
    rw [leading_sign (tiny_all pos fun j hj => less j hj z)]
    simp [polarity,z]

end EH26.Frame.Gather74
