module

public import EH26.ExtractCollapse

/-! Transfer finite slot entropy bounds back to the integer likelihood
certificate required by EH25.Geo.Class. Only one common rounding loss
for the class is needed, even when there are many trees. -/

@[expose] public section
namespace EH26.Extract
open Erdos838.Core EH25.Opt EH25.Geo EH25.Opt.Log

variable {T X : Type}

theorem reads_product (ts : List T) (f : T → Rat) (g : T → Seq)
    (h : ∀ t ∈ ts, Reads (f t) 1 (g t)) :
    Reads (prod ts f) 1 (fun n => total ts (fun t => g t n)) := by
  induction ts with
  | nil =>
    exact ⟨by change (0:Rat) < 1; decide,Rat.le_refl,by decide,Same.eq (fun n _ => by simp [prod,total,series_one])⟩
  | cons t ts ih =>
    have a := h t (by simp)
    have b := ih (fun u hu => h u (by simp [hu]))
    have pa := a.relation
    have pb := b.relation
    simp only [Rat.one_mul] at pa pb
    refine ⟨Rat.mul_pos a.lo b.lo,Rat.le_trans (mul_le a.hi b.hi (Rat.le_of_lt b.lo) (by decide)) ?_,
      by decide,?_⟩
    · rw [Rat.one_mul]; exact Rat.le_refl
    · simp only [Rat.one_mul]
      exact ((product_same a.lo a.hi b.lo b.hi).trans (pa.add pb)).trans (Same.eq (by
        intro n _
        dsimp only [total]
        grind))

def gain (xs : List X) (as bs : List Nat) (a b : X → Nat) (m : Nat) :=
  H xs bs b m - H xs as a m

/-- Every tree has a common number of atoms in the pre-pruning law. -/
structure Slot (ts : List T) (rows : T → List X) (a b : T → X → Nat) (N : Nat) where
  as : List Nat
  bs : List Nat
  first : as.Nodup
  last : bs.Nodup
  many : 0 < N
  count : ∀ t ∈ ts, (rows t).length = N
  old : ∀ t ∈ ts, ∀ x ∈ rows t, a t x ∈ as
  new : ∀ t ∈ ts, ∀ x ∈ rows t, b t x ∈ bs
  refine : ∀ t ∈ ts, ∀ x ∈ rows t, ∀ y ∈ rows t, b t x = b t y → a t x = a t y

namespace Slot

variable {ts : List T} {rows : T → List X} {a b : T → X → Nat} {N : Nat}
  (s : Slot ts rows a b N)

def units (m : Nat) (t : T) := gain (rows t) s.as s.bs (a t) (b t) m
def error (m : Nat) := censusError N s.as.length m + censusError N s.bs.length m

theorem reads :
    Reads (prod ts (fun t => like (rows t) (a t) (b t))) 1
      (fun m => total ts (fun t => (N:Rat)*s.units m t)) := by
  apply reads_product ts _ (fun t m => (N:Rat)*s.units m t)
  intro t ht
  have r := reads_refinement (rows t) s.as s.bs (a t) (b t)
    (by rw [s.count t ht]; exact s.many) s.first s.last (s.old t ht) (s.new t ht)
    (s.refine t ht)
  rw [s.count t ht] at r
  have e (x y : Rat) : (N:Rat)*x - N*y = N*(x-y) := by grind
  simp only [e] at r
  exact r

theorem stable {m n : Nat} (hm : 0 < m) (hn : m ≤ n) (t : T) (ht : t ∈ ts) :
    (N:Rat)*s.units m t - s.error m ≤ (N:Rat)*s.units n t ∧
    (N:Rat)*s.units n t ≤ (N:Rat)*s.units m t + s.error m := by
  have pos : 0 < (rows t).length := by rw [s.count t ht]; exact s.many
  have u := H_cauchy _ s.as (a t) pos hm hn
  have v := H_cauchy _ s.bs (b t) pos hm hn
  rw [s.count t ht] at u v
  unfold error units gain
  grind

theorem certificate {m bits : Nat} (hm : 0 < m)
    (room : (N:Rat)*total ts (s.units m) + ts.length*s.error m < bits) :
    1 ≤ prod ts (fun t => like (rows t) (a t) (b t)) * (2:Rat)^bits := by
  let x := prod ts (fun t => like (rows t) (a t) (b t))
  let w := (N:Rat)*total ts (s.units m)
  let e := ts.length*s.error m
  have bound := (s.reads.test 1 bits m (w-e) (w+e) (by
    intro n hn
    have a := total_le ts (fun t => (N:Rat)*s.units m t - s.error m)
      (fun t => (N:Rat)*s.units n t) (fun t ht => (s.stable hm hn t ht).1)
    have b := total_le ts (fun t => (N:Rat)*s.units n t)
      (fun t => (N:Rat)*s.units m t + s.error m) (fun t ht => (s.stable hm hn t ht).2)
    rw [total_sub,total_mul,total_const] at a
    rw [total_add,total_mul _ _ (s.units m),total_const] at b
    exact ⟨a,b⟩)).1
  have h : (1/2:Rat)^bits ≤ x := by
    by_cases h : x ≤ (1/2:Rat)^bits
    · have z := bound (by rw [Rat.pow_one]; exact h)
      rw [Rat.mul_one,Rat.natCast_ofNat,Rat.one_mul] at z
      exact False.elim ((Rat.not_le.mpr room) z)
    · exact Rat.le_of_lt (Rat.not_le.mp h)
  have t := Rat.mul_le_mul_of_nonneg_right h
    (Rat.pow_nonneg (n:=bits) (show (0:Rat) ≤ 2 by decide))
  rw [← pow_mul,show (1/2:Rat)*2=1 by decide +kernel,one_pow] at t
  exact t

end Slot
end EH26.Extract
