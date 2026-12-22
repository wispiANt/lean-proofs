module

public import EH26.RegisterLaw

/-! Rational enclosures for −log₂ x. Limits are taken only in the
auxiliary series index. The resulting conclusions are closed rational
inequalities at a fixed entropy precision. -/

@[expose] public section
namespace EH26.Registers
open Erdos838.Core EH25.Geo EH25.Opt EH25.Opt.Log

def Box (x a e : Rat) := ∃ f, Reads x 1 f ∧ ∃ N : Nat, ∀ n ≥ N, a-e ≤ f n ∧ f n ≤ a+e

namespace Box
variable {x y a b e d : Rat}

theorem one : Box 1 0 0 := by
  refine ⟨fun _ => 0,⟨by decide,Rat.le_refl,by decide,Same.eq ?_⟩,0,?_⟩
  · intro n _
    simp [series_one]
  · intro n _
    grind

theorem half : Box (1/2) 1 0 := by
  refine ⟨fun _ => 1,⟨by decide +kernel,by decide +kernel,by decide,Same.eq ?_⟩,0,?_⟩
  · intro n _
    rfl
  · intro n _
    grind

theorem mul (u : Box x a e) (v : Box y b d) : Box (x*y) (a+b) (e+d) := by
  obtain ⟨f,h,N,hf⟩ := u
  obtain ⟨g,k,M,hg⟩ := v
  have p := h.relation
  have q := k.relation
  simp only [Rat.one_mul] at p q
  refine ⟨fun n => f n+g n,⟨Rat.mul_pos h.lo k.lo,?_,by decide,?_⟩,N+M,?_⟩
  · have := mul_le h.hi k.hi (Rat.le_of_lt k.lo) (by decide)
    simpa using this
  · simp only [Rat.one_mul,Rat.add_mul]
    exact (product_same h.lo h.hi k.lo k.hi).trans (p.add q)
  · intro n hn
    have := hf n (by omega)
    have := hg n (by omega)
    grind

theorem pow (u : Box x a e) (r : Nat) : Box (x^r) (r*a) (r*e) := by
  induction r with
  | zero => simpa using one
  | succ r ih =>
    rw [Rat.pow_succ,Rat.natCast_add,Rat.natCast_ofNat,Rat.add_mul,Rat.add_mul,Rat.one_mul,Rat.one_mul]
    exact ih.mul u

theorem product {I : Type} (is : List I) (x a e : I → Rat)
    (h : ∀ i ∈ is, Box (x i) (a i) (e i)) :
    Box (prod is x) (total is a) (total is e) := by
  induction is with
  | nil => exact one
  | cons i is ih => exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

theorem compare (u : Box x a e) (v : Box y b d) (le : x ≤ y) : b-d ≤ a+e := by
  obtain ⟨f,h,N,hf⟩ := u
  obtain ⟨g,k,M,hg⟩ := v
  have p := h.relation
  have q := k.relation
  simp only [Rat.one_mul] at p q
  have r := q.2.trans ((order (Rat.le_of_lt h.lo) k.hi le).trans p.1)
  have z := norm_limit r (N+M+1) (b-d-(a+e)) (by
    intro n hn
    have w := Rat.mul_le_mul_of_nonneg_right
      (show b-d-(a+e) ≤ g n - f n by
        have := hf n (by omega)
        have := hg n (by omega)
        grind) (Rat.le_of_lt (norm_pos n (by omega)))
    grind)
  grind

theorem loss (u : Box x a e) (v : Box y b d) {r bits : Nat}
    (bound : y^r ≤ x^r * (2:Rat)^bits) :
    (r:Rat)*(a-b) ≤ (bits:Rat) + r*(e+d) := by
  have t := Rat.mul_le_mul_of_nonneg_right bound
    (Rat.pow_nonneg (n:=bits) (show 0 ≤ (1/2:Rat) by decide +kernel))
  rw [Rat.mul_assoc,← pow_mul,show (2:Rat)*(1/2)=1 by decide +kernel,one_pow,Rat.mul_one] at t
  have := ((v.pow r).mul (half.pow bits)).compare (u.pow r) t
  grind

/-- The alphabet error here is paid on the bounded tree partitions,
independent of the size of the underlying trajectory list. -/
theorem slot {T X : Type} {ts : List T} {rows : T → List X} {a b : T → X → Nat} {N m : Nat}
    (s : Extract.Slot ts rows a b N) (hm : 0 < m) :
    Box (prod ts (fun t => like (rows t) (a t) (b t)))
      ((N:Rat)*total ts (s.units m)) (ts.length*s.error m) := by
  refine ⟨_,s.reads,m,?_⟩
  intro n hn
  have l := total_le ts (fun t => (N:Rat)*s.units m t-s.error m)
    (fun t => (N:Rat)*s.units n t) (fun t ht => (s.stable hm hn t ht).1)
  have r := total_le ts (fun t => (N:Rat)*s.units n t)
    (fun t => (N:Rat)*s.units m t+s.error m) (fun t ht => (s.stable hm hn t ht).2)
  rw [total_sub,total_mul,total_const] at l
  rw [total_add,total_mul _ _ (s.units m),total_const] at r
  exact ⟨l,r⟩

end Box
end EH26.Registers
