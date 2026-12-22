module

public import EH26.RegisterLeaves

/-! Stopping at first low register posterior. This proof is on the
empirical path population itself. In particular disjointness of stopped
cylinders is derived from chronological refinement. -/

@[expose] public section
namespace EH26.Registers
open Erdos838.Core Erdos838.Extraction EH25.Geo
variable {X J : Type}

theorem flag_nonneg (b : Bool) : 0 ≤ flag b := by unfold flag; split <;> grind

theorem union_mean (L : Law X) (js : List J) (test : J → X → Bool) (bad : X → Bool)
    (covers : ∀ x, Occurs L x → bad x → ∃ j ∈ js, test j x)
    (price : J → Rat) (bound : ∀ j ∈ js, L.mean (fun x => flag (test j x)) ≤ price j) :
    L.mean (fun x => flag (bad x)) ≤ total js price := by
  have h (x : X) (hx : Occurs L x) :
      flag (bad x) ≤ total js (fun j => flag (test j x)) := by
    have nn := total_nonneg js (fun j => flag (test j x)) (fun _ _ => flag_nonneg _)
    unfold flag
    split
    · rename_i b
      obtain ⟨j,hj,h⟩ := covers x hx b
      clear bound covers nn
      induction js with
      | nil => contradiction
      | cons k js ih =>
        rw [total]
        rcases List.mem_cons.mp hj with rfl|hj
        · have t := total_nonneg js (fun j => flag (test j x)) (fun _ _ => flag_nonneg _)
          unfold flag at t
          rw [if_pos h]
          grind
        · have p := flag_nonneg (test k x)
          unfold flag at p
          have := ih hj
          grind
    · exact nn
  have m := mono L h
  rw [sum_mean L js (fun x j => flag (test j x))] at m
  exact Rat.le_trans m (total_le _ _ _ bound)

structure Segment (X : Type) where
  reg : X → Nat
  names : List Nat
  steps : List (X → Nat)
  δ : Rat
  nn : 0 ≤ δ

namespace Segment
variable (u : Segment X) (xs : List X)

def Nested := u.steps.Pairwise fun h k =>
  ∀ x ∈ xs, ∀ y ∈ xs, k x = k y → h x = h y

def low (i : Nat) (x : X) (h : X → Nat) := decide (prob xs h u.reg x i < u.δ)
def stop (i : Nat) (x : X) := u.steps.find? (u.low xs i x)
def drop (x : X) := (u.stop xs (u.reg x) x).isSome

theorem dropped (x : X) :
    u.drop xs x ↔ ∃ h ∈ u.steps, prob xs h u.reg x (u.reg x) < u.δ := by
  simp [drop,stop,low]

theorem same {x y : X} (hx : x ∈ xs) (hy : y ∈ xs) (nest : u.Nested xs)
    {i : Nat} {h : X → Nat} (s : u.stop xs i y = some h) (e : h x = h y) :
    u.stop xs i x = some h := by
  unfold stop at *
  unfold Nested at nest
  generalize u.steps = hs at nest s ⊢
  induction hs with
  | nil => contradiction
  | cons k hs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp nest
    have hmem := List.mem_of_find?_eq_some s
    have eq : k x = k y := by
      rcases List.mem_cons.mp hmem with rfl|m
      · exact e
      · exact first _ m x hx y hy e
    have l : u.low xs i x k = u.low xs i y k := by unfold low prob; rw [eq]
    rw [List.find?_cons,l]
    rw [List.find?_cons] at s
    split at s
    · exact s
    · exact ih tail s

def cost (i : Nat) (x y : X) :=
  match u.stop xs i x with
  | none => (0:Rat)
  | some h => if h y = h x ∧ u.reg y = i then (freq xs h (h x))⁻¹ else 0

theorem cost_nn (i : Nat) (x : X) (hx : x ∈ xs) (y : X) : 0 ≤ u.cost xs i x y := by
  unfold cost
  split
  · exact Rat.le_refl
  · rename_i h _
    split
    · exact Rat.le_of_lt (Rat.inv_pos.mpr (freq_p xs h x hx))
    · exact Rat.le_refl

theorem row (i : Nat) (x : X) : total xs (u.cost xs i x) ≤ u.δ := by
  unfold cost
  cases e : u.stop xs i x with
  | none => simpa only [total_const,Rat.mul_zero] using
      (show total xs (fun _ => (0:Rat)) ≤ u.δ by rw [total_const,Rat.mul_zero]; exact u.nn)
  | some h =>
    have p : prob xs h u.reg x i < u.δ := of_decide_eq_true (show u.low xs i x h = true from List.find?_some (p:=u.low xs i x) (l:=u.steps) e)
    apply Rat.le_trans _ (Rat.le_of_lt p)
    rw [prob,Rat.div_def]
    unfold freq merge
    rw [← total_right]
    apply total_le
    intro y _
    simp only [pair,Prod.mk.injEq]
    split <;> simp [Rat.le_refl]

def hits (i : Nat) (x : X) := decide (u.reg x = i) && (u.stop xs i x).isSome

theorem column (nest : u.Nested xs) (i : Nat) (y : X) (hy : y ∈ xs) :
    flag (u.hits xs i y) ≤ total xs (fun x => u.cost xs i x y) := by
  unfold flag
  split
  · rename_i e
    obtain ⟨r,h,s⟩ := (show u.reg y = i ∧ ∃ h, u.stop xs i y = some h by
      simpa [hits,Option.isSome_iff_exists] using e)
    have p := Rat.inv_pos.mpr (freq_p xs h y hy)
    have z := Rat.mul_inv_cancel _ (Rat.ne_of_gt (freq_p xs h y hy))
    apply Rat.le_trans (b:=freq xs h (h y)*(freq xs h (h y))⁻¹) (by rw [z]; exact Rat.le_refl)
    unfold freq merge
    rw [← total_right]
    apply total_le
    intro x hx
    split
    · rename_i eq
      rw [Rat.one_mul,cost,u.same xs hx hy nest s eq]
      simp [eq,r,freq,merge,Rat.le_refl]
    · rw [Rat.zero_mul]
      exact u.cost_nn xs i x hx y
  · exact total_nonneg _ _ (fun x hx => u.cost_nn xs i x hx y)

theorem per_name (pos : 0 < xs.length) (nest : u.Nested xs) (i : Nat) :
    (empirical xs pos).mean (fun y => flag (u.hits xs i y)) ≤ u.δ := by
  have h := total_le xs _ _ (u.column xs nest i)
  rw [← total_swap xs xs (u.cost xs i)] at h
  have d := total_le xs _ (fun _ => u.δ) (fun x _ => u.row xs i x)
  rw [total_const] at d
  have e := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h d)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr pos)))
  rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr pos)),Rat.one_mul] at e
  rwa [empirical_mean]

theorem bound (pos : 0 < xs.length) (nest : u.Nested xs) (cover : ∀ x ∈ xs, u.reg x ∈ u.names) :
    (empirical xs pos).mean (fun x => flag (u.drop xs x)) ≤ (u.names.length:Rat)*u.δ := by
  rw [← total_const]
  apply union_mean _ _ (u.hits xs)
  · rintro x ⟨w,hw⟩ e
    obtain ⟨y,hy,h⟩ := List.mem_map.mp hw
    cases h
    exact ⟨_,cover _ hy,by simpa [hits,drop] using e⟩
  · exact fun i _ => u.per_name xs pos nest i

end Segment
end EH26.Registers
