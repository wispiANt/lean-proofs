module

public import EH26.DenseOrder

/-! Empirical entropy depends only on the partition of the census,
also for finite evaluator precision and alphabets with unused names. -/

@[expose] public section
namespace EH26.Dense
open Erdos838.Core EH25.Geo EH25.Opt EH25.Opt.Log
variable {X A B : Type} [DecidableEq A] [DecidableEq B]

omit [DecidableEq B] in
theorem rows (xs : List X) (as : List A) (a : X → A) (m : Nat)
    (nd : as.Nodup) (cover : ∀ x ∈ xs, a x ∈ as) :
    H xs as a m = total xs (fun x => atom m (law xs a (a x)) / freq xs a (a x)) := by
  rw [group xs as a nd cover (fun j => atom m (law xs a j) / freq xs a j)]
  apply Compress.total_eq
  intro i _
  by_cases e : freq xs a i = 0
  · simp [law,e,atom,Rat.div_def]
  · rw [Rat.mul_comm,Rat.div_mul_cancel e]

theorem rename (xs : List X) (as : List A) (bs : List B) (a : X → A) (b : X → B)
    (m : Nat) (na : as.Nodup) (nb : bs.Nodup)
    (ca : ∀ x ∈ xs, a x ∈ as) (cb : ∀ x ∈ xs, b x ∈ bs)
    (part : ∀ x ∈ xs, ∀ y ∈ xs, a x = a y ↔ b x = b y) :
    H xs as a m = H xs bs b m := by
  rw [rows xs as a m na ca,rows xs bs b m nb cb]
  apply Compress.total_eq
  intro x hx
  have e : freq xs a (a x) = freq xs b (b x) := by
    apply Compress.total_eq
    intro y hy
    simp [part y hy x hx]
  rw [law,law,e]

omit [DecidableEq B] in
theorem single (xs : List X) (as : List A) (a : X → A) (m : Nat)
    (nd : as.Nodup) (cover : ∀ x ∈ xs, a x ∈ as)
    (part : ∀ x ∈ xs, ∀ y ∈ xs, a x = a y) :
    H xs as a m = 0 := by
  rw [rows xs as a m nd cover,Compress.total_eq (g:=fun _ => 0) (by
    intro x hx
    have e : freq xs a (a x) = xs.length := by
      unfold freq merge
      rw [Compress.total_eq (g:=fun _ => 1)
        (fun y hy => if_pos (part y hy x hx)),total_const,Rat.mul_one]
    have h := Rat.ne_of_gt (Rat.natCast_pos.mpr (List.length_pos_of_mem hx))
    rw [law,e,show (xs.length:Rat)/xs.length = 1 from Rat.mul_inv_cancel _ h]
    simp [atom,series_one,Rat.div_def]),total_const,Rat.mul_zero]

variable {k : Nat} (xs : List X) (a : X → Option Nat)
    (hx : 0 < xs.length) (ca : ∀ x ∈ xs, a x ∈ padded (Extract.letters k))

def weights (j : Nat) := law xs a (some j)

include hx ca in
theorem normalized :
    law xs a none + total (Extract.letters k) (weights xs a) = 1 := by
  have u := group xs _ a (Extract.distinct k) ca (fun _ => 1)
  simp only [total_const,Rat.mul_one] at u
  have h : total (padded (Extract.letters k)) (law xs a) = 1 := by
    unfold law
    simp only [Rat.div_def]
    rw [total_right,← u]
    exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hx))
  rw [padded,total,← total_map,List.map_map,total_map] at h
  exact h

include hx ca in
theorem pad_weights : pad (Extract.letters k) (weights xs a) = law xs a := by
  funext v
  cases v with
  | none =>
    have := normalized xs a hx ca
    rw [pad]
    grind
  | some j => rfl

theorem off {j : Nat} (h : ∀ x ∈ xs, a x ≠ some j) : weights xs a j = 0 := by
  unfold weights law freq merge
  rw [Compress.total_eq (g:=fun _ => 0)
    (fun x hx => if_neg (h x hx)),total_const,Rat.mul_zero]
  simp [Rat.div_def]

include hx ca in
theorem valid : Law (Extract.letters k) (weights xs a) := by
  have := normalized xs a hx ca
  have := (law_range xs a hx none).1
  refine ⟨fun j _ => (law_range xs a hx (some j)).1,by grind,?_⟩
  intro j hj
  apply off
  intro x h e
  have t := ca x h
  rw [e] at t
  exact hj (by simpa [padded] using t)

include hx ca in
theorem partition (g : Option Nat → Option Nat) (m : Nat) :
    partitionH (Extract.letters k) (padded (Extract.letters k)) g (atom m) (weights xs a) =
    H xs (padded (Extract.letters k)) (g ∘ a) m := by
  rw [partitionH,pad_weights xs a hx ca,law_merge _ _ _ _ (Extract.distinct k) ca]
  rfl

end EH26.Dense
