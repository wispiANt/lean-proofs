module

public import EH26.LaterBook

/-! Exchange the marked count with the two finite tree laws.
The old score must recognize every marked record on its support. -/

@[expose] public section
noncomputable section
namespace EH26.Later
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process Laws
open scoped Classical
variable {X : Type}

variable {ρ D : Rat} {B : Nat} {Q : Record X → Prop} {xs : List X}

theorem shrink {n m : Nat} (p : 0 ≤ ρ) (u : ρ ≤ 1) (h : n ≤ m) : ρ^m ≤ ρ^n := by
  have a := pow_mono p u (m-n)
  rw [one_pow] at a
  have b := Rat.mul_le_mul_of_nonneg_left a (Rat.pow_nonneg p (n:=n))
  rwa [← pow_add,Nat.add_sub_of_le h,Rat.mul_one] at b

theorem expand {n m : Nat} (p : 1 ≤ D) (h : n ≤ m) : D^n ≤ D^m := by
  have a := pow_mono (by decide) p (m-n)
  rw [one_pow] at a
  have b := Rat.mul_le_mul_of_nonneg_left a (Rat.pow_nonneg (show 0 ≤ D by grind) (n:=n))
  rwa [← pow_add,Nat.add_sub_of_le h,Rat.mul_one] at b

theorem old_point {T : Law X} {r : Record X} {f : X → Rat}
    (nn : ∀ y, 0 ≤ f y) (hit : 1 ≤ f r.1) :
    marks (pick r.1) (entries r) T ≤ T.mean f := by
  have b := prod_le r.2 (mark (pick r.1) T) (fun _ => 1)
    (fun y _ => ⟨Rat.le_trans (mark_le (pick r.1) T y).1 (mark_le (pick r.1) T y).2.1,(mark_le (pick r.1) T y).2.2⟩)
  rw [prod_const,one_pow] at b
  have q := Rat.mul_le_mul_of_nonneg_left b (range T r.1).1
  rw [Rat.mul_one] at q
  rw [marks,entries,prod,show mark (pick r.1) T r.1 = mass T r.1 by simp [mark,pick]]
  apply Rat.le_trans q
  apply mono
  intro y _
  split
  · rename_i e; rw [e]; exact hit
  exact nn _

def fresh (T : Law X) (r : Record X) := marks (fun _ => true) (entries r) T
def past (T : Law X) (r : Record X) := marks (pick r.1) (entries r) T

theorem old_count (T : Law X) (f : X → Rat) (nnf : ∀ y, 0 ≤ f y)
    (small : T.atoms.length ≤ B)
    (len : ∀ r, Q r → (entries r).length ≤ B)
    (hit : ∀ r, Q r → (∀ y ∈ entries r, Occurs T y) → 1 ≤ f r.1) :
    total (book xs B Q) (past T) ≤ (budget B:Rat)*T.mean f := by
  have p : 0 ≤ T.mean f := by
    conv => lhs; rw [← T.constant 0]
    exact mono T (fun _ _ => nnf _)
  apply bounded (ys:=T.atoms.map Prod.fst) p (by simpa) len
  · intro r q e
    apply old_point nnf (hit r q _)
    intro y m
    obtain ⟨⟨z,a⟩,h,rfl⟩ := List.mem_map.mp (e m)
    exact ⟨a,h⟩
  intro r h
  apply Classical.byContradiction
  intro b
  apply h
  intro y m
  have a : Occurs T y := Classical.byContradiction fun z =>
    b (missing (pick r.1) T y _ m z)
  obtain ⟨_,a⟩ := a
  exact List.mem_map.mpr ⟨_,a,rfl⟩

theorem new_count (T : Law X) (e : Bool) (p : 0 ≤ ρ) (u : ρ ≤ 1)
    (len : ∀ r, Q r → (entries r).length ≤ B)
    (sub : ∀ r, Q r → entries r ⊆ xs)
    (w : e → ∃ r, Q r ∧ ∀ y ∈ entries r, ρ ≤ mass T y) :
    ρ^B * flag e ≤ total (book xs B Q) (fresh T) := by
  unfold flag
  split
  · rename_i h
    obtain ⟨r,q,m⟩ := w h
    rw [Rat.mul_one]
    apply Rat.le_trans _ (one_le (member (len r q) (sub r q) q) (f:=fresh T) (fun _ => nn ..))
    apply Rat.le_trans (shrink p u (len r q))
    rw [← prod_const]
    exact prod_le (entries r) _ _ fun y hy => ⟨p,m y hy⟩
  rw [Rat.mul_zero]
  exact total_nonneg _ _ fun _ _ => nn ..

theorem transfer (N O : Law (Law X)) (f : Law X → X → Rat) (e : Law X → Bool)
    (p : 0 ≤ ρ) (u : ρ ≤ 1) (v : 1 ≤ D)
    (nnf : ∀ T y, 0 ≤ f T y)
    (small : ∀ T, Occurs O T → T.atoms.length ≤ B)
    (len : ∀ r, Q r → (entries r).length ≤ B)
    (sub : ∀ r, Q r → entries r ⊆ xs)
    (w : ∀ T, Occurs N T → e T → ∃ r, Q r ∧ ∀ y ∈ entries r, ρ ≤ mass T y)
    (hit : ∀ T r, Q r → (∀ y ∈ entries r, Occurs T y) → 1 ≤ f T r.1)
    (compare : ∀ r, Q r → N.mean (fun T => fresh T r) ≤
      D^((entries r).length-1) * O.mean (fun T => past T r)) :
    ρ^B * Dense.charge N e ≤ D^B * ((budget B:Rat) * O.mean (fun T => T.mean (f T))) := by
  have m := mono N (fun T h => new_count T (e T) p u len sub (w T h))
  have n := mono O (fun T h => old_count (xs:=xs) T (f T) (nnf T) (small T h) len (hit T))
  rw [Law.scale,sum_mean] at m
  rw [Law.scale,sum_mean] at n
  apply Rat.le_trans m
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left n (Rat.pow_nonneg (by grind)))
  rw [← total_mul]
  apply total_le
  intro r hr
  have q := valid hr
  apply Rat.le_trans (compare r q)
  apply Rat.mul_le_mul_of_nonneg_right (expand v (Nat.le_trans (Nat.sub_le ..) (len r q)))
  conv => lhs; rw [← O.constant 0]
  exact mono O fun _ _ => nn ..

end EH26.Later
