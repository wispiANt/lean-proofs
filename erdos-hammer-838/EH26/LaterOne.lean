module

public import EH26.LaterNode

/-! A question traversed on just one side by the marks. -/

@[expose] public section
noncomputable section
namespace EH26.Later
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process Laws
open scoped Classical
variable {X : Type}

variable {t : Test X} {xs zs : List X} {x : X} (s : X → Bool)
    (ts : List (Test X)) (hx : 0 < xs.length)

theorem step (m : x ∈ xs) (a : x ∈ zs) (e : ∀ y ∈ zs, t.take x = t.take y) :
    weight (t::ts) xs hx s zs =
      if t.branch then
        (xs.length:Rat) * fee s zs ((pool [t] xs x).length / (xs.length:Rat)) *
        avg ts (pool [t] xs x) (pool_pos _ m) s zs
      else weight ts (pool [t] xs x) (pool_pos _ m) s zs := by
  have u (M : List X) (p : 0 < M.length) (h : (M.length:Rat) = xs.length) :
      weight ts M p s zs =
        (if t.branch then
          (xs.length:Rat) * fee s zs (M.length / (xs.length:Rat)) * avg ts M p s zs
          else weight ts M p s zs) := by
    have eq : fee s zs 1 = 1 := by simp only [fee,ite_self,prod_const,one_pow]
    split
    · rw [weight,h,Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hx)),
        eq,Rat.mul_one]
    rfl
  cases v : t.take x with
  | true =>
    have q : pool [t] xs x = L t xs := by simp [pool,L,Process.agrees,v]
    have l : 0 < (L t xs).length := List.length_pos_of_mem (List.mem_filter.mpr ⟨m,v⟩)
    simp only [q]
    by_cases r : 0 < (R t xs).length
    · cases b : t.branch with
      | false =>
        rw [draw s ts hx b l r,zero _ _ r a (by simp [R,v]),Rat.add_zero]; simp
      | true =>
        have i : L t zs = zs := List.filter_eq_self.mpr fun y hy => (e y hy).symm.trans v
        have j : R t zs = [] := List.filter_eq_nil_iff.mpr (fun y hy => by rw [← e y hy,v]; decide)
        simp only [weight,split s ts hx b l r,i,j,empty,fee,prod,Rat.mul_one,if_true,
          Rat.mul_assoc]
    have h := lengths t xs
    rw [show (R t xs).length = 0 by omega,Rat.natCast_ofNat,Rat.add_zero] at h
    apply Eq.trans _ (u _ l h)
    unfold weight avg
    rw [compile,dif_pos l,dif_neg r,← h]
  | false =>
    have q : pool [t] xs x = R t xs := by simp [pool,R,Process.agrees,v]
    have r : 0 < (R t xs).length := List.length_pos_of_mem (List.mem_filter.mpr ⟨m,by simp [v]⟩)
    simp only [q]
    by_cases l : 0 < (L t xs).length
    · cases b : t.branch with
      | false =>
        rw [draw s ts hx b l r,zero _ _ _ a (by simp [L,v]),Rat.zero_add]; simp
      | true =>
        have i : R t zs = zs := List.filter_eq_self.mpr fun y hy => by rw [← e y hy,v]; rfl
        have j : L t zs = [] := List.filter_eq_nil_iff.mpr (fun y hy => by rw [← e y hy,v]; decide)
        simp only [weight,split s ts hx b l r,i,j,empty,fee,prod,Rat.one_mul,Rat.mul_one,if_true,
          Rat.mul_assoc]
    have h : R t xs = xs := by
      apply List.filter_eq_self.mpr
      intro y hy
      simp only [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr (fun g => l (List.length_pos_of_mem (List.mem_filter.mpr ⟨hy,g⟩)))
    simp only [h]
    apply Eq.trans _ (u _ hx rfl)
    unfold weight avg
    rw [compile,dif_neg l]

theorem draw_block (ss : List (Test X)) (br : ∀ t ∈ ss, t.branch = false)
    (m : x ∈ xs) (a : x ∈ zs) (e : ∀ y ∈ zs, Process.agrees ss x y = true) :
    weight (ss++ts) xs hx s zs =
      weight ts (pool ss xs x) (pool_pos ss m) s zs := by
  induction ss generalizing xs with
  | nil =>
    have h : pool [] xs x = xs := List.filter_eq_self.mpr (fun _ _ => rfl)
    simp only [List.nil_append,h]
  | cons t ss ih =>
    simp only [Process.agrees,List.all_cons,Bool.and_eq_true,beq_iff_eq] at e
    rw [List.cons_append,step _ _ _ m a (fun y hy => (e y hy).1),
      if_neg (by simp [br _ List.mem_cons_self])]
    have u : pool (t::ss) xs x = pool ss (pool [t] xs x) x := pool_append [t] ss xs x
    simp only [u]
    exact ih (pool_pos _ m) (fun _ ht => br _ (List.mem_cons_of_mem _ ht))
      (pool_mem _ m) (fun y hy => (e y hy).2)

theorem draw_zero (ss : List (Test X)) (br : ∀ t ∈ ss, t.branch = false)
    (m : x ∈ xs) (a : x ∈ zs) {y : X} (b : y ∈ zs) (e : Process.agrees ss x y ≠ true) :
    weight (ss++ts) xs hx s zs = 0 := by
  induction ss generalizing xs with
  | nil => exact False.elim (e rfl)
  | cons t ss ih =>
    rw [List.cons_append]
    by_cases u : ∀ z ∈ zs, t.take x = t.take z
    · rw [step _ _ _ m a u,if_neg (by simp [br _ List.mem_cons_self])]
      exact ih (pool_pos _ m) (fun _ ht => br _ (List.mem_cons_of_mem _ ht))
        (pool_mem _ m) (fun w => e ((agree_append [t] ss x y).mpr
          ⟨by simp [Process.agrees,u y b],w⟩))
    obtain ⟨z,hz,n⟩ : ∃ z ∈ zs, t.take x ≠ t.take z := Classical.not_forall.mp u |>.imp fun z j => by
      exact Classical.byContradiction fun hm => j fun h => Classical.byContradiction fun r => hm ⟨h,r⟩
    cases f : t.take x with
    | true => exact apart s _ hx a hz (br _ List.mem_cons_self) f (by grind)
    | false => exact apart s _ hx hz a (br _ List.mem_cons_self) (by grind) f

end EH26.Later
