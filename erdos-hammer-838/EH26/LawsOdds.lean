module

public import EH26.RegisterReady

/-! Reassembling binary questions into an ordered finite split. -/

@[expose] public section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process
variable {X : Type}

def pool (ts : List (Test X)) (xs : List X) (x : X) :=
  xs.filter fun y => Process.agrees ts x y

theorem pool_mem (ts : List (Test X)) {xs : List X} {x : X} (hx : x ∈ xs) :
    x ∈ pool ts xs x :=
  List.mem_filter.mpr ⟨hx,by simp [Process.agrees]⟩

theorem pool_pos (ts : List (Test X)) {xs : List X} {x : X} (hx : x ∈ xs) :
    0 < (pool ts xs x).length := List.length_pos_of_mem (pool_mem ts hx)

theorem pool_append (ts us : List (Test X)) (xs : List X) (x : X) :
    pool (ts++us) xs x = pool us (pool ts xs x) x := by
  simp only [pool,List.filter_filter,Process.agrees,List.all_append]
  congr 1
  funext y
  exact Bool.and_comm ..

theorem odds_cons (t : Test X) (ts : List (Test X)) (xs : List X)
    (h : 0 < xs.length) (x : X) (hx : x ∈ xs) :
    odds (t::ts) xs h x =
    (if t.branch then ((pool [t] xs x).length:Rat) / xs.length else 1) *
      odds ts (pool [t] xs x) (pool_pos _ hx) x := by
  let l := xs.filter t.take
  let r := xs.filter fun y => !t.take y
  have len : (l.length:Rat) + r.length = xs.length := by
    simpa only [total_const,Rat.mul_one] using split_total xs t.take (fun _ => 1)
  have zr : ¬0 < r.length → (l.length:Rat) = xs.length := by
    intro hn
    rw [show r.length = 0 by omega,Rat.natCast_ofNat,Rat.add_zero] at len
    exact len
  have unit : (xs.length:Rat) / xs.length = 1 := by
    rw [Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr h))]
  rw [odds]
  by_cases e : t.take x = true
  · have u : pool [t] xs x = l := by simp [pool,Process.agrees,e,l]
    have p := pool_pos [t] hx
    rw [u] at p
    rw [dif_pos p]
    by_cases a : 0 < r.length
    · rw [dif_pos a,if_pos e]
      simp only [coin,u]
      rw [len]
    · rw [dif_neg a]; simp only [u,zr a,unit,ite_self,Rat.one_mul]; rfl
  · have u : pool [t] xs x = r := by simp [pool,Process.agrees,Bool.eq_false_iff.mpr e,r]
    have p := pool_pos [t] hx
    rw [u] at p
    by_cases a : 0 < l.length
    · rw [dif_pos a,dif_pos p,if_neg e]
      simp only [coin,u]
      rw [len]
    · have er : r = xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        simp only [Bool.not_eq_true']
        apply Bool.eq_false_iff.mpr
        intro he
        exact a (List.length_pos_of_mem (List.mem_filter.mpr ⟨hy,he⟩))
      rw [dif_neg a]; simp only [u,er,unit,ite_self,Rat.one_mul]

theorem odds_append (ts us : List (Test X)) (xs : List X) (h : 0 < xs.length)
    (x : X) (hx : x ∈ xs) :
    odds (ts++us) xs h x = odds ts xs h x * odds us (pool ts xs x) (pool_pos _ hx) x := by
  induction ts generalizing xs with
  | nil => simp [odds,pool,Process.agrees,show xs.filter (fun _ => true) = xs from List.filter_eq_self.mpr (by simp)]
  | cons t ts ih =>
    rw [List.cons_append,odds_cons _ _ _ _ _ hx,odds_cons t ts _ _ _ hx,
      ih _ _ (pool_mem [t] hx),Rat.mul_assoc]
    have eq : pool (t::ts) xs x = pool ts (pool [t] xs x) x := pool_append [t] ts _ _
    simp only [eq]

theorem odds_uniform (ts : List (Test X)) (b : Bool) (u : ∀ t ∈ ts, t.branch = b)
    (xs : List X) (h : 0 < xs.length) (x : X) (hx : x ∈ xs) :
    odds ts xs h x = if b then ((pool ts xs x).length:Rat)/xs.length else 1 := by
  induction ts generalizing xs with
  | nil =>
    have unit : (xs.length:Rat) / xs.length = 1 := by
      rw [Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr h))]
    simp [odds,pool,Process.agrees,show xs.filter (fun _ => true) = xs from List.filter_eq_self.mpr (by simp),unit]
  | cons t ts ih =>
    have eq : pool (t::ts) xs x = pool ts (pool [t] xs x) x := pool_append [t] ts _ _
    rw [odds_cons _ _ _ _ _ hx,u _ List.mem_cons_self,
      ih (fun j hj => u _ (List.mem_cons_of_mem t hj)) _ _ (pool_mem [t] hx),eq]
    cases b
    · simp
    · simp only [if_true]
      have := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (pool_pos [t] hx)))
      simp only [Rat.div_def]
      grind

def tests (xs : List X) (b : Bool) (a : X → Nat) : List (Test X) :=
  xs.map fun y => ⟨fun z => decide (a z ≤ a y), b⟩

theorem reads (xs : List X) (b : Bool) (a : X → Nat) {x y : X} (hx : x ∈ xs) (hy : y ∈ xs) :
    Process.agrees (tests xs b a) x y = true ↔ a y = a x := by
  simp only [Process.agrees,tests,List.all_map,List.all_eq_true,Function.comp_apply,beq_iff_eq,
    decide_eq_decide]
  constructor
  · intro u
    exact Nat.le_antisymm ((u x hx).mp (Nat.le_refl _)) ((u y hy).mpr (Nat.le_refl _))
  · intro e z _
    rw [e]

theorem branch_odds (pre : List (Test X)) (xs : List X) (h : 0 < xs.length)
    (x : X) (hx : x ∈ xs) (b : Bool) (a : X → Nat) :
    odds (pre++tests xs b a) xs h x = odds pre xs h x *
      (if b then ((pool (pre++tests xs b a) xs x).length:Rat)/(pool pre xs x).length else 1) := by
  rw [odds_append _ _ _ _ _ hx,odds_uniform _ b _ _ _ _ (pool_mem _ hx),pool_append]
  intro t ht
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp ht
  rfl

end EH26.Laws
