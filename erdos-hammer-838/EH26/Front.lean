module

public import EH26.Halves

/-! The lattice path argument encoded by crossing heights. -/

@[expose] public section
namespace EH26.Splice
open Erdos838.Geometry

abbrev Ranks := Point → Rat → Nat

def Mono (X : Ranks) := ∀ p s t, s ≤ t → X p s ≤ X p t
def Bounded (X : Ranks) (D : Nat) := ∀ p t, X p t ≤ D
def Ceiling (X Y : Ranks) (p : Point) (a b : Nat) :=
  ∀ t, a ≤ X p t → Y p t ≤ b

open Classical in
noncomputable def level (X Y : Ranks) (p : Point) (a : Nat) :=
  if h : ∃ b, Ceiling X Y p a b ∧ ∀ i, Ceiling X Y p a i → b ≤ i then h.choose else 0

theorem level_spec {X Y : Ranks} {D : Nat} (h : Bounded Y D) (p : Point) (a : Nat) :
    Ceiling X Y p a (level X Y p a) ∧ ∀ i, Ceiling X Y p a i → level X Y p a ≤ i := by
  have m := Geo.least (P:=Ceiling X Y p a) ⟨D,fun t _ => h p t⟩
  rw [level,dif_pos m]
  exact m.choose_spec

def flipRank (X : Ranks) : Ranks := fun p t => X p (-t)

noncomputable def profile (X Y : Ranks) (s q : Nat) (u : Point) :=
  (List.range q).map fun i => level X Y u (i*s)

theorem limit_gap {X Y : Ranks} {s q D : Nat} (mx : Mono X) (my : Mono (flipRank Y))
    (bx : Bounded X D) (by' : Bounded Y D) (hs : 0 < s) (hq : D < q*s)
    {u v : Point} (ag : profile X Y s q u = profile X Y s q v)
    {t : Rat} (gain : Y u t < Y v t) : X v t < X u t + s := by
  apply Classical.byContradiction
  intro no
  let i := X u t / s + 1
  have w : X u t < i*s := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ _ hs
  have h : i*s ≤ X v t := by
    have a := Nat.div_mul_le_self (X u t) s
    unfold i
    rw [Nat.succ_mul]
    omega
  have j : i < q := by
    apply Nat.lt_of_mul_lt_mul_right (a:=s)
    have := bx v t
    omega
  have e : level X Y u (i*s) = level X Y v (i*s) := by
    unfold profile at ag
    exact List.map_inj_left.mp ag i (List.mem_range.mpr j)
  have a := (level_spec (X:=X) by' v (i*s)).1 t h
  rw [← e] at a
  have b := (level_spec (X:=X) by' u (i*s)).2 (Y u t) (by
    intro r hr
    have l : t ≤ r := by
      apply Classical.byContradiction
      intro ht
      have := mx u r t (by grind)
      omega
    have m := my u (-r) (-t) (by grind)
    unfold flipRank at m
    rw [show - -r = r by grind,show - -t = t by grind] at m
    exact m)
  omega

def words (D : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | q+1 => (List.range D).flatMap fun a => (words D q).map (a :: ·)

theorem word_count (D q : Nat) : (words D q).length = D^q := by
  induction q with
  | zero => simp [words]
  | succ q ih =>
    have e (l : List Nat) : (l.flatMap fun a => (words D q).map (a :: ·)).length =
        l.length * D^q := by
      induction l <;> simp [*,Nat.succ_mul,Nat.add_comm]
    rw [words,e,List.length_range,Nat.pow_succ,Nat.mul_comm]

theorem word_mem {D : Nat} (l : List Nat) (h : ∀ x ∈ l, x < D) :
    l ∈ words D l.length := by
  induction l with
  | nil => simp [words]
  | cons a l ih =>
    rw [List.length_cons,words]
    exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (h a (by simp)),
      List.mem_map.mpr ⟨l,ih (fun x hx => h x (by simp [hx])),rfl⟩⟩

theorem prof_mem {X Y : Ranks} {D : Nat} (h : Bounded Y D) (s q : Nat) (p : Point) :
    profile X Y s q p ∈ words (D+1) q := by
  have w := word_mem (D:=D+1) (profile X Y s q p) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.lt_succ_of_le ((level_spec h p _).2 D (fun t _ => h p t)))
  simpa only [profile,List.length_map,List.length_range] using w

end EH26.Splice
