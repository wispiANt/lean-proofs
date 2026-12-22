module

public import EH25.GeoPacket

/-!
Double the weight of each representative that strictly splits the
current packet. The final estimate is exponential and exact.
-/

@[expose] public section
namespace EH25.Geo.Cutting
open Erdos838.Geometry
open Erdos838.Core

variable {X : Type}

theorem complement {ys xs : List X} (sub : ys.Sublist xs) :
    ∃ zs, zs.Sublist xs ∧ xs.Perm (ys++zs) := by
  induction sub with
  | slnil => exact ⟨[],.slnil,.nil⟩
  | cons a _ ih =>
    obtain ⟨zs,h,e⟩ := ih
    exact ⟨a::zs,.cons_cons _ h,(e.cons a).trans List.perm_middle.symm⟩
  | cons_cons a _ ih =>
    obtain ⟨zs,h,e⟩ := ih
    exact ⟨zs,.cons _ h,e.cons a⟩

theorem total_perm (w : X → Rat) {xs ys : List X} (e : xs.Perm ys) :
    total xs w = total ys w := by
  induction e with
  | nil => rfl
  | cons a _ h => rw [total,total,h]
  | swap => simp only [total];grind
  | trans _ _ h k => exact h.trans k

theorem pair_size (xs : List X) : (pairs xs).length = xs.length*xs.length :=
  grid_len xs xs Prod.mk

def double (ys : List Point) (w : Line → Rat) (f : Line) :=
  w f + if cuts ys f then w f else 0

def hits (ps : List (List Point)) (f : Line) :=
  (ps.filter fun ys => cuts ys f).length

theorem hit_step (ys : List Point) (ps : List (List Point)) (w : Line → Rat) (f : Line) :
    w f * (2:Rat)^(hits (ys::ps) f) = double ys w f * (2:Rat)^(hits ps f) := by
  unfold hits double
  rw [List.filter_cons]
  split
  · rw [List.length_cons,Rat.pow_succ];grind
  · grind

theorem item_le {x : X} {xs : List X} {w : X → Rat} (p : ∀ y ∈ xs, 0 ≤ w y) (m : x ∈ xs) :
    w x ≤ total xs w := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    have z := p y (by simp)
    have q : ∀ u ∈ ys, 0 ≤ w u := fun u h => p u (by simp [h])
    rw [total]
    rcases List.mem_cons.mp m with rfl|h
    · have := total_nonneg ys w q; grind
    · have := ih q h;grind

theorem packets (fs : List Line) (xs : List Point) (w : Line → Rat) (μ : Point → Rat)
    (ε T : Rat) (s h : Nat) (ne : fs ≠ []) (p : ∀ f ∈ fs, 0 < w f)
    (he : 0 ≤ ε) (ue : ε ≤ 1) (ht : 0 < T)
    (room : (1-ε)^s*((pairs xs).length:Rat) < 1)
    (light : ∀ x ∈ xs, 0 ≤ μ x ∧ μ x ≤ T) (strict : Strict fs xs) (gen : Generators xs h) :
    ∃ ps : List (List Point), ∃ zs,
      xs.Perm (ps.flatten++zs) ∧
      total zs μ ≤ (((s+1)*(s+1):Nat):Rat)*T ∧
      (∀ ys ∈ ps, T ≤ total ys μ ∧ total ys μ ≤ 2*T) ∧
      (ps.length:Rat)*T ≤ total xs μ ∧
      ∀ f ∈ fs, w f * (2:Rat)^(hits ps f) ≤ (1+h*ε)^ps.length * total fs w := by
  generalize size : xs.length = n
  induction n using Nat.strongRecOn generalizing xs w with
  | ind n ih =>
    by_cases small : total xs μ ≤ (((s+1)*(s+1):Nat):Rat)*T
    · refine ⟨[],xs,by simp,small,by simp,?_,?_⟩
      · have := total_nonneg xs μ (fun x hx => (light x hx).1)
        simpa using this
      · intro f hf
        have e := item_le (fun y hy => Rat.le_of_lt (p y hy)) hf
        simpa [hits] using e
    obtain ⟨ys,sub,a,b,c⟩ := packet fs xs w μ ε T s h ne p he ue ht room
      (Rat.not_le.mp small) (fun x hx => (light x hx).2) strict gen
    obtain ⟨zs,tail,perm⟩ := complement sub
    have len : zs.length < xs.length := by
      have e := perm.length_eq
      rw [List.length_append] at e
      have z : ys ≠ [] := by intro e;rw [e,total] at a;grind
      have q := List.length_pos_iff.mpr z
      omega
    have less := Nat.mul_le_mul (Nat.le_of_lt len) (Nat.le_of_lt len)
    have newroom : (1-ε)^s*((pairs zs).length:Rat) < 1 := by
      have v := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr less)
        (Rat.pow_nonneg (n:=s) (show 0 ≤ 1-ε by grind))
      rw [pair_size] at room ⊢
      grind
    have newp : ∀ f ∈ fs, 0 < double ys w f := by
      intro f hf
      have := p f hf
      unfold double
      split <;> grind
    obtain ⟨ps,left,arrange,lim,good,cap,cost⟩ := ih zs.length (by omega) zs (double ys w) newp
      newroom (fun x hx => light x (tail.subset hx))
      (fun f hf x hx => strict f hf x (tail.subset hx))
      (fun us u => gen us (u.trans tail)) rfl
    refine ⟨ys::ps,left,?_,lim,?_,?_,?_⟩
    · rw [List.flatten_cons,List.append_assoc]
      exact perm.trans (arrange.append_left ys)
    · intro us hu
      rcases List.mem_cons.mp hu with rfl|q
      · exact ⟨a,b⟩
      · exact good us q
    · rw [List.length_cons,Rat.natCast_add,total_perm μ perm,total_append]
      grind
    · intro f hf
      have price : total fs (double ys w) ≤ (1+(h:Rat)*ε)*total fs w := by
        unfold double
        rw [total_add]
        unfold charged at c
        grind
      have nn := Rat.mul_nonneg (Rat.natCast_nonneg (a:=h)) he
      have next := Rat.mul_le_mul_of_nonneg_left price
        (Rat.pow_nonneg (n:=ps.length) (show 0 ≤ 1+(h:Rat)*ε by grind))
      rw [hit_step,List.length_cons,Rat.pow_succ,Rat.mul_assoc]
      exact Rat.le_trans (cost f hf) next

end EH25.Geo.Cutting
