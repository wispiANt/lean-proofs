module

public import EH26.ObserveDense

/-! Binary tree instants are indexed separately by band. Each stage uses
one ordinary answer, regardless of which bands the auxiliary tree selects. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}


structure Stage (P : Posterior F) where
  Y : Type
  C : Channel P Y
  active : Nat
  cell : Nat → Point → Nat
  aux : Nat → Point → Law Nat
  localLaw : ∀ r x, x ∈ P.xs → ∀ y ∈ P.xs, cell r x = cell r y → aux r x = aux r y
  cross : ∀ r x, x ∈ P.xs → ∀ y ∈ P.xs, ∀ j, Occurs (aux r x) j → Occurs (aux r y) j →
    cell r x < cell r y → x.x < y.x ∧ F.edge x y = r
  prior : ∀ a, Occurs C.publicLaw a → ∀ r x, x ∈ (C.update a).xs →
    ∀ y ∈ (C.update a).xs, F.edge x y = r → cell r x = cell r y

namespace Stage

def plain (P : Posterior F) (f : Point → X) : Stage P where
  Y := X
  C := ask P f
  active := F.q
  cell _ _ := 0
  aux _ _ := point 0
  localLaw := by intros; rfl
  cross := by intros; omega
  prior := by intros; rfl

variable {i t : Nat}

theorem square_eq (ht : 0 < t) {x y} (hx : x ∈ P.xs) (hy : y ∈ P.xs)
    (h : Chains.cellNum (t:=t) (P.square t i x) = Chains.cellNum (t:=t) (P.square t i y)) :
    P.square t i x = P.square t i y := by
  have a := (P.range hx ht (i+1)).1
  have b := (P.range hy ht (i+1)).1
  simp only [Chains.cellNum,Posterior.square,Prod.mk.injEq] at h ⊢
  rcases Nat.lt_trichotomy (P.bin t i x) (P.bin t i y) with e|e|e
  · have w := Nat.mul_le_mul_left (t+1) (Nat.succ_le_of_lt e)
    rw [Nat.mul_succ] at w; omega
  · rw [e] at h; omega
  have w := Nat.mul_le_mul_left (t+1) (Nat.succ_le_of_lt e)
  rw [Nat.mul_succ] at w; omega

def observe (A : Dense P t i) : Stage P where
  Y := Dense.Answer
  C := A.channel
  active := i
  cell r x := if r = i then Chains.cellNum (t:=t) (P.square t i x) else 0
  aux r x := if r = i then A.draws (P.square t i x) else point 0
  localLaw := by
    intro r x hx y hy h
    by_cases e : r = i
    · simp only [if_pos e] at h ⊢
      rw [square_eq A.grid hx hy h]
    simp [e]
  cross := by
    intro r x hx y hy j a b h
    by_cases e : r = i
    · subst r
      simp only at a b h
      exact A.cross hx hy a b h
    simp [e] at h
  prior := by
    intro a ha r x hx y hy edge
    by_cases e : r = i
    · subst i
      rw [A.same ha hx hy edge]
    simp [e]

variable (S : Stage P)

def name (a : S.Y) := S.C.options.idxOf a

def read (i : Nat) := S.C.options[i]?

def law := image S.C.publicLaw S.name

def after (i : Nat) := match S.read i with
  | some a => S.C.update a
  | none => P

def extra (i : Nat) := match S.read i with
  | some a => S.C.mass a
  | none => 1

theorem decode {a : S.Y} (h : Occurs S.C.publicLaw a) :
    S.read (S.name a) = some a := lookup (S.C.valid h).1

theorem next {a : S.Y} (h : Occurs S.C.publicLaw a) :
    S.after (S.name a) = S.C.update a := by rw [after,S.decode h]

theorem range {j} (h : Occurs S.law j) :
    (S.after j).xs.Sublist P.xs ∧ 0 < S.extra j ∧ S.extra j ≤ 1 := by
  obtain ⟨a,m,rfl⟩ := (in_image ..).mp h
  rw [S.next m,extra,S.decode m]
  exact ⟨S.C.sub m,(S.C.valid m).2⟩

theorem factor {j} (h : Occurs S.law j) {x} (hx : x ∈ (S.after j).xs) :
    (S.after j).μ x * S.extra j * S.C.width x = P.μ x := by
  obtain ⟨a,m,rfl⟩ := (in_image ..).mp h
  rw [S.next m] at hx
  rw [S.next m,extra,S.decode m]
  exact S.C.ratio m hx

theorem persist {j} (h : Occurs S.law j) {r x y} (hx : x ∈ (S.after j).xs)
    (hy : y ∈ (S.after j).xs) (e : F.edge x y = r) : S.cell r x = S.cell r y := by
  obtain ⟨a,m,rfl⟩ := (in_image ..).mp h
  rw [S.next m] at hx hy
  exact S.prior _ m _ _ hx _ hy e

theorem mean (g : Posterior F → Rat) :
    S.law.mean (fun j => g (S.after j)) = S.C.publicLaw.mean (fun a => g (S.C.update a)) := by
  rw [law,mean_image]
  exact congr_mean _ fun _ h => congrArg g (S.next h)

theorem marginal (f : Point → Rat) : S.law.mean (fun j => (S.after j).avg f) = P.avg f :=
  (S.mean (fun Q => Q.avg f)).trans (S.C.marginal f)

end Stage
end EH26.Observe
