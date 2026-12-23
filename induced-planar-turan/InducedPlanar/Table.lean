module

public import InducedPlanar.Replay

@[expose] public section

namespace Replay

def entry (n src i : Nat) := (src >>> (32*n*i)) &&& (bit (32*n) - 1)

def Span (ctx : Context) (src lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∃ rims w,
    check ctx.n (entry ctx.n src i) rims w ctx.count ctx.targets = true

theorem single (src i : Nat) {n g count targets w : Nat} {rims : List (List Nat)}
    (h : check n g rims w count targets = true) (he : entry n src i = g) :
    Span ⟨n,count,targets⟩ src i (i+1) := by
  intro j hj hj'
  have : j = i := by omega
  subst j
  exact ⟨rims,w,he.symm ▸ h⟩

theorem combine {ctx : Context} {src a b c : Nat}
    (h : Span ctx src a b) (k : Span ctx src b c) : Span ctx src a c := by
  intro i ha hc
  exact if h' : i < b then h i ha h' else k i (by omega) hc

def Listed (n size table g : Nat) := ∃ i, i < size ∧ entry n table i = g

/-- Each target table must be the source table of the following level. -/
inductive Cascade : Nat → Nat → Nat → Prop
  | stop : Cascade 20 0 0
  | step {n src size count targets}
      (checked : Span ⟨n,count,targets⟩ src 0 size)
      (next : Cascade (n+1) count targets) : Cascade n size src

def tetrahedron : Nat := 0x70000000b0000000d0000000e

end Replay
