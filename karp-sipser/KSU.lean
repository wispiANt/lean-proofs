module
public import KSRandom
public import KSReduction
@[expose] public section
namespace U
variable {V : Type} [LinearOrder V]
def key (i j : V) := (min i j, max i j)
def net (s : Finset (V × V)) (i j : V) := i ≠ j ∧ key i j ∈ s
theorem key_comm (i j : V) : key i j = key j i := by simp [key,min_comm,max_comm]
theorem sym (s : Finset (V × V)) (i j : V) : net s i j → net s j i := by
  simp [net,key_comm j i,ne_comm]
theorem irr (s : Finset (V × V)) (i : V) : ¬net s i i := by simp [net]
@[simp] theorem rev_net (s : Finset (V × V)) : KS.rev (net s) = net s := by
  funext i j
  exact propext ⟨sym s j i,sym s i j⟩
end U
