# Run python3 generate.py > Biclique/SeedDefs.lean from the project directory.
from itertools import combinations as C
T=list(C(range(7),2))+[(i,) for i in range(7) for j in range(2)]
A=[t for t in C(range(35),4) if sorted(i for j in t for i in T[j])==list(range(7))]
print('''module
public import Biclique.Loom
@[expose] public section
namespace Biclique.Seed
open Finset
abbrev P := Fin 7
abbrev T := Fin 35
abbrev A := Fin 210
def pairs : Finset T := univ.filter (· < 21)
def priv : Finset T := univ.filter (21 ≤ ·)
def wt (t : T) : ℕ := if t < 21 then 3 else 2
abbrev V := Σ t : T, Fin (wt t)
def pts (t : T) : Finset P := #['''+ ','.join('{'+','.join(map(str,t))+'}' for t in T)+'''][t.val]'(by exact t.isLt)
def word (a : A) : Finset T := #['''+ ','.join('{'+','.join(map(str,t))+'}' for t in A)+'''][a.val]'(by exact a.isLt)
def star (i : P) := univ.filter fun t => i ∈ pts t
def Wd (S : Finset T) := (S ∩ pairs).card = 3 ∧ (S ∩ priv).card = 1 ∧ ∀ i, (S ∩ star i).card = 1
def X (x : Finset V) := ∃ S, Wd S ∧ ∀ v, v ∈ x ↔ v.1 ∈ S
def Y (x : Finset V) := ∃ i, Set.InjOn (fun v : V => v.1) ↑x ∧ x.image Sigma.fst = star i
set_option maxRecDepth 50000
set_option maxHeartbeats 0
def col (t : T) := univ.filter fun a => t ∈ word a
def apart (t u : T) := (pts t ∩ pts u).card = 0
instance (t u : T) : Decidable (apart t u) := by unfold apart; infer_instance
end Biclique.Seed''')
