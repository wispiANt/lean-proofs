module
public import Multipartite.Statements
public import Multipartite.Four
public import Multipartite.FourTwo
public import Multipartite.FourUpper
public import Multipartite.FourMore
public import Multipartite.All3
public import Multipartite.All4

@[expose] public section
namespace Gap.Four

theorem two : Exact 2 6 :=
  ⟨fun G => Bound.upper G (by decide), Two.exampleGraph, Two.cost⟩

theorem tripartite : ThreeParts :=
  ⟨Fast.upper3, exampleGraph, cost⟩

theorem many (k : ℕ) (hk : 4 ≤ k) : Exact k 4 :=
  ⟨extend_bound (by decide) hk (by decide) Fast.upper4,many_lower k hk⟩

theorem row : FourRow := ⟨two, tripartite, many⟩
end Gap.Four
