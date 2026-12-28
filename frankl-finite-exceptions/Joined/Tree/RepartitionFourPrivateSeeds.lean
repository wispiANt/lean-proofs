module

public import Joined.Tree.RepartitionSeedRestriction

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

private theorem bool_seed_pair_average {Ω : Type*} [Fintype Ω] (F : Ω → Ω → ℝ) :
    (𝔼 s : Bool → Ω, F (s false) (s true)) = 𝔼 x : Ω, 𝔼 y : Ω, F x y := by
  calc
    _ = 𝔼 p : Ω × Ω, F p.1 p.2 :=
      Fintype.expect_equiv (Equiv.boolArrowEquivProd Ω) _ _ (fun s => rfl)
    _ = _ := by rw [← univ_product_univ,expect_product]

/-- Four distinct coordinate addresses in the private seed array
give the four independent continuation choices of one pair move. -/
theorem repartition_four_private_seeds {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
    (e : Bool × Bool ↪ ι) (F : Ω → Ω → Ω → Ω → ℝ) :
    (𝔼 s : ι → Ω, F (s (e (false,false))) (s (e (false,true))) (s (e (true,false))) (s (e (true,true)))) =
      𝔼 a : Ω, 𝔼 b : Ω, 𝔼 c : Ω, 𝔼 d : Ω, F a b c d := by
  calc
    _ = 𝔼 s : (Bool × Bool) → Ω, F (s (false,false)) (s (false,true)) (s (true,false)) (s (true,true)) :=
      repartition_uniform_seed_restriction e (fun s => F (s (false,false)) (s (false,true)) (s (true,false)) (s (true,true)))
    _ = 𝔼 s : Bool → Bool → Ω, F (s false false) (s false true) (s true false) (s true true) :=
      Fintype.expect_equiv (Equiv.curry _ _ _) _ _ (fun _ => rfl)
    _ = 𝔼 x : Bool → Ω, 𝔼 y : Bool → Ω, F (x false) (x true) (y false) (y true) :=
      bool_seed_pair_average (fun x y : Bool → Ω => F (x false) (x true) (y false) (y true))
    _ = 𝔼 x : Bool → Ω, 𝔼 c : Ω, 𝔼 d : Ω, F (x false) (x true) c d :=
      expect_congr rfl fun x _ => bool_seed_pair_average (F (x false) (x true))
    _ = _ := bool_seed_pair_average (fun a b => 𝔼 c : Ω, 𝔼 d : Ω, F a b c d)

end WindowTree
