module
public import HY.OddGeometry
public import HY.Stehlik

@[expose] public section
namespace HenningYeo
open Finset
variable {α : Type*} [DecidableEq α] {V : Finset α} {E : Finset (Finset α)}

namespace Odd

/-- Critical connected systems of excess one. In terms of D = 3n − 5m,
the target is 2D ≥ 45 − m. Splitting the remainder recursively allows
us to keep the potential 6n + 12m − 42t without naming the components. -/
theorem deficit (st : Stehlik α) (h : Five V E) (l : Linear E) (many : 2 ≤ E.card)
    (c : Critical V E) (con : Connected E) (tight : 2*tau V E = E.card+1)
    (small : E.card ≤ 19) :
    45 + 9*E.card ≤ 6*V.card ∧
    (17 ≤ E.card → 45 + 9*E.card = 6*V.card →
      2 ≤ (V.filter fun x => (E.filter fun f => x ∈ f).card = 1).card) := by
  induction E using Finset.strongInductionOn generalizing V with
  | _ E ih =>
    by_cases init : E.card = 3 ∨ E.card = 5
    · exact ⟨early h l init, by omega⟩
    have sev : 7 ≤ E.card := by omega
    by_cases pair : Bounded V E 2
    · have := incidence_bound h pair
      exact ⟨by omega,by omega⟩
    unfold Bounded at pair
    push Not at pair
    obtain ⟨x,xv,big⟩ := pair
    obtain ⟨F,sub,cf,cost,sz,xout⟩ := split_triple h c xv big
    have hf : Five V F := fun f ff => h f (sub ff)
    have gap : (support F).card < V.card :=
      card_lt_card ⟨(supported hf).1,fun back => xout (back xv)⟩
    have pos : F.Nonempty := by
      by_contra! empty
      rw [empty,tau_empty] at cost
      omega
    have ind : ∀ J : Finset (Finset α), J ⊆ F → Critical V J → Connected J →
        2*tau V J = J.card+1 → 2 ≤ J.card → 45 + 9*J.card ≤ 6*(support J).card := by
      intro J js cj conn d pj
      have je := Subset.trans js sub
      have lt := card_le_card js
      have hj : Five V J := fun e he => h e (je he)
      obtain ⟨sv,hs⟩ := supported hj
      have c' : Critical (support J) J := by
        intro e he
        rw [restrict_tau (V := V) (E := J.erase e)
          (fun f hf' => hs f (mem_erase.mp hf').2) sv, restrict_tau hs sv]
        exact cj e he
      have lj : Linear J := fun e he f hf' => l e (je he) f (je hf')
      rw [← restrict_tau hs sv] at d
      have ss : J ⊂ E := ⟨je,fun back => by have := card_le_card back; omega⟩
      exact (ih J ss hs lj pj c' conn d (by omega)).1
    have bulk := aggregate st hf cf pos
      (fun _ a => a.positive st h c con tight sub cf cost (by omega)) ind
    obtain ⟨le,base,_,gain,lone⟩ := bulk
    by_cases eq : F.card = tau V F
    · by_cases low : E.card = 7
      · have := seven h l sub (by omega) low (by omega)
        exact ⟨by omega,by omega⟩
      exact ⟨by omega,by omega⟩
    have lt : tau V F < F.card := by omega
    have := gain lt
    refine ⟨by omega,fun _ exactSize => ?_⟩
    exact singleton_rows h l sub (by omega) (lone lt (by omega) (by omega))

end Odd

/-- The critical inequality needed by the linear certificate. -/
theorem odd_row (h : Five V E) (l : Linear E) (many : 2 ≤ E.card)
    (c : Critical V E) (con : Connected E) (bad : 580*V.card+735*E.card ≤ 3520*tau V E) :
    42*tau V E ≤ 22*E.card+2*(V.filter fun x => (E.filter fun e => x ∈ e).card = 1).card := by
  have st : Odd.Stehlik α := fun _ _ hv cv conn _ he => stehlik hv cv conn he
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < E.card by omega)
  refine critical_row _ _ _ _ many (st V E h c con e he).1 bad ?_ ?_
  · exact fun t sm => (Odd.deficit st h l many c con t sm).1
  · intro t sz eq
    exact (Odd.deficit st h l many c con t (by omega)).2 (by omega) eq

end HenningYeo
