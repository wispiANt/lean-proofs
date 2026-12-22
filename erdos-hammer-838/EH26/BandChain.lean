module

public import EH26.BandDisplace
public import EH26.BandObservation

/-! The empirical displacement theorem. The same transport can
be used for every chain that contributes occurrences of a given
label and exponent, including every pattern of discarded positions. -/

@[expose] public section
namespace EH26.Band
open Erdos838.Geometry
open EH25.Opt (cap)

theorem Fits.subset {α : Type} {xs ys : List α} (h : Fits xs ys) : xs ⊆ ys := by
  obtain ⟨_,s,p⟩ := h
  exact fun _ hx => p.subset (s.subset hx)

namespace Posterior
variable {k d : Nat} {F : Frame k d} (P : Posterior F)
variable {i t T R U : Nat} {es : List Entry}

def FromChain (t i : Nat) (e : Entry) :=
  ∃ ys : List Point, ys ⊆ P.xs ∧ ys.Pairwise (P.Separated t i) ∧
    e.1 ∈ ys ∧ e.2 = P.priority ys t i e.1

def Preserves (t T i : Nat) (zs : List Transfer) :=
  ∀ ys : List Point, ys ⊆ P.xs → ys.Pairwise (P.Separated t i) →
  ∀ vs : List Transfer, vs ⊆ zs → (vs.map (fun z => z.1.1)).Sublist ys →
    (∀ z ∈ vs, z.1.2 = P.priority ys t i z.1.1) →
    (vs.map (fun z => P.square T i z.2)).Pairwise Strict

theorem displacement (origin : ∀ e ∈ es, P.FromChain t i e)
    (dom : P.Dominated (es.map Prod.fst) (T*U))
    (light : ∀ z ∈ P.xs, 2*(T:Rat)*P.μ z ≤ 1)
    (pu : 0 < U) (pt : 0 < t) (pr : 4 ≤ R)
    (fine : T = t * R^(cap k+1)) (hi : i < F.q) :
    ∃ zs : List Transfer, Fits (zs.map Prod.fst) es ∧ Fits (zs.map Prod.snd) (es.map Prod.fst) ∧
      P.Dominated (zs.map Prod.snd) (T*U) ∧
      P.Preserves t T i zs ∧
      (R:Rat)*((es.length:Rat) - zs.length) ≤ (((cap k+1)^2:Nat):Rat)*(11*((T*U:Nat):Rat)) := by
  have sub : es.map Prod.fst ⊆ P.xs := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,s,_,m,_⟩ := origin e he
    exact s m
  have sizes (e) (he : e ∈ es) : e.2 ≤ cap k := by
    obtain ⟨ys,s,h,m,w⟩ := origin e he
    rw [w]
    exact Nat.le_trans (P.priority_le m t i).2
      (P.length_bound hi s (h.imp (fun {_ _} a => a.1)))
  obtain ⟨zs,l,r,h,dropped⟩ := P.displace sub dom light pu pt pr fine hi sizes
  refine ⟨zs,l,r,fun f nn => Rat.le_trans (r.total_le _ (fun _ m => nn _ (sub m))) (dom f nn),
    ?_,dropped⟩
  intro ys s chain vs sv old eq
  have orig (z) (hz : z ∈ vs) : z.1.1 ∈ ys :=
    old.subset (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have new (z) (hz : z ∈ vs) : z.2 ∈ P.xs :=
    sub (r.subset (List.mem_map.mpr ⟨z,sv hz,rfl⟩))
  have good (z) (hz : z ∈ vs) :
      ∀ a ∈ [i,i+1], P.Moved t T a R (P.priority ys t i z.1.1) z.1.1 z.2 := by
    rw [← eq _ hz]; exact h z (sv hz)
  have pos : 0 < T := by rw [fine]; exact Nat.mul_pos pt (Nat.pow_pos (by omega))
  have mul : t ∣ T := ⟨_,fine⟩
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp (chain.sublist old))
  intro a b ha hb sep
  exact P.strict_shift pt pos mul pr (s (orig _ ha)) (s (orig _ hb)) (new _ ha) (new _ hb)
    (orig _ ha) (orig _ hb) sep (good _ ha) (good _ hb)

end Posterior
end EH26.Band
