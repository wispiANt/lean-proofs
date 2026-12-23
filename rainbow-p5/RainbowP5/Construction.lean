module

public import RainbowP5.Upper
public import RainbowP5.Balance

@[expose] public section
namespace RainbowP5
open Lean.Grind Std OrderedRing Incidence
attribute [local instance] Semiring.natCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {V : Type}

def Rounded (k : R) (m : Nat) := scale k m ≤ 1 ∧ 1 < scale k (m+1)

theorem rounding {r k : R} {n : Nat} (hk : 0 ≤ k) (hp : 0 ≤ r)
    (hn : scale k n = 3+r) : ∃ m, 3*m ≤ n ∧ Rounded k m := by
  have aux (j : Nat) (h : 1 < scale k j) : ∃ m, Rounded k m := by
    induction j with
    | zero => unfold scale at h; grind
    | succ j ih =>
      by_cases e : scale k j ≤ 1
      · exact ⟨j,e,h⟩
      · exact ih (by grind)
  obtain ⟨m,hm⟩ := aux n (by grind)
  refine ⟨m,?_,hm⟩
  by_cases h : n < 3*m
  · have lt := scale_mono hk h
    rw [Nat.succ_eq_add_one,scale_add,scaledConst] at lt
    have := hm.1
    have eq : scale k 1 = k := by unfold scale; grind
    have kn : 0 < k := by
      by_cases e : k = 0
      · rw [e] at hn; unfold scale at hn; grind
      grind
    grind
  omega

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem unitScale (k : R) : scale k 1 = k := by unfold scale; grind

theorem roundedSizes {k r : R} {n m : Nat} (hk : 0 ≤ k)
    (hn : scale k n = 3+r) (hm : 3*m ≤ n) (round : Rounded k m) :
    0 ≤ scale k m ∧ scale k m ≤ 1 ∧ 1 ≤ scale k m+k ∧
    r ≤ scale k (n-3*m) ∧ scale k (n-3*m) ≤ r+3*k ∧ scale k (n-3*m) ≤ 3+r := by
  obtain ⟨h1,h2⟩ := round
  rw [scale_add,unitScale] at h2
  have eq := congrArg (scale k) (Nat.sub_add_cancel hm)
  rw [scale_add,scaledConst,hn] at eq
  have := scale_nn hk m
  grind

theorem linearError {k r : R} {n : Nat} (hk : 0 ≤ k) (hr : r ≤ 3)
    (hn : scale k n = 3+r) : scale (k^2) n ≤ 6*k := by
  have := mul_nonneg hk (show 0 ≤ 3-r by grind)
  have eq : scale (k^2) n = k*(3+r) := by rw [← hn]; unfold scale; grind
  grind

theorem figureEstimate {k r : R} (hk : 0 ≤ k) (hr : r^2 = 8) (hp : 0 ≤ r)
    (l : List V) (hl : l.Nodup) (hn : scale k l.length = 3+r)
    (m : Nat) (hm : 3*m ≤ l.length) (round : Rounded k m)
    (u : V → Color) (hu : ∀ i, groupSize l u i = sizes l.length m i) (c : Color) :
    9 ≤ scale (k^2) ((figure u).ordered l c) + 24*k ∧
    scale (k^2) ((figure u).ordered l c) ≤ 9 + 27*k := by
  have hb := sqrtBounds hr hp
  have r3 : r ≤ 3 := by grind
  have sp := sidePartition l u
  rw [hu,show sizes l.length m 0 = l.length-3*m by rfl] at sp
  have side : sideSize l u = 3*m := by omega
  have cnt := figureCounts l hl u c
  have err := linearError hk r3 hn
  have hkk : 0 ≤ k^2 := by have := mul_nonneg hk hk; grind
  obtain ⟨hnm,hu1,hl1,hlb,hub,hnb⟩ := roundedSizes hk hn hm round
  have ml := mul_nonneg (show 0 ≤ 1-scale k m by grind) (show 0 ≤ 1+scale k m by grind)
  have mu := mul_nonneg hnm hnm
  have lb : 1 ≤ scale k m ^ 2 + 2*k := by
    have := mul_nonneg (show 0 ≤ 1-scale k m by grind) (show 0 ≤ 1-scale k m by grind)
    grind
  by_cases e : c = 0
  · simp only [if_pos e,side,Nat.pow_two] at cnt
    have hh := congrArg (scale (k^2)) cnt
    rw [scale_add,scale_mul k (3*m) (3*m),scaledConst k] at hh
    have := scale_mono hkk hm
    have := scale_nn hkk (3*m)
    grind
  · simp only [if_neg e,hu,sizes,Nat.pow_two] at cnt
    have hh := congrArg (scale (k^2)) cnt
    simp only [scale_add,scale_mul] at hh
    have bl := mul_nonneg (show 0 ≤ scale k (l.length-3*m)-r by grind)
      (show 0 ≤ scale k (l.length-3*m)+r by grind)
    have bu : scale k (l.length-3*m)^2 ≤ 8+27*k := by
      have := mul_nonneg (show 0 ≤ scale k (l.length-3*m)-r by grind)
        (show 0 ≤ 9-scale k (l.length-3*m)-r by grind)
      grind
    have hh' := scale_mono hkk (show m + (l.length-3*m) ≤ l.length by omega)
    rw [scale_add] at hh'
    have := scale_nn hkk m
    have := scale_nn hkk (l.length-3*m)
    grind

theorem construction {k r : R} (hk : 0 ≤ k) (hr : r^2 = 8) (hp : 0 ≤ r)
    (l : List V) (hl : l.Nodup) (hn : scale k l.length = 3+r) :
    ∃ G : Graph V, G.Free ∧ ∀ c, 9 ≤ scale (k^2) (G.ordered l c) + 24*k := by
  obtain ⟨m,hm,hround⟩ := rounding hk hp hn
  obtain ⟨u,hu,_⟩ := balance l hl _ (sizes_total _ _ hm) (fun _ => 0)
  exact ⟨figure u,figureFree u,fun c => (figureEstimate hk hr hp l hl hn m hm hround u hu c).1⟩

end RainbowP5
