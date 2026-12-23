module

public import RainbowP5.Extremal

@[expose] public section
namespace RainbowP5
open Lean.Grind Std OrderedRing Incidence
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {V : Type}

theorem distance_le (G H : Graph V) (l : List V) (j i : Color) :
    distance G H l j i ≤ l.length^2 := by
  have h : distance G H l j i ≤ square l (fun _ _ => 1) := by
    apply tally_le; intro x; apply tally_le; intro y
    unfold flag; grind
  simpa only [square,tally_const,Nat.mul_one,Nat.pow_two] using h

theorem floorRule {n m : Nat} {k r : R} (hn : scale k n = 3+r)
    (hn' : 0 < (n:R)) (h : Rounded k m) :
    (3+r)*(m:R) ≤ (n:R) ∧ (n:R) < (3+r)*((m:R)+1) := by
  obtain ⟨lo,hi⟩ := h
  have lhs := mul_le_mul_of_nonneg_left lo (show 0 ≤ (n:R) by grind)
  have rhs := mul_lt_mul_of_pos_left hi hn'
  rw [← hn]
  unfold scale at *
  grind

/-- One bound valid for all deficits. Large deficits use the trivial n²
bound. -/
theorem editBoundOfPositive (pos : ∀ a b c d : Label, 0 < coeff a b c d)
    (r : R) (hr : r^2 = 8) (hp : 0 ≤ r)
    (G : Graph V) (free : G.Free) (l : List V) (hl : l.Nodup)
    (hn : 0 < l.length) (D : R) (hd : 0 ≤ D)
    (h : ∀ c, (153-54*r)*(l.length:R)^2 ≤ (G.ordered l c:R)+D) :
    ∃ (c : Color) (m : Nat) (u : V → Color),
      ((3+r)*(m:R) ≤ (l.length:R) ∧ (l.length:R) < (3+r)*((m:R)+1)) ∧
      (∀ i, groupSize l u i = sizes l.length m i) ∧
      ∀ i, (distance G (figure u) l (other c i) i : R) ≤
        36000000*(D+144*(l.length:R)) := by
  obtain ⟨k,hk,hkn⟩ := normalizer r hp l.length hn
  have hk0 : 0 ≤ k := by grind
  have npos : 0 < (l.length:R) := by
    have := Measure.castMono (R := R) (show 1 ≤ l.length by omega)
    grind
  let e := k^2*(D+144*(l.length:R))
  have kk : 0 ≤ k^2 := by have := mul_pos hk hk; grind
  have room : k ≤ k^2*(l.length:R) := by
    have eq : k^2*(l.length:R) = k*(3+r) := by rw [← hkn]; unfold scale; grind
    have := mul_pos hk (show 0 < 2+r by grind)
    grind
  have he : 144*k ≤ e := by
    have := mul_nonneg kk hd
    unfold e; grind
  have all (c : Color) : 9+144*k ≤ scale (k^2) (G.ordered l c)+e := by
    have hh := mul_le_mul_of_nonneg_left (h c) kk
    rw [scaledDensity hr hkn] at hh
    unfold e scale
    grind
  by_cases tiny : 1000000*e ≤ 1
  · obtain ⟨c,m,u,round,hu,cost⟩ := stabilityOfPositive pos hk0 hr hp he tiny G free l hl hkn all
    refine ⟨c,m,u,floorRule hkn npos round,hu,fun i => cancelSquare hk ?_⟩
    have hh := cost i
    unfold scale at hh
    rw [show k^2*(36000000*(D+144*(l.length:R))) = 36000000*e by unfold e; grind]
    grind
  · obtain ⟨m,hm,round⟩ := rounding hk0 hp hkn
    obtain ⟨u,hu,_⟩ := balance l hl _ (sizes_total _ _ hm) (fun _ => 0)
    refine ⟨0,m,u,floorRule hkn npos round,hu,fun i => cancelSquare hk ?_⟩
    have hle := Measure.castMono (R := R) (distance_le G (figure u) l (other 0 i) i)
    rw [Nat.pow_two,Semiring.natCast_mul] at hle
    have hs := mul_le_mul_of_nonneg_left hle kk
    have hh : k^2*((l.length:R)*l.length) = (3+r)^2 := by
      rw [← hkn]; unfold scale; grind
    rw [hh] at hs
    rw [show k^2*(36000000*(D+144*(l.length:R))) = 36000000*e by unfold e; grind]
    have := sqrtBounds hr hp
    grind

end RainbowP5
