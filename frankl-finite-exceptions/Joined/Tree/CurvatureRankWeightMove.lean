module

public import Joined.Tree.CurvatureAggregateRankMove

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

private theorem curvature_move_swapped_parts {m N K g : ℕ} (z : ℤ) :
    curvatureAggregatePositions N m g K (-z) =
      ((curvatureAggregatePositions m N K g z).2,(curvatureAggregatePositions m N K g z).1) := by
  simp only [curvatureAggregatePositions,sub_eq_add_neg,neg_neg]

set_option maxHeartbeats 850000 in
/-- Move the aggregate score in a weighted summand from its
actual tested rank back to the central aggregate. This works in
both directions and uses the correct selected or unselected cell
of each part. -/
theorem curvature_aggregate_weight_to_center {m N K g : ℕ} (z : ℤ)
    (hI : 0 ≤ 2*(K : ℤ)+z) (hi : 2*(K : ℤ)+z ≤ m) (hi₀ : 2*K ≤ m)
    (hO : 0 ≤ 2*(g : ℤ)-z) (ho : 2*(g : ℤ)-z ≤ N) (ho₀ : 2*g ≤ N)
    (c : Fin m → ℝ) (e : Fin N → ℝ) (W : Row m → Row N → ℝ)
    (h h' : ℝ → ℝ) (L F v s : ℝ) (hL : 0 ≤ L) (hF : 0 ≤ F) :
    let k := (2*(K : ℤ)+z).toNat
    let l := (2*(g : ℤ)-z).toNat
    let A := curvatureAggregatePositions m N K g z
    let B := curvatureAggregatePositions m N K g 0
    let S := slice m k ×ˢ slice N l
    let Z (U : Row m) (V : Row N) := (∑ x ∈ U,c x)+(∑ y ∈ V,e y)
    let I (U : Row m) := if z ≤ 0 then Uᶜ else U
    let O (V : Row N) := if z ≤ 0 then V else Vᶜ
    (∀ o ∈ S, |W o.1 o.2| ≤ 1) →
    (∀ o ∈ S, |h' (Z o.1 o.2)| ≤ L) →
    (∀ o ∈ S, ∀ x : ℝ, |h (Z o.1 o.2+x)-h (Z o.1 o.2)-h' (Z o.1 o.2)*x| ≤ F*x^2) →
    (𝔼 o ∈ S, ((𝔼 x ∈ I o.1, (c x)^2)+(𝔼 y ∈ O o.2, (e y)^2))) ≤ v →
    (𝔼 o ∈ S, ((𝔼 x ∈ I o.1, c x)^2+(𝔼 y ∈ O o.2, e y)^2)) ≤ s →
    |𝔼 p : (Equiv.Perm (Fin m) × Equiv.Perm (Fin N)), W (p.1 • A.1) (p.2 • A.2)*
      (h (Z (p.1 • B.1) (p.2 • B.2))-h (Z (p.1 • A.1) (p.2 • A.2)))| ≤
      L*(z.natAbs : ℝ)*Real.sqrt (2*s)+2*F*((z.natAbs : ℝ)*v+(z.natAbs : ℝ)^2*s) := by
  intro k l A B S Z I O hW hLip hTaylor hv hs
  by_cases H : z ≤ 0
  · obtain ⟨ha,hc,hb,hd,hdI,hdO⟩ := curvature_aggregate_rank_move_geometry (m := m) (N := N) (K := K)
      (g := g) z 0 H hI (by omega) (by omega) ho
    have hlen : (0-z).toNat = z.natAbs := by omega
    rw [hlen] at hdI hdO
    exact curvature_actual_aggregate_drift A.1 B.1 A.2 B.2 ha hc hb hd hdI hdO c e W h h' L F v s hL hF
      hW hLip hTaylor (by simpa only [I,O,H,ite_true] using hv) (by simpa only [I,O,H,ite_true] using hs)
  · have hz : 0 ≤ z := le_of_lt (lt_of_not_ge H)
    have hg := curvature_aggregate_rank_move_geometry (m := N) (N := m) (K := g) (g := K)
      (-z) 0 (neg_nonpos.mpr hz) (by omega) (by omega) (by omega) (by omega)
    dsimp only at hg
    rw [curvature_move_swapped_parts,← neg_zero,curvature_move_swapped_parts,neg_zero] at hg
    have hlen : (0- -z).toNat = z.natAbs := by omega
    obtain ⟨hc,ha,hd,hb,hdO,hdI⟩ := hg
    rw [hlen] at hdI hdO
    have hk : (2*(K : ℤ)- -z).toNat = k := by dsimp only [k]; omega
    have hl : (2*(g : ℤ)+ -z).toNat = l := by dsimp only [l]; omega
    rw [hk] at ha
    rw [hl] at hc
    have hswap (T : Row m → Row N → ℝ) :
        (𝔼 o ∈ slice N l ×ˢ slice m k, T o.2 o.1) = 𝔼 o ∈ S, T o.1 o.2 := by
      change (𝔼 o ∈ slice N l ×ˢ slice m k, T o.2 o.1) = 𝔼 o ∈ slice m k ×ˢ slice N l, T o.1 o.2
      rw [expect_product' (slice N l) (slice m k) (fun V U => T U V),
        expect_product' (slice m k) (slice N l) T]
      exact expect_comm (slice N l) (slice m k) (fun V U => T U V)
    have hmem (p : Row N × Row m) (hp : p ∈ slice N l ×ˢ slice m k) : (p.2,p.1) ∈ S :=
      mem_product.mpr ⟨(mem_product.mp hp).2,(mem_product.mp hp).1⟩
    let W' (U : Row N) (V : Row m) := W V U
    have hh := curvature_actual_aggregate_drift A.2 B.2 A.1 B.1 hc ha hd hb hdO hdI e c W' h h' L F v s hL hF
      (fun p hp => hW (p.2,p.1) (hmem p hp))
      (fun p hp => by simpa only [Z,add_comm] using hLip (p.2,p.1) (hmem p hp))
      (fun p hp x => by simpa only [Z,add_comm] using hTaylor (p.2,p.1) (hmem p hp) x)
      (by
        rw [hswap (fun U V => (𝔼 y ∈ Vᶜ,(e y)^2)+(𝔼 x ∈ U,(c x)^2))]
        simpa only [I,O,H,ite_false,add_comm] using hv)
      (by
        rw [hswap (fun U V => (𝔼 y ∈ Vᶜ,e y)^2+(𝔼 x ∈ U,c x)^2)]
        simpa only [I,O,H,ite_false,add_comm] using hs)
    have he := Fintype.expect_equiv (Equiv.prodComm (Equiv.Perm (Fin m)) (Equiv.Perm (Fin N)))
      (fun p => W (p.1 • A.1) (p.2 • A.2)*(h (Z (p.1 • B.1) (p.2 • B.2))-h (Z (p.1 • A.1) (p.2 • A.2))))
      (fun p => W' (p.1 • A.2) (p.2 • A.1)*
        (h ((∑ y ∈ p.1 • B.2,e y)+(∑ x ∈ p.2 • B.1,c x))-
          h ((∑ y ∈ p.1 • A.2,e y)+(∑ x ∈ p.2 • A.1,c x))))
      (fun p => by simp [W',Z,add_comm])
    rwa [he]

end WindowTree
