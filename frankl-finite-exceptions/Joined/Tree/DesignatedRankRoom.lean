module

public import Joined.Tree.BalancedSlots
public import Joined.Tree.MergerRankSizes

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

/-- Once the outside repeat fraction is small, the actual cyclic
allocation leaves at least three quarters of the central outside
positions free in each group. The entire free order keeps the
outside population margin required by the merger comparison. -/
theorem designated_cyclic_outside_room (r rows g repeats N : ℕ) (I : Finset ℕ)
    (hr : 0 < r) (hrows : r ≤ 3*rows) (hg : 8 ≤ g)
    (hrep : 24*repeats ≤ r*g) (hN : 19*(r*g) ≤ 20*N) :
    4*(receivedSlots 0 repeats rows I).card ≤ I.card*g ∧ 4*(r*g) ≤ 5*(N-repeats) := by
  let a := repeats/rows
  have hrows₀ : 0 < rows := by omega
  have hterm : 24*(a*rows) ≤ r*g :=
    (Nat.mul_le_mul_left 24 (Nat.div_mul_le_self ..)).trans hrep
  have hquot : 8*a ≤ g := by
    have h := (Nat.mul_le_mul_right g hrows)
    have ha : (8*a)*rows ≤ g*rows := by
      have hm : 24*(a*rows) = 3*((8*a)*rows) := by ring
      have h₂ : (3*rows)*g = 3*(g*rows) := by ring
      rw [hm] at hterm
      rw [h₂] at h
      exact Nat.le_of_mul_le_mul_left (hterm.trans h) (by decide : 0 < (3 : ℕ))
    exact Nat.le_of_mul_le_mul_right ha hrows₀
  have hcard := receivedMarkedSlots_card repeats rows I
  have hshift : 4*(a+1) ≤ g := by omega
  have hsub : repeats ≤ N := by omega
  refine ⟨?_,?_⟩
  · exact (Nat.mul_le_mul_left 4 hcard).trans_eq (by ring) |>.trans (Nat.mul_le_mul_left _ hshift)
  · omega

set_option maxHeartbeats 700000 in
/-- A designated non-root merger reads only the free labels. A
different repeat count in each child reduces its free outside
baseline separately. Both neighboring starts still fit. -/
theorem designated_merger_outside_room (r a b g L M N fa fb : ℕ)
    (hrows : 5*(a+b) ≤ 3*r) (hLM : L ≤ M) (hMg : 8*M ≤ g)
    (hN : 4*(r*g) ≤ 5*N) (hrg : 8 ≤ r*g)
    (hfa : 4*fa ≤ a*g) (hfb : 4*fb ≤ b*g)
    (z w : ℤ) (hz : z ∈ Icc (-(a : ℤ)*M) ((a : ℤ)*L))
    (hw : w ∈ Icc (-(b : ℤ)*M) ((b : ℤ)*L)) :
    let u := (((a*g-fa : ℕ) : ℤ)-z)
    let v := (((b*g-fb : ℕ) : ℤ)-w)
    0 ≤ u ∧ 0 ≤ v ∧ u.toNat+1+v.toNat ≤ N := by
  intro u v
  have hFa : fa ≤ a*g := by omega
  have hFb : fb ≤ b*g := by omega
  have Hrows : (5 : ℤ)*((a : ℤ)+b) ≤ 3*r := by exact_mod_cast hrows
  have HN : (4 : ℤ)*((r : ℤ)*g) ≤ 5*N := by exact_mod_cast hN
  have Hrg : (8 : ℤ) ≤ (r : ℤ)*g := by exact_mod_cast hrg
  have Hfa : (4 : ℤ)*fa ≤ (a : ℤ)*g := by exact_mod_cast hfa
  have Hfb : (4 : ℤ)*fb ≤ (b : ℤ)*g := by exact_mod_cast hfb
  have HM : (8 : ℤ)*M ≤ g := by exact_mod_cast hMg
  have HL : (8 : ℤ)*L ≤ g := by exact_mod_cast ((Nat.mul_le_mul_left _ hLM).trans hMg)
  have hu : u = (a : ℤ)*g-fa-z := by dsimp only [u]; push_cast [Int.ofNat_sub hFa]; rfl
  have hv : v = (b : ℤ)*g-fb-w := by dsimp only [v]; push_cast [Int.ofNat_sub hFb]; rfl
  have hu₀ : 0 ≤ u := by
    rw [hu]
    nlinarith only [(mem_Icc.mp hz).2,Hfa,mul_le_mul_of_nonneg_left HL (Int.natCast_nonneg a),
      mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg g)]
  have hv₀ : 0 ≤ v := by
    rw [hv]
    nlinarith only [(mem_Icc.mp hw).2,Hfb,mul_le_mul_of_nonneg_left HL (Int.natCast_nonneg b),
      mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg g)]
  refine ⟨hu₀,hv₀,?_⟩
  apply Int.ofNat_le.mp
  push_cast
  rw [Int.toNat_of_nonneg hu₀,Int.toNat_of_nonneg hv₀,hu,hv]
  nlinarith only [(mem_Icc.mp hz).1,(mem_Icc.mp hw).1,HN,Hrg,
    mul_le_mul_of_nonneg_right Hrows (Int.natCast_nonneg g),
    mul_le_mul_of_nonneg_left HM (Int.natCast_nonneg a),
    mul_le_mul_of_nonneg_left HM (Int.natCast_nonneg b),Int.natCast_nonneg fa,Int.natCast_nonneg fb]

/-- The actual one-overlap comparison for designated free blocks.
Its coefficient is controlled by the unchanged inside rank sizes. -/
theorem designated_merger_overlap_at_rank
    (r a b K g L M m N fa fb : ℕ) (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hab : a ≤ 4*b) (hba : b ≤ 4*a) (hrows : 5*(a+b) ≤ 3*r)
    (hLM : L ≤ M) (hMK : 8*M ≤ K) (hMg : 8*M ≤ g)
    (hI : r*K ≤ m) (hN : 4*(r*g) ≤ 5*N) (hrg : 8 ≤ r*g)
    (hfa : 4*fa ≤ a*g) (hfb : 4*fb ≤ b*g)
    (z w : ℤ) (hz : z ∈ Icc (-(a : ℤ)*M) ((a : ℤ)*L))
    (hw : w ∈ Icc (-(b : ℤ)*M) ((b : ℤ)*L))
    (P Q : Row m → Row N → Prop) [∀ X, DecidablePred (P X)] [∀ X, DecidablePred (Q X)] :
    let x := (((a*K : ℕ) : ℤ)+z).toNat
    let y := (((b*K : ℕ) : ℤ)+w).toNat
    let u := (((a*g-fa : ℕ) : ℤ)-z).toNat
    let v := (((b*g-fb : ℕ) : ℤ)-w).toNat
    let f (X : Row m) (Y : Row N) := if P X Y then (1 : ℝ) else 0
    let h (X : Row m) (Y : Row N) := if Q X Y then (1 : ℝ) else 0
    let p := 𝔼 X ∈ slice m x, 𝔼 Y ∈ slice N u, f X Y
    let q := 𝔼 X ∈ slice m y, 𝔼 Y ∈ slice N v, h X Y
    let H (j : ℕ) := 𝔼 π : Equiv.Perm (Fin m), 𝔼 τ : Equiv.Perm (Fin N),
      f (orderPrefix π.toEmbedding x) (orderPrefix τ.toEmbedding u) *
        h (orderInterval π.toEmbedding (x-j) y) (orderInterval τ.toEmbedding (u+j) v)
    |H 0-H 1| ≤ 230/(((a+b : ℕ) : ℝ)*K)*Real.sqrt (p*(1-p))*Real.sqrt (q*(1-q)) := by
  intro x y u v f h p q H
  obtain ⟨hxp,hyp,harea,hxy,hyx,hsum⟩ :=
    merger_inside_rank_sizes r a b K L M m ha hb hK hab hba hrows hLM hMK hI z w hz hw
  have hOut : u+1+v ≤ N := (designated_merger_outside_room r a b g L M N fa fb
    hrows hLM hMg hN hrg hfa hfb z w hz hw).2.2
  have hOcc : (x : ℝ)+y ≤ (4/5 : ℝ)*m := by
    have h' : (5 : ℝ)*((x : ℝ)+y) ≤ 4*m := by exact_mod_cast harea
    linarith
  have hp := greedy_rank_survival_spread hxp hyp (by omega : x+y ≤ m)
    (by omega : u+v ≤ N) hOcc (by exact_mod_cast hxy) (by exact_mod_cast hyx) P Q hOut
  change |H 0-H 1| ≤ (200/((x : ℝ)+y))*Real.sqrt (p*(1-p))*Real.sqrt (q*(1-q)) at hp
  refine hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))
  have hsum' : (7 : ℝ)*(((a+b : ℕ) : ℝ)*K) ≤ 8*((x : ℝ)+y) := by exact_mod_cast hsum
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [hsum', show 0 ≤ (x : ℝ)+y by positivity]

end WindowTree
