module

public import Joined.Tree.MergerSurvivalSpread
public import Joined.Tree.TreeOrderRoom

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

/-- The non-root inside sizes in §25.2 satisfy the one-overlap
occupancy bounds even when the available inside population is reduced.
The margins use relative widths in the inside part. -/
theorem merger_inside_rank_sizes
    (r a b K L M m : ℕ) (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hab : a ≤ 4*b) (hba : b ≤ 4*a) (hrows : 5*(a+b) ≤ 3*r)
    (hLM : L ≤ M) (hMK : 8*M ≤ K) (hI : r*K ≤ m)
    (z w : ℤ) (hz : z ∈ Icc (-(a : ℤ)*M) ((a : ℤ)*L))
    (hw : w ∈ Icc (-(b : ℤ)*M) ((b : ℤ)*L)) :
    let x := (((a*K : ℕ) : ℤ)+z).toNat
    let y := (((b*K : ℕ) : ℤ)+w).toNat
    0 < x ∧ 0 < y ∧ 5*(x+y) ≤ 4*m ∧ x ≤ 6*y ∧ y ≤ 6*x ∧
      7*((a+b)*K) ≤ 8*(x+y) := by
  intro x y
  have hL : (L : ℤ) ≤ M := by exact_mod_cast hLM
  have hM : (8 : ℤ)*M ≤ K := by exact_mod_cast hMK
  have hposK : (0 : ℤ) < K := by exact_mod_cast hK
  have hA : (0 : ℤ) < a := by exact_mod_cast ha
  have hB : (0 : ℤ) < b := by exact_mod_cast hb
  have hz' := mem_Icc.mp hz
  have hw' := mem_Icc.mp hw
  have hx₀ : (7 : ℤ)*a*K ≤ 8*((a : ℤ)*K+z) := by
    nlinarith only [hz'.1, mul_le_mul_of_nonneg_left hM hA.le]
  have hy₀ : (7 : ℤ)*b*K ≤ 8*((b : ℤ)*K+w) := by
    nlinarith only [hw'.1, mul_le_mul_of_nonneg_left hM hB.le]
  have hx₁ : 8*((a : ℤ)*K+z) ≤ (9 : ℤ)*a*K := by
    nlinarith only [hz'.2, mul_le_mul_of_nonneg_left hL hA.le,
      mul_le_mul_of_nonneg_left hM hA.le]
  have hy₁ : 8*((b : ℤ)*K+w) ≤ (9 : ℤ)*b*K := by
    nlinarith only [hw'.2, mul_le_mul_of_nonneg_left hL hB.le,
      mul_le_mul_of_nonneg_left hM hB.le]
  have hxpos : 0 < (a : ℤ)*K+z := by
    nlinarith only [hx₀, mul_pos hA hposK]
  have hypos : 0 < (b : ℤ)*K+w := by
    nlinarith only [hy₀, mul_pos hB hposK]
  have hx : (x : ℤ) = (a : ℤ)*K+z := by
    dsimp only [x]
    push_cast
    exact Int.toNat_of_nonneg hxpos.le
  have hy : (y : ℤ) = (b : ℤ)*K+w := by
    dsimp only [y]
    push_cast
    exact Int.toNat_of_nonneg hypos.le
  have hI' : (r : ℤ)*K ≤ m := by exact_mod_cast hI
  have hrows' : (5 : ℤ)*(a+b) ≤ 3*r := by exact_mod_cast hrows
  have hab' : (a : ℤ) ≤ 4*b := by exact_mod_cast hab
  have hba' : (b : ℤ) ≤ 4*a := by exact_mod_cast hba
  have harea : (5 : ℤ)*((x : ℤ)+y) ≤ 4*m := by
    rw [hx,hy]
    nlinarith only [hx₁,hy₁,hI',mul_le_mul_of_nonneg_right hrows' hposK.le,
      mul_nonneg (Int.natCast_nonneg r) hposK.le]
  have hxy : (x : ℤ) ≤ 6*y := by
    rw [hx,hy]
    nlinarith only [hx₁,hy₀,mul_le_mul_of_nonneg_right hab' hposK.le,
      mul_nonneg hB.le hposK.le]
  have hyx : (y : ℤ) ≤ 6*x := by
    rw [hx,hy]
    nlinarith only [hy₁,hx₀,mul_le_mul_of_nonneg_right hba' hposK.le,
      mul_nonneg hA.le hposK.le]
  have hsum : (7 : ℤ)*((a+b)*K) ≤ 8*((x : ℤ)+y) := by
    rw [hx,hy]
    nlinarith only [hx₀,hy₀]
  have hxp : (0 : ℤ) < x := hx ▸ hxpos
  have hyp : (0 : ℤ) < y := hy ▸ hypos
  exact ⟨by exact_mod_cast hxp,by exact_mod_cast hyp,by exact_mod_cast harea,
    by exact_mod_cast hxy,by exact_mod_cast hyx,by exact_mod_cast hsum⟩

/-- The two neighboring starts have room for their prescribed
blocks, including the one-position gap in the outside order. -/
theorem merger_rank_room
    (r a b K g L M m N : ℕ) (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hab : a ≤ 4*b) (hba : b ≤ 4*a) (hrows : 5*(a+b) ≤ 3*r)
    (hLM : L ≤ M) (hMK : 8*M ≤ K) (hMg : 8*M ≤ g)
    (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N)
    (z w : ℤ) (hz : z ∈ Ioc (-(a : ℤ)*M) ((a : ℤ)*L))
    (hw : w ∈ Icc (-(b : ℤ)*M) ((b : ℤ)*L)) :
    let x := (((a*K : ℕ) : ℤ)+z).toNat
    let y := (((b*K : ℕ) : ℤ)+w).toNat
    let u := (((a*g : ℕ) : ℤ)-z).toNat
    let v := (((b*g : ℕ) : ℤ)-w).toNat
    0 < x ∧ 0 < y ∧ 5*(x+y) ≤ 4*m ∧ x ≤ 6*y ∧ y ≤ 6*x ∧
      7*((a+b)*K) ≤ 8*(x+y) ∧ u+1+v ≤ N := by
  intro x y u v
  have hz' : z ∈ Icc (-(a : ℤ)*M) ((a : ℤ)*L) :=
    mem_Icc.mpr ⟨(mem_Ioc.mp hz).1.le,(mem_Ioc.mp hz).2⟩
  have hz₀ : z-1 ∈ Icc (-(a : ℤ)*M) ((a : ℤ)*L) := by
    rw [mem_Icc]
    have hz₁ := mem_Ioc.mp hz
    omega
  obtain ⟨hxp,hyp,harea,hxy,hyx,hsum⟩ :=
    merger_inside_rank_sizes r a b K L M m ha hb hK hab hba hrows hLM hMK hI z w hz' hw
  have hroom := greedy_room_of_group_size r a b K g L M m N hrows hLM hMK hMg hI hO z w hz' hw
  have hprev := greedy_room_of_group_size r a b K g L M m N hrows hLM hMK hMg hI hO (z-1) w hz₀ hw
  have hprevOut : (((a*g : ℕ) : ℤ)-(z-1)).toNat = u+1 := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg hprev.2.1, Nat.cast_add, Nat.cast_one]
    change _ = ((((a*g : ℕ) : ℤ)-z).toNat : ℤ)+1
    rw [Int.toNat_of_nonneg hroom.2.1]
    ring
  have hv : (v : ℤ) = ((b*g : ℕ) : ℤ)-w := Int.toNat_of_nonneg hroom.2.2.2.1
  have hOut : u+1+v ≤ N := by
    apply Int.ofNat_le.mp
    rw [Nat.cast_add,hv,← hprevOut]
    linarith only [hprev.2.2.2.2.2]
  exact ⟨hxp,hyp,harea,hxy,hyx,hsum,hOut⟩

/-- At every non-bottom first offset and every admissible second offset,
the actual sizes give the disjoint and one-overlap laws with a common
coefficient of order 1/((a+b)K). -/
theorem merger_overlap_at_rank
    (r a b K g L M m N : ℕ) (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hab : a ≤ 4*b) (hba : b ≤ 4*a) (hrows : 5*(a+b) ≤ 3*r)
    (hLM : L ≤ M) (hMK : 8*M ≤ K) (hMg : 8*M ≤ g)
    (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N)
    (z w : ℤ) (hz : z ∈ Ioc (-(a : ℤ)*M) ((a : ℤ)*L))
    (hw : w ∈ Icc (-(b : ℤ)*M) ((b : ℤ)*L))
    (P Q : Row m → Row N → Prop) [∀ X, DecidablePred (P X)] [∀ X, DecidablePred (Q X)] :
    let x := (((a*K : ℕ) : ℤ)+z).toNat
    let y := (((b*K : ℕ) : ℤ)+w).toNat
    let u := (((a*g : ℕ) : ℤ)-z).toNat
    let v := (((b*g : ℕ) : ℤ)-w).toNat
    let f (X : Row m) (Y : Row N) := if P X Y then (1 : ℝ) else 0
    let h (X : Row m) (Y : Row N) := if Q X Y then (1 : ℝ) else 0
    let p := 𝔼 X ∈ slice m x, 𝔼 Y ∈ slice N u, f X Y
    let q := 𝔼 X ∈ slice m y, 𝔼 Y ∈ slice N v, h X Y
    let H (j : ℕ) := 𝔼 π : Equiv.Perm (Fin m), 𝔼 τ : Equiv.Perm (Fin N),
      f (orderPrefix π.toEmbedding x) (orderPrefix τ.toEmbedding u) *
        h (orderInterval π.toEmbedding (x-j) y) (orderInterval τ.toEmbedding (u+j) v)
    |H 0-H 1| ≤ 230/(((a+b : ℕ) : ℝ)*K)*Real.sqrt (p*(1-p))*Real.sqrt (q*(1-q)) := by
  intro x y u v f h p q H
  obtain ⟨hxp,hyp,harea,hxy,hyx,hsum,hOut⟩ :=
    merger_rank_room r a b K g L M m N ha hb hK hab hba hrows hLM hMK hMg hI hO z w hz hw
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
