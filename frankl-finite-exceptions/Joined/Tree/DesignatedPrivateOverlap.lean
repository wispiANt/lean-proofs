module

public import Joined.Tree.DesignatedRankRoom
public import Joined.Tree.PrivateMergerOverlap

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 750000 in
/-- Integrate both private cap coins at the actual conditional free
sizes, keeping the corrected occupancy bounds and both directed costs. -/
theorem designated_private_overlap_at_rank
    (r a b K g L M m N fa fb : ℕ) (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hab : a ≤ 4*b) (hba : b ≤ 4*a) (hrows : 5*(a+b) ≤ 3*r)
    (hLM : L ≤ M) (hMK : 8*M ≤ K) (hMg : 8*M ≤ g)
    (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N) (hrg : 8 ≤ r*g)
    (hfa : 4*fa ≤ a*g) (hfb : 4*fb ≤ b*g) (hlarge : 8000 ≤ (a+b)*K)
    (z w : ℤ) (hz : z ∈ Icc (-(a : ℤ)*M) ((a : ℤ)*L))
    (hw : w ∈ Icc (-(b : ℤ)*M) ((b : ℤ)*L))
    (θ η : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (P Q : Bool → Window.Row m → Window.Row N → Prop)
    [∀ b X, DecidablePred (P b X)] [∀ b X, DecidablePred (Q b X)] :
    let x := (((a*K : ℕ) : ℤ)+z).toNat
    let y := (((b*K : ℕ) : ℤ)+w).toNat
    let u := (((a*g-fa : ℕ) : ℤ)-z).toNat
    let v := (((b*g-fb : ℕ) : ℤ)-w).toNat
    let f (c : Bool) (X : Window.Row m) (Y : Window.Row N) := if P c X Y then (1 : ℝ) else 0
    let g (c : Bool) (X : Window.Row m) (Y : Window.Row N) := if Q c X Y then (1 : ℝ) else 0
    let p₀ c₁ := 𝔼 X ∈ Window.slice m x, 𝔼 Y ∈ Window.slice N u, f c₁ X Y
    let q₀ c₂ := 𝔼 X ∈ Window.slice m y, 𝔼 Y ∈ Window.slice N v, g c₂ X Y
    let p := (1-θ)*p₀ false+θ*p₀ true
    let q := (1-η)*q₀ false+η*q₀ true
    let H₀ (c₁ c₂ : Bool) (j : ℕ) := 𝔼 π : Equiv.Perm (Fin m), 𝔼 τ : Equiv.Perm (Fin N),
      f c₁ (orderPrefix π.toEmbedding x) (orderPrefix τ.toEmbedding u) *
        g c₂ (orderInterval π.toEmbedding (x-j) y) (orderInterval τ.toEmbedding (u+j) v)
    let H j := ∑ c₁, ∑ c₂, capCoinWeight θ c₁*capCoinWeight η c₂*H₀ c₁ c₂ j
    let D := 2300000/(((a+b : ℕ) : ℝ)*K)
    let V := p*(1-p)
    let W := q*(1-q)

    |H 0-H 1| ≤ D*V^(1/2 : ℝ)*W^(1/2 : ℝ) ∧
    |H 0-H 1| ≤ D*V^(129/256 : ℝ)*W^(127/256 : ℝ) ∧
    |H 0-H 1| ≤ D*V^(127/256 : ℝ)*W^(129/256 : ℝ) := by
  intro x y u v f h p₀ q₀ p q H₀ H D V W
  obtain ⟨hxp,hyp,harea,hxy,hyx,hsum⟩ :=
    merger_inside_rank_sizes r a b K L M m ha hb hK hab hba hrows hLM hMK hI z w hz hw
  have hOut : u+1+v ≤ N := (designated_merger_outside_room r a b g L M N fa fb
    hrows hLM hMg hO hrg hfa hfb z w hz hw).2.2
  have hlarge' : 7000 ≤ x+y := by omega
  have hC : 2000000/((x : ℝ)+y) ≤ D := by
    dsimp only [D]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hr : (7 : ℝ)*(((a+b : ℕ) : ℝ)*K) ≤ 8*((x : ℝ)+y) := by exact_mod_cast hsum
    linarith only [hr,show 0 ≤ (x : ℝ)+y by positivity]
  obtain ⟨h₂,h₁,h₃⟩ := greedy_rank_private_overlap hxp hyp hOut harea hxy hyx hlarge'
    θ η hθ hη P Q
  change |H 0-H 1| ≤ (2000000/((x : ℝ)+y))*V^(1/2 : ℝ)*W^(1/2 : ℝ) at h₂
  change |H 0-H 1| ≤ (2000000/((x : ℝ)+y))*V^(129/256 : ℝ)*W^(127/256 : ℝ) at h₁
  change |H 0-H 1| ≤ (2000000/((x : ℝ)+y))*V^(127/256 : ℝ)*W^(129/256 : ℝ) at h₃
  have hP (j : Bool) : p₀ j ∈ Set.Icc (0 : ℝ) 1 := by
    have hs : (Window.slice m x).Nonempty := by simp [Window.slice,powersetCard_nonempty]; omega
    have ht : (Window.slice N u).Nonempty := by simp [Window.slice,powersetCard_nonempty]; omega
    constructor
    · exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => by dsimp only [f]; split <;> norm_num
    · refine (expect_le_expect (g := fun _ => (1 : ℝ)) fun X _ => ?_).trans_eq (expect_const hs _)
      refine (expect_le_expect (g := fun _ => (1 : ℝ)) fun Y _ => ?_).trans_eq (expect_const ht _)
      dsimp only [f]
      split <;> norm_num
  have hQ (j : Bool) : q₀ j ∈ Set.Icc (0 : ℝ) 1 := by
    have hs : (Window.slice m y).Nonempty := by simp [Window.slice,powersetCard_nonempty]; omega
    have ht : (Window.slice N v).Nonempty := by simp [Window.slice,powersetCard_nonempty]; omega
    constructor
    · exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => by dsimp only [h]; split <;> norm_num
    · refine (expect_le_expect (g := fun _ => (1 : ℝ)) fun X _ => ?_).trans_eq (expect_const hs _)
      refine (expect_le_expect (g := fun _ => (1 : ℝ)) fun Y _ => ?_).trans_eq (expect_const ht _)
      dsimp only [h]
      split <;> norm_num
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [p]
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) (hP false).1)
      (mul_nonneg hθ.1 (hP true).1), by
      linarith only [mul_le_mul_of_nonneg_left (hP false).2 (sub_nonneg.mpr hθ.2),
        mul_le_mul_of_nonneg_left (hP true).2 hθ.1]⟩
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [q]
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hη.2) (hQ false).1)
      (mul_nonneg hη.1 (hQ true).1), by
      linarith only [mul_le_mul_of_nonneg_left (hQ false).2 (sub_nonneg.mpr hη.2),
        mul_le_mul_of_nonneg_left (hQ true).2 hη.1]⟩
  have hV : 0 ≤ V := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have hW : 0 ≤ W := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
  have he (e₁ e₂ : ℝ) : (2000000/((x : ℝ)+y))*V^e₁*W^e₂ ≤ D*V^e₁*W^e₂ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hV _))
      (Real.rpow_nonneg hW _)
  exact ⟨h₂.trans (he ..),h₁.trans (he ..),h₃.trans (he ..)⟩

end WindowTree
