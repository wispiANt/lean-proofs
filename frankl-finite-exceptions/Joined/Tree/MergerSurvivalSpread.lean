module

public import Joined.Tree.DiscreteMergeMean
public import Joined.Tree.MergerLaw
public import Joined.Tree.OverlapConditional

@[expose] public section

open Finset Last.Lev Window WindowMerge
open scoped BigOperators Pointwise

namespace WindowTree

/-- The exact square of the centered passing indicator on each slice is
its Bernoulli variance, with the same normalization as the merger law. -/
theorem centered_passing_indicator_ms {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (P : α → Prop) [DecidablePred P] :
    let f := fun x => if P x then (1 : ℝ) else 0
    let p := 𝔼 x ∈ S, f x
    (𝔼 x ∈ S, (f x-p)^2) = p*(1-p) := by
  intro f p
  have hf (x : α) : (f x-p)^2 = (1-2*p)*f x+p^2 := by
    dsimp only [f]
    split <;> ring
  simp_rw [hf,expect_add_distrib,← mul_expect,expect_const hS]
  change (1-2*p)*p+p^2 = _
  ring

/-- At a fixed rank, averaging centered passing indicators over the two
part slices retains the variance of the actual marginal test. -/
theorem product_slice_passing_ms {m N a b : ℕ} (ha : a ≤ m) (hb : b ≤ N)
    (P : Row m → Row N → Prop) [∀ X, DecidablePred (P X)] :
    let f (X : Row m) (Y : Row N) := if P X Y then (1 : ℝ) else 0
    let p := 𝔼 X ∈ slice m a, 𝔼 Y ∈ slice N b, f X Y
    (𝔼 Y ∈ slice N b, ms (univ : Row m) a (fun X => f X Y-p)) = p*(1-p) := by
  intro f p
  have hS : (slice m a ×ˢ slice N b).Nonempty := by
    apply Nonempty.product <;> simp [Window.slice,powersetCard_nonempty,ha,hb]
  have he := centered_passing_indicator_ms (slice m a ×ˢ slice N b) hS
    (fun x => P x.1 x.2)
  dsimp only at he
  simp only [expect_product] at he
  change (𝔼 X ∈ slice m a, 𝔼 Y ∈ slice N b, (f X Y-p)^2) = p*(1-p) at he
  simp only [ms_apply]
  change (𝔼 Y ∈ slice N b, 𝔼 X ∈ slice m a, (f X Y-p)^2) = _
  rw [expect_comm]
  exact he

end WindowTree

namespace WindowTree

/-- The two neighboring starts have the same outside law and the
indicated inside overlap. The tests may include private cap decisions. -/
theorem greedy_rank_joint_laws {m N a b c d : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hac : a+c ≤ m) (hbd : b+1+d ≤ N)
    (f g : Row m → Row N → ℝ) :
    let H (j : ℕ) := 𝔼 π : Equiv.Perm (Fin m), 𝔼 τ : Equiv.Perm (Fin N),
      f (orderPrefix π.toEmbedding a) (orderPrefix τ.toEmbedding b) *
        g (orderInterval π.toEmbedding (a-j) c) (orderInterval τ.toEmbedding (b+j) d)
    let I (j : ℕ) := (slice m a ×ˢ slice m c).filter (fun X => (X.1 ∩ X.2).card = j)
    let O := (slice N b ×ˢ slice N d).filter (fun Y => (Y.1 ∩ Y.2).card = 0)
    let B (j : ℕ) := 𝔼 Y ∈ O, 𝔼 X ∈ I j, f X.1 Y.1*g X.2 Y.2
    H 0 = B 0 ∧ H 1 = B 1 := by
  intro H I O B
  have hroom := hbd
  have hbd : b+d ≤ N := by omega
  have hH₀ : H 0 = B 0 := by
    dsimp only [H,B]
    simp only [Nat.sub_zero,Nat.add_zero]
    rw [expect_comm]
    have hi (τ : Equiv.Perm (Fin N)) :
        (𝔼 π : Equiv.Perm (Fin m), f (orderPrefix π.toEmbedding a) (orderPrefix τ.toEmbedding b)*
          g (orderInterval π.toEmbedding a c) (orderInterval τ.toEmbedding b d)) =
        𝔼 X ∈ I 0, f X.1 (orderPrefix τ.toEmbedding b)*g X.2 (orderInterval τ.toEmbedding b d) :=
      greedy_disjoint_blocks_law hac (fun X =>
        f X.1 (orderPrefix τ.toEmbedding b)*g X.2 (orderInterval τ.toEmbedding b d))
    simp_rw [hi]
    rw [expect_comm]
    have ho (X : Row m × Row m) :
        (𝔼 τ : Equiv.Perm (Fin N), f X.1 (orderPrefix τ.toEmbedding b)*g X.2 (orderInterval τ.toEmbedding b d)) =
        𝔼 Y ∈ O, f X.1 Y.1*g X.2 Y.2 :=
      greedy_disjoint_blocks_law hbd (fun Y => f X.1 Y.1*g X.2 Y.2)
    simp_rw [ho]
    exact expect_comm ..
  have hH₁ : H 1 = B 1 := by
    dsimp only [H,B]
    rw [expect_comm]
    have hi (τ : Equiv.Perm (Fin N)) :
        (𝔼 π : Equiv.Perm (Fin m), f (orderPrefix π.toEmbedding a) (orderPrefix τ.toEmbedding b)*
          g (orderInterval π.toEmbedding (a-1) c) (orderInterval τ.toEmbedding (b+1) d)) =
        𝔼 X ∈ I 1, f X.1 (orderPrefix τ.toEmbedding b)*g X.2 (orderInterval τ.toEmbedding (b+1) d) := by
      have h := greedy_inside_one_overlap_law (by omega : a-1+c ≤ m) hc
        (fun X => f X.1 (orderPrefix τ.toEmbedding b)*g X.2 (orderInterval τ.toEmbedding (b+1) d))
      rwa [Nat.sub_add_cancel ha] at h
    simp_rw [hi]
    rw [expect_comm]
    have ho (X : Row m × Row m) :
      (𝔼 τ : Equiv.Perm (Fin N), f X.1 (orderPrefix τ.toEmbedding b)*g X.2 (orderInterval τ.toEmbedding (b+1) d)) =
        𝔼 Y ∈ O, f X.1 Y.1*g X.2 Y.2 := by
      have h := greedy_outside_disjoint_law hroom (fun Y => f X.1 Y.1*g X.2 Y.2)
      rwa [Nat.add_sub_cancel] at h
    simp_rw [ho]
    exact expect_comm ..
  exact ⟨hH₀,hH₁⟩

set_option maxHeartbeats 900000 in
/-- The overlap contribution in the greedy merger is bounded by the
product of the actual two survival spreads. The outside laws before
and after the overlap comparison have the same disjoint marginals. -/
theorem greedy_rank_survival_spread {m N a b c d : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hac : a+c ≤ m) (hbd : b+d ≤ N)
    (hsize : (a : ℝ)+c ≤ (4/5 : ℝ)*m)
    (hcomp₁ : (a : ℝ) ≤ 6*c) (hcomp₂ : (c : ℝ) ≤ 6*a)
    (P Q : Row m → Row N → Prop) [∀ X, DecidablePred (P X)] [∀ X, DecidablePred (Q X)] :
    let f (X : Row m) (Y : Row N) := if P X Y then (1 : ℝ) else 0
    let g (X : Row m) (Y : Row N) := if Q X Y then (1 : ℝ) else 0
    let p := 𝔼 X ∈ slice m a, 𝔼 Y ∈ slice N b, f X Y
    let q := 𝔼 X ∈ slice m c, 𝔼 Y ∈ slice N d, g X Y
    let H (j : ℕ) := 𝔼 π : Equiv.Perm (Fin m), 𝔼 τ : Equiv.Perm (Fin N),
      f (orderPrefix π.toEmbedding a) (orderPrefix τ.toEmbedding b) *
        g (orderInterval π.toEmbedding (a-j) c) (orderInterval τ.toEmbedding (b+j) d)
    b+1+d ≤ N → |H 0-H 1| ≤
      (200/((a : ℝ)+c))*Real.sqrt (p*(1-p))*Real.sqrt (q*(1-q)) := by
  intro f g p q H hroom
  let I (j : ℕ) := (slice m a ×ˢ slice m c).filter (fun X => (X.1 ∩ X.2).card = j)
  let O := (slice N b ×ˢ slice N d).filter (fun Y => (Y.1 ∩ Y.2).card = 0)
  let B (j : ℕ) := 𝔼 Y ∈ O, 𝔼 X ∈ I j, f X.1 Y.1*g X.2 Y.2
  obtain ⟨hH₀,hH₁⟩ := greedy_rank_joint_laws ha hc hac hroom f g
  change H 0 = B 0 at hH₀
  change H 1 = B 1 at hH₁
  rw [hH₀,hH₁,abs_sub_comm]
  dsimp only [B]
  rw [← expect_sub_distrib]
  let U := orderPrefix (Function.Embedding.refl (Fin m)) a
  let V := orderInterval (Function.Embedding.refl (Fin m)) a c
  let W := orderInterval (Function.Embedding.refl (Fin m)) (a-1) c
  have hU : U ∈ slice m a := mem_powersetCard.mpr ⟨subset_univ _,orderPrefix_card _ (by omega)⟩
  have hV : V ∈ slice m c := mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ hac⟩
  have hW : W ∈ slice m c := mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ (by omega)⟩
  have hUVd : Disjoint U V := (orderPrefix_interval (Function.Embedding.refl (Fin m)) a c).2
  have hUV : (U∩V).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp hUVd)
  have hUW : (U∩W).card = 1 := by
    dsimp only [U,W]
    have h := greedy_inside_one_overlap (Function.Embedding.refl (Fin m)) (a-1) c (by omega) hc
    rw [Nat.sub_add_cancel ha] at h
    rw [h,card_singleton]
  let F (Y : Row N × Row N) (X : Row m) := f X Y.1-p
  let G (Y : Row N × Row N) (X : Row m) := g X Y.2-q
  let D := 200/((a : ℝ)+c)
  let A (Y : Row N × Row N) := Real.sqrt (ms (univ : Row m) a (F Y))
  let C (Y : Row N × Row N) := Real.sqrt (ms (univ : Row m) c (G Y))
  have hpt (Y : Row N × Row N) :
      |(𝔼 X ∈ I 1, f X.1 Y.1*g X.2 Y.2)-(𝔼 X ∈ I 0, f X.1 Y.1*g X.2 Y.2)| ≤ D*A Y*C Y :=
    occupancy_merger_l2_bound U W U V hU hW hU hV hUW hUV ha hc hsize hcomp₁ hcomp₂
      (fun X => f X Y.1) (fun X => g X Y.2) p q
  have hA (Y : Row N × Row N) : A Y^2 = ms (univ : Row m) a (F Y) :=
    Real.sq_sqrt (by rw [ms_apply]; exact expect_nonneg fun _ _ => sq_nonneg _)
  have hC (Y : Row N × Row N) : C Y^2 = ms (univ : Row m) c (G Y) :=
    Real.sq_sqrt (by rw [ms_apply]; exact expect_nonneg fun _ _ => sq_nonneg _)
  let U' := orderPrefix (Function.Embedding.refl (Fin N)) b
  let V' := orderInterval (Function.Embedding.refl (Fin N)) b d
  have hU' : U' ∈ slice N b := mem_powersetCard.mpr ⟨subset_univ _,orderPrefix_card _ (by omega)⟩
  have hV' : V' ∈ slice N d := mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ hbd⟩
  have hUV'd : Disjoint U' V' := (orderPrefix_interval (Function.Embedding.refl (Fin N)) b d).2
  have hUV' : (U'∩V').card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp hUV'd)
  have hm₁ (F₁ : Row N → ℝ) : (𝔼 Y ∈ O, F₁ Y.1) = 𝔼 Y ∈ slice N b, F₁ Y := by
    rw [← uniform_permuted_occupancy_pair hU' hV' hUV' (fun Y => F₁ Y.1)]
    exact uniform_permuted_row hU' F₁
  have hm₂ (F₁ : Row N → ℝ) : (𝔼 Y ∈ O, F₁ Y.2) = 𝔼 Y ∈ slice N d, F₁ Y := by
    rw [← uniform_permuted_occupancy_pair hU' hV' hUV' (fun Y => F₁ Y.2)]
    exact uniform_permuted_row hV' F₁
  have hp : (𝔼 Y ∈ O, A Y^2) = p*(1-p) := by
    simp_rw [hA]
    rw [show (𝔼 Y ∈ O, ms (univ : Row m) a (F Y)) =
      (𝔼 Y ∈ slice N b, ms (univ : Row m) a (fun X => f X Y-p)) from hm₁ (fun Y => ms (univ : Row m) a (fun X => f X Y-p))]
    exact product_slice_passing_ms (by omega) (by omega) P
  have hq : (𝔼 Y ∈ O, C Y^2) = q*(1-q) := by
    simp_rw [hC]
    rw [show (𝔼 Y ∈ O, ms (univ : Row m) c (G Y)) =
      (𝔼 Y ∈ slice N d, ms (univ : Row m) c (fun X => g X Y-q)) from hm₂ (fun Y => ms (univ : Row m) c (fun X => g X Y-q))]
    exact product_slice_passing_ms (by omega) (by omega) Q
  have hCS := expect_mul_sq_le_sq_mul_sq O A C
  have hcauchy : (𝔼 Y ∈ O, A Y*C Y) ≤ Real.sqrt (p*(1-p))*Real.sqrt (q*(1-q)) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [mul_pow,← hp,← hq,Real.sq_sqrt,Real.sq_sqrt]
    · exact hCS
    all_goals exact expect_nonneg fun _ _ => sq_nonneg _
  refine (abs_expect_le _ _).trans ((expect_le_expect (g := fun Y => D*A Y*C Y) fun Y _ => hpt Y).trans ?_)
  simp_rw [mul_assoc,← mul_expect]
  exact mul_le_mul_of_nonneg_left hcauchy (by positivity)

end WindowTree
