module

public import Shen.Long.Reserves.Dimension
import Mathlib.Tactic.Linarith

@[expose] public section
namespace BrualdiShen.Long.Reserves
open Finset

variable {k n : ℕ} {A : Board (2*k) n} {G : Groups A}

def designated (C : ∀ v, Column G v) (b : Bool) (v : Fin n) :=
  if b then (C v).increase else (C v).decrease

structure Plan (G : Groups A) (C : ∀ v, Column G v) where
  w : Fin n → Fin (factors k) → ℝ
  split : Finset (Fin n)
  choice : Fin n → Fin (factors k)
  nonneg : ∀ v t, 0 ≤ w v t
  norm : ∀ v, ∑ t, w v t = 1
  fixed : ∀ v ∉ split, ∀ t, w v t = if choice v = t then 1 else 0
  small : split.card < (2*k)^2
  skew : ∀ i j, ∑ v, ∑ t, w v t * ((matching C t).weight i j v : ℝ) = 0
  mass : ∀ p ∈ crossings A G.x G.y G.ref, ∀ b,
    ∑ v ∈ G.group p, w v (designated C b v) = reserve k

theorem Plan.bound {C : ∀ v, Column G v} (P : Plan G C)
    {p} (hp : p ∈ crossings A G.x G.y G.ref) (b : Bool) :
    reserve k - (2*k)^2 ≤
      (survivors (G.group p) P.split P.choice (designated C b)).card := by
  have hs := surviving_mass _ _ _ _ _ P.nonneg P.norm P.fixed (P.mass p hp b)
  have hn := P.small
  omega

private theorem count (B : Finset (Fin n)) (pick : Fin n → Fin (factors k))
    (w : Fin n → Fin (factors k) → ℝ) :
    ∑ v, ∑ t, w v t * (if v ∈ B then if t = pick v then (1 : ℝ) else 0 else 0) =
      ∑ v ∈ B, w v (pick v) := by
  simp only [mul_ite,mul_one,mul_zero]
  rw [← show univ.filter (· ∈ B) = B by simp,sum_filter]
  apply sum_congr rfl
  intro v _
  by_cases h : v ∈ B <;> simp [h]

theorem sparsePlan (h : Balanced A) (hk : 2 ≤ k) (G : Groups A) (C : ∀ v, Column G v) :
    Nonempty (Plan G C) := by
  let V (v : Fin n) (t : Fin (factors k)) : Constraints G → ℝ :=
    Sum.elim (fun p => (matching C t).weight p.val.1 p.val.2 v)
      (fun p => if v ∈ G.group p.1.val then if t = designated C p.2 v then 1 else 0 else 0)
  have hq : factors k ≠ 0 := by unfold factors; split <;> omega
  have hn : ∀ _v : Fin n, ∑ _t : Fin (factors k), uniform k = 1 := by
    intro _
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,uniform,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq)]
  obtain ⟨w,S,a,hw,hn',he,hs,ha⟩ :=
    simplex V (fun _ _ => uniform k) (fun _ _ => by unfold uniform; positivity) hn
  refine ⟨⟨w,S,a,hw,hn',ha,hs.trans_lt (dimension h hk G),?_,?_⟩⟩
  · let z (i j : Fin (2*k)) := ∑ v, ∑ t, w v t * ((matching C t).weight i j v : ℝ)
    have hup (i j) (hij : i < j) : z i j = 0 := by
      have eq := he (.inl ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩⟩)
      change z i j = ∑ v, ∑ t, uniform k * ((matching C t).weight i j v : ℝ) at eq
      rw [eq,sum_comm]
      have hh := aggregate h hk C i j
      unfold Matching.skew at hh
      simp only [← mul_sum,← Int.cast_sum,hh,Int.cast_zero,mul_zero]
    have hrev (i j) : z i j = -z j i := by
      unfold z
      simp only [Matching.antisymm _ j i,Int.cast_neg,mul_neg,sum_neg_distrib]
    intro i j
    change z i j = 0
    rcases lt_trichotomy i j with hl|rfl|hr
    · exact hup i j hl
    · linarith [hrev i i]
    · rw [hrev,hup j i hr,neg_zero]
  intro p hp b
  have eq := he (.inr (⟨p,hp⟩,b))
  simp only [V,Sum.elim_inr] at eq
  rw [count,count] at eq
  rw [eq]
  simpa using group_mass (G := G) hk hp (designated C b)

end BrualdiShen.Long.Reserves
