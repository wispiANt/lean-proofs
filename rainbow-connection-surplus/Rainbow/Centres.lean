module

public import Rainbow.Mixed

@[expose] public section
open Finset
namespace Rainbow
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

structure Centres (i : ℕ) (C : Finset (X V)) : Prop where
  sym : ∀ u ∈ C, neg u ∈ C
  size : C.card * K i ^ 6 ≤ 3 * Fintype.card V
  cover : ∀ x y, y ∈ near G i x →
    (K i ^ 6 < (near G i x).card ∨ ¬ Balanced G i x) →
    ∃ c ∈ C, d G (x,false) c ≤ 6*K i^2 ∧ d G (y,true) c ≤ 6*K i^2

lemma centres (ho : Ore G 1024) (i : ℕ) : ∃ C, Centres G i C := by
  obtain ⟨B,hB,hb⟩ := mixed G ho i
  obtain ⟨P,hP,hp⟩ := packed G ho i (K i ^ 6)
  let C := (B ∪ P) ×ˢ (univ : Finset Bool)
  refine ⟨C,?_,?_,?_⟩
  · intro u hu
    exact mem_product.mpr ⟨(mem_product.mp hu).1,mem_univ _⟩
  · have hk : 36 ≤ K i := le_trans (by decide) (K_ge _)
    have hh : 2 * B.card * K i ^ 6 ≤ Fintype.card V := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 18 * K i ^ 2 by have := K_pos i; positivity)
      apply le_trans _ (show B.card * K i ^ 9 ≤ Fintype.card V * (18 * K i ^ 2) by
        linarith only [hB])
      linarith only [Nat.mul_le_mul_left (B.card*K i^8) hk]
    unfold C
    rw [card_product,card_univ,Fintype.card_bool]
    linarith only [Nat.mul_le_mul_right (K i ^ 6) (card_union_le B P), hh, hP]
  · intro x y hy bad
    have aux : ∃ c ∈ B ∪ P, d G (x,false) (c,false) ≤ 4*K i^2 := by
      rcases bad with h|h
      · obtain ⟨c,hc,hd⟩ := hp x h
        exact ⟨c,mem_union_right _ hc,hd⟩
      · exact ⟨x,mem_union_left _ (by_contra fun hx => h (hb x hx)),by simp⟩
    obtain ⟨c,hc,hd⟩ := aux
    refine ⟨(c,false),mem_product.mpr ⟨hc,mem_univ _⟩,by omega,?_⟩
    have a := tri G (y,true) (x,false) (c,false)
    rw [d_comm G (y,true) (x,false)] at a
    have b := close G ho hy
    omega

def slack : ℕ → ℕ
  | 0 => 0
  | i+1 => 2*K i^5

lemma slack_small (i : ℕ) : 6*K i^2 + slack i ≤ K i^3 := by
  cases i with
  | zero => decide
  | succ i =>
    rw [K_succ,slack,← pow_mul,← pow_mul]
    have h : 8 ≤ K i := le_trans (by decide) (K_ge i)
    have a : K i ^ 4 ≤ K i ^ 5 := Nat.pow_le_pow_right (K_pos _) (by decide)
    norm_num
    linarith only [Nat.mul_le_mul_right (K i ^ 5) h,a]

lemma slack_step (i : ℕ) : slack i + K i^5 ≤ slack (i+1) := by
  have a := slack_small i
  have b : K i ^ 3 ≤ K i ^ 5 := Nat.pow_le_pow_right (K_pos _) (by decide)
  rw [slack]
  omega

def IsCut (f : X V → Bool) := ∀ u, f (neg u) = !f u

def Protected (C : ℕ → Finset (X V)) (i : ℕ) (f : X V → Bool) :=
  IsCut f ∧ ∀ j ≥ i, ∀ c ∈ C j, ∀ u v,
    d G u c ≤ 6*K j^2 + slack i → d G v c ≤ 6*K j^2 + slack i → f u = f v
