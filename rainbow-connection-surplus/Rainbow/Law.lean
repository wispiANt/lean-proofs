module

public import Rainbow.Move

@[expose] public section
open Finset
namespace Rainbow
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (C : ℕ → Finset (X V)) (i : ℕ)

def sep (f : X V → Bool) (x y : X V) : ℚ := if f x = f y then 0 else 1

omit [Fintype V] [DecidableEq V] in
lemma sep_nn (f : X V → Bool) (x y) : 0 ≤ sep f x y := by unfold sep; split <;> norm_num

def reserve (n i : ℕ) : ℚ := n - 60*(n:ℚ)/K i

/-- A finite law with unnormalised rational weights. The initial total is the graph order.
Each stage retains a lower bound on the weight and an upper bound on separation mass. -/
structure Stage where
  Ω : Type u
  S : Finset Ω
  w : Ω → ℚ
  f : Ω → X V → Bool
  nn : ∀ a, 0 ≤ w a
  mass : reserve (Fintype.card V) i ≤ ∑ a ∈ S, w a
  protect : ∀ a ∈ S, Protected G C i (f a)
  lip : ∀ x y, ∑ a ∈ S, w a * sep (f a) x y ≤ L i * d G x y

variable (μ : Stage G C (i+1))

lemma filter_mass (hc : Centres G i (C i)) (T : Finset μ.Ω)
    (ht : ∀ a, a ∈ T ↔ a ∈ μ.S ∧ Aligned G C i (μ.f a)) :
    reserve (Fintype.card V) i ≤ ∑ a ∈ T, μ.w a := by
  classical
  obtain ⟨F,hF,hr,agree⟩ := forest (C i) (fun x y => d G x y ≤ 3*K i^5)
  let B := μ.S.filter fun a => ¬Aligned G C i (μ.f a)
  have rej : ∑ a ∈ B, μ.w a ≤ (F.card:ℚ)*(9*(K i:ℚ)^5) := by
    calc
      _ ≤ ∑ a ∈ μ.S, ∑ z ∈ F, μ.w a * sep (μ.f a) z.1 z.2 := by
        unfold B
        rw [sum_filter]
        apply sum_le_sum
        intro a ha
        have nn (z : X V × X V) (_ : z ∈ F) :=
          mul_nonneg (μ.nn a) (sep_nn (μ.f a) z.1 z.2)
        split
        · rename_i bad
          have h : ¬∀ z ∈ F, μ.f a z.1 = μ.f a z.2 := fun hh => bad (agree _ hh)
          push_neg at h
          obtain ⟨z,hz,ne⟩ := h
          exact le_trans (by simp [sep,ne] : μ.w a ≤ μ.w a * sep (μ.f a) z.1 z.2)
            (single_le_sum nn hz)
        · exact sum_nonneg nn
      _ ≤ ∑ _z ∈ F, 9*(K i:ℚ)^5 := by
        rw [sum_comm]
        apply sum_le_sum
        intro z hz
        have h : (d G z.1 z.2:ℚ) ≤ 3*(K i:ℚ)^5 := by exact_mod_cast hr z hz
        apply (μ.lip _ _).trans
        linarith only [mul_le_mul_of_nonneg_right (L_bounds (i+1)).2
          (Nat.cast_nonneg (α:=ℚ) (d G z.1 z.2)),h]
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have size : (F.card:ℚ)*(K i:ℚ)^6 ≤ 3*Fintype.card V := by
    exact_mod_cast (Nat.mul_le_mul_right _ hF).trans hc.size
  have hki : 0 < (K i:ℚ) := by exact_mod_cast K_pos i
  have rej' : ∑ a ∈ B, μ.w a ≤ 30*(Fintype.card V:ℚ)/K i := by
    apply rej.trans
    rw [le_div_iff₀ hki]
    linarith only [size, Nat.cast_nonneg (α:=ℚ) (Fintype.card V)]
  have hk : 2*(K i:ℚ) ≤ K (i+1) := by exact_mod_cast K_grow i
  have ratio : 60*(Fintype.card V:ℚ)/K (i+1) ≤ 30*(Fintype.card V:ℚ)/K i := by
    rw [div_le_div_iff₀ (by linarith) hki]
    linarith only [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℚ) (Fintype.card V))]
  have eq : T = μ.S.filter fun a => Aligned G C i (μ.f a) := by ext; rw [ht,mem_filter]
  have hs : ∑ a ∈ T, μ.w a + ∑ a ∈ B, μ.w a = ∑ a ∈ μ.S, μ.w a := by
    rw [eq]; exact sum_filter_add_sum_filter_not _ _ _
  have hm := μ.mass
  unfold reserve at *
  have e : 60*(Fintype.card V:ℚ)/K i = 2*(30*(Fintype.card V:ℚ)/K i) := by ring
  linarith only [hs,hm,e,ratio,rej']

def advance (hc : Centres G i (C i)) : Stage G C i := by
  classical
  let T := μ.S.filter fun a => Aligned G C i (μ.f a)
  let S := T ×ˢ radii i
  let w := fun b : μ.Ω × ℕ => rwgt i b.2 * μ.w b.1
  let f := fun b : μ.Ω × ℕ => μ.f b.1 ∘ move G C i b.2
  refine ⟨μ.Ω × ℕ,S,w,f,fun b => mul_nonneg (rwgt_nn _ _) (μ.nn _),?_,?_,?_⟩
  · unfold S w
    rw [sum_product]
    simp only [← sum_mul,rwgt_sum,one_mul]
    exact filter_mass G C i μ hc T (fun _ => mem_filter)
  · rintro ⟨a,r⟩ h
    obtain ⟨ht,hr⟩ := mem_product.mp h
    obtain ⟨ha,hf⟩ := mem_filter.mp ht
    exact update G C i hc (μ.protect a ha) hf hr
  · intro x y
    obtain ⟨a,ha⟩ := move_cost G C i x y
    unfold S
    rw [sum_product_right]
    apply le_trans _ (radius_cost i a (d G x y))
    apply sum_le_sum
    intro r hr
    let u := move G C i r x
    let v := move G C i r y
    change ∑ b ∈ T, rwgt i r * μ.w b * sep (μ.f b) u v ≤ _
    simp only [mul_assoc,← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (rwgt_nn _ _)
    rcases ha r hr with h|h
    · rw [sum_eq_zero (fun b hb => by
        have eq : μ.f b u = μ.f b v := h _ (mem_filter.mp hb).2
        simp [sep,eq])]
      exact mul_nonneg (L_pos _) (by positivity)
    · apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun b _ _ => mul_nonneg (μ.nn b) (sep_nn _ _ _)))
      apply (μ.lip u v).trans
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (L_pos _)
