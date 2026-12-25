module

public import Shen.Structure.Sampling.Law
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace BrualdiShen.Sampling
open Finset Equiv
open scoped Classical

namespace Law

/-- One transposition of the output changes f by at most b. -/
def Swaps {α : Type*} [DecidableEq α] (f : Perm α → ℝ) (b : ℝ) : Prop :=
  ∀ σ x y, |f (swap x y * σ) - f σ| ≤ b

private theorem peel {n : ℕ} (p : Fin (n+1)) (e : Perm (Fin n)) :
    Perm.decomposeFin.symm (p,e) = swap 0 p * Perm.decomposeFin.symm (0,e) := by
  ext i
  refine congrArg Fin.val ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

private theorem conj_step {n : ℕ} (p : Fin (n+1)) (e : Perm (Fin n)) (x y : Fin n) :
    Perm.decomposeFin.symm (p,swap x y * e) =
      swap (swap 0 p x.succ) (swap 0 p y.succ) * Perm.decomposeFin.symm (p,e) := by
  rw [Equiv.swap_apply_apply]
  ext i
  refine congrArg Fin.val ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [swap_apply_of_ne_of_ne (Fin.succ_ne_zero x).symm (Fin.succ_ne_zero y).symm]
  · simp only [Perm.decomposeFin_symm_apply_succ,Perm.coe_mul,Function.comp_apply]
    congr 1
    have h : swap 0 p ((swap 0 p) (e i).succ) = (e i).succ := swap_apply_self _ _ _
    rw [show (swap 0 p)⁻¹ = swap 0 p from swap_inv _ _,h]
    exact (Fin.succ_injective n).map_swap (x := x) (y := y) (z := e i)

/-- Sampling without replacement in the order of the positions. Only the
number h of exposed positions enters the variance, not the population. -/
theorem sub_perm_fin (h : ℕ) : ∀ {n : ℕ} (f : Perm (Fin n) → ℝ) {b : ℝ}, 0 ≤ b → Swaps f b →
    (∀ σ τ : Perm (Fin n), (∀ i : Fin n, i.val < h → σ i = τ i) → f σ = f τ) →
    (unif (Perm (Fin n))).Sub f (h * (2*b)^2) := by
  induction h with
  | zero =>
    intro n f b hb _ hd
    have e (σ) : f σ = f 1 := hd σ 1 fun i hi => absurd hi (Nat.not_lt_zero _)
    have : f = fun _ => f 1 := funext e
    rw [this]
    intro t
    simp [E_const]
  | succ h ih =>
    intro n f b hb hs hd
    have nn : 0 ≤ ((h+1 : ℕ):ℝ) * (2*b)^2 := by positivity
    cases n with
    | zero =>
      have e (σ) : f σ = f 1 := hd σ 1 fun i _ => i.elim0
      have : f = fun _ => f 1 := funext e
      rw [this]
      intro t
      rw [E_const,E_const,Real.exp_le_exp]
      have := mul_nonneg (sq_nonneg t) nn
      linarith
    | succ n =>
      apply Sub.equiv (Perm.decomposeFin (n := n)).symm
      let g : Fin (n+1) × Perm (Fin n) → ℝ := fun z => f (Perm.decomposeFin.symm z)
      let κ : Fin (n+1) → Law (Perm (Fin n)) := fun _ => unif _
      have hu : unif (Fin (n+1) × Perm (Fin n)) = (unif (Fin (n+1))).bind κ := by
        unfold unif bind κ
        congr
        funext z
        simp [Fintype.card_prod,mul_comm,unif]
      change (unif _).Sub g _
      rw [hu]
      refine Sub.mono (Sub.bind (v := (2*b)^2) (w := h*(2*b)^2) ?_ ?_)
        (le_of_eq (by push_cast; ring))
      · intro p
        apply ih _ hb
        · intro σ x y
          simp only [g,conj_step]
          exact hs _ _ _
        · intro σ τ hστ
          apply hd
          intro i hi
          revert hi
          refine Fin.cases ?_ (fun i hi => ?_) i
          · simp
          · have : σ i = τ i := hστ i (by simpa using hi)
            simp [this]
      · have near (p) : |(κ p).E (fun e => g (p,e)) - (κ 0).E (fun e => g (0,e))| ≤ b := by
          have hk : κ p = κ 0 := rfl
          rw [hk,← E_sub,abs_le]
          constructor
          · rw [← (κ 0).E_const (-b)]
            refine E_mono _ fun e => ?_
            have := hs (Perm.decomposeFin.symm (0,e)) 0 p
            rw [← peel] at this
            exact (abs_le.mp this).1
          · rw [← (κ 0).E_const b]
            refine E_mono _ fun e => ?_
            have := hs (Perm.decomposeFin.symm (0,e)) 0 p
            rw [← peel] at this
            exact (abs_le.mp this).2
        apply Sub.of_bounded
        intro p
        set G := fun p => (κ p).E fun e => g (p,e) with hG
        have hm : |(unif (Fin (n+1))).E G - G 0| ≤ b := by
          rw [← (unif (Fin (n+1))).E_const (G 0),← E_sub,abs_le]
          constructor
          · rw [← (unif (Fin (n+1))).E_const (-b)]
            exact E_mono _ fun p => (abs_le.mp (near p)).1
          · rw [← (unif (Fin (n+1))).E_const b]
            exact E_mono _ fun p => (abs_le.mp (near p)).2
        have h1 := abs_le.mp (near p)
        have h2 := abs_le.mp hm
        change -b ≤ G p - G 0 ∧ G p - G 0 ≤ b at h1
        rw [abs_le]
        constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

theorem straighten {α : Type*} [Fintype α] (I : Finset α) :
    ∃ e : α ≃ Fin (Fintype.card α), ∀ a, a ∈ I ↔ (e a).val < I.card := by
  let e₀ := Fintype.equivFin α
  have hc : Fintype.card {x // x ∈ I.map e₀.toEmbedding} =
      Fintype.card {x : Fin (Fintype.card α) // x.val < I.card} := by
    rw [Fintype.card_coe,card_map]
    rw [Fintype.card_subtype]
    exact (Fin.card_filter_val_lt.trans (min_eq_right (card_le_univ I))).symm
  let u := Fintype.equivOfCardEq hc
  refine ⟨e₀.trans u.extendSubtype,fun a => ?_⟩
  constructor
  · intro ha
    exact Equiv.extendSubtype_mem u (e₀ a) (by simpa using ha)
  · intro h
    by_contra ha
    exact Equiv.extendSubtype_not_mem u (e₀ a) (by simpa using ha) h

/-- The one concentration lemma: a function of the images of the positions
in I which moves by at most b under a transposition is sub-Gaussian with
variance 4 b² |I|. -/
theorem sub_perm {α : Type*} [Fintype α] (I : Finset α) (f : Perm α → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hs : Swaps f b) (hd : ∀ σ τ : Perm α, (∀ i ∈ I, σ i = τ i) → f σ = f τ) :
    (unif (Perm α)).Sub f (I.card * (2*b)^2) := by
  obtain ⟨e,he⟩ := straighten I
  apply Sub.equiv e.permCongr.symm
  apply sub_perm_fin _ _ hb
  · intro σ x y
    have h : e.permCongr.symm (swap x y * σ) =
        swap (e.symm x) (e.symm y) * e.permCongr.symm σ := by
      ext a
      simp only [permCongr_symm_apply,Perm.coe_mul,Function.comp_apply]
      rw [show e.symm (swap x y (σ (e a))) = swap (e.symm x) (e.symm y) (e.symm (σ (e a))) from
        (e.symm.injective.map_swap (x := x) (y := y) (z := σ (e a)))]
    dsimp only
    rw [h]
    exact hs _ _ _
  · intro σ τ h
    apply hd
    intro i hi
    simp only [permCongr_symm_apply]
    rw [h _ ((he i).mp hi)]

end Law
end BrualdiShen.Sampling
