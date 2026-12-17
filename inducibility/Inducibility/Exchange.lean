module

public import Inducibility.PairDef

@[expose] public section
noncomputable section
namespace Inducibility.Model
open Finset
open scoped Classical
variable {α : Type} [Fintype α] (M : Model α) {n : ℕ}

def E (n : ℕ) (f : (Fin n → α) → Coeff) := ∑ x, M.mass x • f x

theorem E_perm (σ : Equiv.Perm (Fin n)) (f : (Fin n → α) → Coeff) :
    M.E n f = M.E n (fun x => f (x ∘ σ)) := by
  unfold E
  rw [← (Equiv.arrowCongr σ.symm (Equiv.refl α)).sum_comp (fun x => M.mass x • f x)]
  apply sum_congr rfl
  intro x _
  change M.mass (x ∘ σ) • _ = _
  have h : M.mass (x ∘ σ) = M.mass x := Equiv.prod_comp σ (fun i => M.w (x i))
  rw [h]
  rfl

theorem E_cons (f : (Fin (n+1) → α) → Coeff) :
    M.E (n+1) f = ∑ a, M.w a • M.E n (fun x => f (Fin.cons a x)) := by
  unfold E
  rw [← (Fin.consEquiv (fun _ => α)).sum_comp (fun x => M.mass x • f x), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [smul_sum]
  apply sum_congr rfl
  intro x _
  simp only [mass, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_smul]

def marked (v : α) (g : Coeff → Coeff) (e : Finset (Fin n)) :=
  M.E n fun x => if e ⊆ M.hits v x then g (Z (M.pairs x).card) else 0

theorem marked_sum (v : α) (g : Coeff → Coeff) (k : ℕ) (u : Coeff)
    (hu : ∀ e : Finset (Fin n), e.card = k → M.marked v g e = u) :
    M.E n (fun x => ((M.hits v x).card.choose k : ℝ) • g (Z (M.pairs x).card)) =
      (n.choose k : ℝ) • u := by
  trans ∑ e ∈ (univ : Finset (Fin n)).powersetCard k, M.marked v g e
  · unfold marked E
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← smul_sum, ← sum_filter]
    have hf : ((univ.powersetCard k).filter fun e => e ⊆ M.hits v x) =
        (M.hits v x).powersetCard k := by ext; simp [and_comm]
    simp only [hf, sum_const,card_powersetCard, Nat.cast_smul_eq_nsmul]
  · rw [sum_congr rfl (fun e he => hu e (mem_powersetCard.mp he).2)]
    simp [Nat.cast_smul_eq_nsmul]

theorem marked_one (v : α) (e : Finset (Fin (n+1))) (he : e.card = 1) :
    M.marked v timesW e = timesW (∑ i, (M.w i * M.A v i) • M.h (n+1) i) := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp he
  unfold marked
  rw [M.E_perm (Equiv.swap 0 i), M.E_cons]
  simp only [M.pairs_perm, singleton_subset_iff, hits, mem_filter, mem_univ, true_and,
    Function.comp_apply, Equiv.swap_apply_right, Fin.cons_zero, M.pairs_cons]
  have hw {β : Type} [Fintype β] (f : β → Coeff) : timesW (∑ i, f i) = ∑ i, timesW (f i) := by
    ext <;> simp [timesW, Prod.fst_sum, Prod.snd_sum, sum_sub_distrib]
  rw [hw]
  apply sum_congr rfl
  intro a _
  by_cases ha : M.rel v a
  · simp only [ha, ite_true, E, A, h, mul_one, hits]
    ext <;> simp [timesW, Prod.fst_sum, Prod.snd_sum, smul_eq_mul, mul_sub, sum_sub_distrib]
  · simp [ha, A, E, timesW]
    rfl

theorem marked_two (v : α) (e : Finset (Fin (n+2))) (he : e.card = 2) :
    M.marked v (timesW ∘ timesW) e = M.pairTerm n v := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp he
  let τ := Equiv.swap 0 i
  have hj : τ j ≠ 0 := by
    rw [← show τ i = 0 from Equiv.swap_apply_right _ _]
    exact τ.injective.ne hij.symm
  let σ := τ.trans (Equiv.swap (τ j) 1)
  have hi : σ i = 0 := by simp [σ,τ,Equiv.swap_apply_of_ne_of_ne hj.symm (zero_ne_one : (0 : Fin (n+2)) ≠ 1)]
  have hj' : σ j = 1 := Equiv.swap_apply_left _ _
  unfold marked
  rw [M.E_perm σ, M.E_cons]
  simp only [M.pairs_perm, insert_subset_iff, singleton_subset_iff, hits, mem_filter,
    mem_univ, true_and, Function.comp_apply, hi, hj', Fin.cons_zero]
  unfold pairTerm
  apply sum_congr rfl
  intro a _
  rw [M.E_cons, smul_sum]
  apply sum_congr rfl
  intro b _
  by_cases ha : M.rel v a <;> by_cases hb : M.rel v b <;>
    simp only [show (1 : Fin (n+2)) = Fin.succ 0 from rfl, Fin.cons_succ, Fin.cons_zero] <;>
    simp [E, A, ha, hb, mul_smul]

def approxH (m : ℕ) (v : α) : Coeff :=
  M.H (m+2) + ((m+2 : ℕ) : ℝ) • timesW (∑ i, (M.w i * M.A v i) • M.h (m+2) i) +
    ((m+2).choose 2 : ℝ) • M.pairTerm m v

theorem exchange (m : ℕ) (v : α) :
    M.E (m+2) (fun x => quadratic (M.pairs x).card (M.hits v x).card) =
      M.approxH m v := by
  have h1 := M.marked_sum v timesW 1 _ (M.marked_one (n := m+1) v)
  simp only [Nat.choose_one_right] at h1
  have h2 := M.marked_sum v (timesW ∘ timesW) 2 _ (M.marked_two (n := m) v)
  rw [approxH, ← h1, ← h2]
  simp only [quadratic, E, H, smul_add, sum_add_distrib, Function.comp_apply]

theorem truncation_avg (m : ℕ) (v : α) :
    size (M.h (m+3) v - M.approxH m v) ≤
      48 * ((m+2).choose 3 : ℝ) * M.d v * M.Dv v := by
  rw [← M.exchange, E, h]
  erw [← sum_sub_distrib]
  refine le_trans ?_ (M.triple_bound (m+2) v)
  have hsum {β : Type} [Fintype β] (f : β → Coeff) :
      size (∑ i, f i) ≤ ∑ i, size (f i) := by
    simp only [size, Prod.fst_sum, Prod.snd_sum, sum_add_distrib]
    exact add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)
  refine (hsum _).trans (sum_le_sum fun x _ => ?_)
  have hx : 0 ≤ M.mass x := prod_nonneg fun _ _ => M.pos _
  rw [← smul_sub, rec_smul hx]
  exact mul_le_mul_of_nonneg_left (truncation _ _) hx

theorem avg_h_succ (n : ℕ) :
    (∑ a, M.w a • M.h (n+1) a) = M.H (n+1) := by
  change _ = M.E (n+1) (fun x => Z (M.pairs x).card)
  rw [E_cons]
  simp only [pairs_cons, E, h]
  rfl

theorem H_one : M.H 1 = (1,0) := by
  rw [← avg_h_succ M 0]
  have hx (a : α) : M.h 1 a = (1,0) := by
    simp [h,mass,pairs,hits, Z]
  rw [show M.h 1 = fun _ => (1,0) from funext hx, ← sum_smul, M.total, one_smul]

theorem H_two : M.H 2 = (1-M.p,M.p) := by
  rw [← avg_h_succ M 1]
  have hx (a : α) : M.h 2 a = (1-M.d a,M.d a) := by
    change M.E 1 (fun x => Z ((M.pairs x).card + (M.hits a x).card)) = _
    rw [E_cons]
    have he (i : α) : M.E 0 (fun x =>
        Z ((M.pairs (Fin.cons i x : Fin 1 → α)).card +
           (M.hits a (Fin.cons i x : Fin 1 → α)).card)) = (1-M.A a i,M.A a i) := by
      simp only [E, pairs_cons]
      by_cases hi : M.rel a i <;>
        simp [A, hi, hits, filter_singleton, pairs, mass, Z]
    simp_rw [he]
    ext <;> simp [d,Prod.fst_sum,Prod.snd_sum,smul_eq_mul,mul_sub,sum_sub_distrib,M.total]
  simp_rw [hx]
  ext <;> simp [p,Prod.fst_sum,Prod.snd_sum,smul_eq_mul,mul_sub,sum_sub_distrib,M.total]

end Inducibility.Model
