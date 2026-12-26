module
public import CrossMany.Discard
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal
namespace CrossMany
variable {r n t : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ ε : ℝ}
    {a : Fin r → ℕ}
local notation "K" => (H r ε:ℝ)
local notation "ℓ" => H r ε ^ 3

def expCut (r : ℕ) (ε : ℝ) : ℕ := 2^(4*H r ε^3)

theorem exp_big (hr : 2 ≤ r) (he : 0 < ε) : H r ε^26 ≤ expCut r ε :=
  (polynomial_exp (H_large hr he).1).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem Large.short (h : Large r ε p θ t n G a) (big : expCut r ε ≤ t) : False := by
  have m := big.trans (h.obs.size.trans (Nat.le_succ _))
  have x := h.energy_lower ((exp_big h.rows h.eps).trans m)
  apply x.not_ge
  apply h.scale_upper.trans
  have k1 : 1 ≤ H r ε := by have := (H_large h.rows h.eps).1; omega
  have u := (Nat.pow_le_pow_right k1 (by decide : 14 ≤ 26)).trans
    (polynomial_exp (H_large h.rows h.eps).1)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (Nat.mul_le_mul_right (2^(3*ℓ)) u).trans (by
    rw [← pow_add,show ℓ+3*ℓ = 4*ℓ by omega]; exact m)

theorem big_obstruction (hr : 2 ≤ r) (he : 0 < ε) (hp : Valid p) (hd : ε ≤ drift p)
    (ht : H r ε^20 ≤ t) (h : Obstruction p t n G) :
    ∃ θ a, Large r ε p θ t n G a := by
  obtain ⟨x,hx,_⟩ := root_unique hr hp (he.trans_le hd)
  obtain ⟨b,c⟩ := h.sparse hr hp hx he hd
  exact ⟨x,b,h,hr,hp,hx,he,hd,c,ht.trans (h.size.trans (Nat.le_succ _))⟩

theorem exp_rigid (hr : 2 ≤ r) (hn : t ≤ n) (he : 0 < ε)
    (hp : Valid p) (hd : ε ≤ drift p) (big : expCut r ε ≤ t)
    (F : Fin r → Family n) (hf : Best p t F) : IsBlock t F := by
  have k := (H_large hr he).1
  have ht := (Nat.pow_le_pow_right (by omega : 1 ≤ H r ε) (by decide : 20 ≤ 26)).trans
    ((exp_big hr he).trans big)
  have t2 : 2 ≤ t := (show 2 ≤ H r ε by omega).trans
    ((le_self_pow₀ (by omega : 1 ≤ H r ε) (show 20 ≠ 0 by decide)).trans ht)
  apply goal_rigid hp hn _ hf
  apply induction_step hr hp t2 hn
  intro m U h
  obtain ⟨_,_,l⟩ := big_obstruction hr he hp hd ht h
  exact l.short big

theorem checkpoint (hr : 2 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n) (he : 0 < ε)
    (hp : Valid p) (hd : ε ≤ drift p) :
    (∀ F : Fin r → Family n, Best p t F →
      (support F).card ≤ H r ε * max (H r ε ^ 5) (H r ε * t) ∧
      (¬ IsBlock t F → (support F).card ≤ H r ε ^ 2 * expCut r ε)) ∧
    (expCut r ε ≤ t → Result p n t) := by
  refine ⟨fun F hf => ⟨support_bound hr ht hn he hp hd hf,fun nb => ?_⟩,
    fun big => result_of_rigid hn hp (exp_rigid hr hn he hp hd big)⟩
  have small : t < expCut r ε := lt_of_not_ge fun big => nb (exp_rigid hr hn he hp hd big F hf)
  exact (support_lt_Ht hr ht hn he hp hd hf).le.trans
    (Nat.mul_le_mul (Nat.le_self_pow (by decide) _) small.le)

theorem checkpoint_table (hr : 2 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n) (he : 0 < ε)
    (hp : Valid p) (hd : ε ≤ drift p) :
    let L := H r ε ^ 2 * expCut r ε
    (∀ F : Fin r → Family n, ∀ v, Listed p t L F v → Cross t F ∧ score p F = v) ∧
    ∃ M : ℝ, (∃ F : Fin r → Family n, Listed p t L F M) ∧
      ∀ F : Fin r → Family n, (Cross t F → score p F ≤ M) ∧ (Best p t F ↔ Listed p t L F M) :=
  formula_of_bound hr hn hp fun F hf => ((checkpoint hr ht hn he hp hd).1 F hf).2
end CrossMany
