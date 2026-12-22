module

public import Many.Bias
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section


open Finset
namespace EF
variable {r n t i l : ℕ} {p : ℝ}

theorem cancel_free (hp : 0 < p) {k : ℕ} (hk : k ≤ n) :
    p^n * (1+odds p)^k = p^(n-k) := by
  have h : p * (1+odds p) = 1 := by
    unfold odds
    field_simp
    linarith
  calc
    _ = p^(n-k) * (p * (1+odds p))^k := by
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
    _ = _ := by rw [h,one_pow,mul_one]

theorem single_normal (hp : 0 < p) (hi : t+r*i ≤ n) :
    p^n * single (odds p) r n t i = V p r t i := by
  unfold single V W
  rw [← mul_assoc, cancel_free hp (by omega), show n-(n-t-r*i) = t+r*i by omega]

theorem product_normal (hp : 0 < p) (hr : 0 < r) (hl : l ≤ n) :
    p^(n*r) * score (odds p) r n t l = P p r t (n-l) := by
  unfold score P W
  dsimp only
  rw [show n-l-t = n-t-l by omega, ← mul_assoc, ← mul_assoc,
    cancel_free hp (by rw [Nat.mul_comm r]; exact Nat.mul_le_mul_right r hl),
    show n*r-r*l = (n-l)*r by rw [Nat.mul_comm r, Nat.sub_mul],
    pow_mul, mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add,
    Nat.sub_add_cancel (Nat.mod_lt _ hr).le]
  simp only [mul_assoc]

theorem shape_exists (hr : 0 < r) (hn : t ≤ n) (hi : i ≤ (n-t)/r) :
    ∃ F : Family n, Shape r t i F := by
  have h := (Nat.le_div_iff_mul_le hr).mp hi
  rw [Nat.mul_comm] at h
  obtain ⟨C,_,hc⟩ := exists_subset_card_eq
    (show t+r*i ≤ (univ : PointSet n).card by simp only [card_univ,Fintype.card_fin]; omega)
  exact ⟨_,C,hc,rfl⟩

theorem Shape.value {F : Family n} (hs : Shape r t i F) (hp : 0 < p) :
    μ p F = V p r t i := by
  rw [hs.measure hp, single_normal hp]
  obtain ⟨C,hc,_⟩ := hs
  exact hc ▸ card_finset_fin_le C

theorem feasible (r n t : ℕ) (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) :
    (∀ l ≤ n-t, (∃ F : Fin r → Family n, Block t l F) ∧
      ∀ F : Fin r → Family n, Block t l F →
        Cross t F ∧ (∏ i, μ p (F i)) = P p r t (n-l)) ∧
    (∀ i ≤ (n-t)/r, (∃ F : Family n, Shape r t i F) ∧
      ∀ F : Family n, Shape r t i F →
        Cross t (fun _ : Fin r => F) ∧ μ p F = V p r t i) := by
  have h : 0 < p := by linarith
  constructor
  · intro l hl
    refine ⟨block_exists (by omega) n t l, fun F hb => ⟨hb.cross hn hl, ?_⟩⟩
    rw [hb.measure (by omega) (by omega) h,product_normal h (by omega) (by omega)]
  · exact fun _ hi => ⟨shape_exists (by omega) hn hi, fun _ hs => ⟨hs.cross hn,hs.value h⟩⟩

theorem product_attained (hr : 0 < r) (hn : t ≤ n) (hp : 0 < p) :
    ∃ F : Fin r → Family n, Cross t F ∧ (∏ i, μ p (F i)) = topP p r n t := by
  obtain ⟨l,hl,he⟩ := exists_mem_eq_sup' (s := range (n-t+1)) ⟨0,by simp⟩
    (fun l => P p r t (n-l))
  obtain ⟨F,hb⟩ := block_exists hr n t l
  rw [mem_range] at hl
  refine ⟨F,hb.cross hn (by omega),?_⟩
  rw [hb.measure hr (by omega) hp, product_normal hp hr (by omega)]
  exact he.symm

theorem diagonal_attained (hr : 0 < r) (hn : t ≤ n) (hp : 0 < p) :
    ∃ F : Family n, Cross t (fun _ : Fin r => F) ∧ μ p F = topV p r n t := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' (s := range ((n-t)/r+1)) ⟨0,by simp⟩ (V p r t)
  obtain ⟨F,hf⟩ := shape_exists hr hn (Nat.lt_succ_iff.mp (mem_range.mp hi))
  exact ⟨F,hf.cross hn,(hf.value hp).trans he.symm⟩
end EF
