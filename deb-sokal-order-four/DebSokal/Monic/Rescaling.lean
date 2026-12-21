module

public import DebSokal.Monic.Consecutive
public import DebSokal.Monic.Table

/-!
# Returning to the unnormalized table

Divide the two row parameters by the derivative multiplier and recover the original rows
by multiplying by the preceding product of the `p` values. Positive row scaling transfers
all minor signs through order three. Compare Mao, arXiv:2608.29224, Theorem 4.1.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three.Gen
open Triangles Finset

def mass (p : ℕ → ℝ) (n : ℕ) := ∏ i ∈ range n, p i

lemma scale_table (a p b : ℕ → ℝ) (s : Data)
    (ha : ∀ n, s.a n = a n / b n) (hp : ∀ n, s.p n = p n / b n)
    (h : ∀ n, 0 < p n) (hb : ∀ n, 0 < b n) (n j : ℕ) :
    table a p b n j = mass p n * family s n j := by
  induction n generalizing j with
  | zero => cases j <;> simp [table,mass,family]
  | succ n ih =>
    have e : mass p (n+1) = mass p n * p n := prod_range_succ p n
    have := hb n
    have hn := h n
    cases j with
    | zero =>
      rw [table,family,e,ha,hp,ih]
      field_simp
    | succ j =>
      rw [table,family,e,ha,hp,ih,ih]
      field_simp
      ring

theorem unified {a p b : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i)
    (hb : ∀ i, 0 < b i) (hd : ∀ i, p i / b i ≤ p (i+1) / b (i+1) + 1)
    {m : ℕ} (hm : m ≤ 3) (r c : Fin m → ℕ) (hr : StrictMono r) (hc : StrictMono c) :
    0 ≤ Triangles.det (table a p b) r c ∧
      (0 < Triangles.det (table a p b) r c ↔ ∀ i, c i ≤ r i) := by
  let s : Data := ⟨fun n => a n / b n, fun n => p n / b n,
    fun n => div_pos (ha n) (hb n), fun n => div_pos (hp n) (hb n),hd⟩
  have h := varying (consecutive s) hm r c hr hc
  have e (n j : ℕ) : table a p b n j = mass p n * 1 * family s n j :=
    by rw [mul_one]; exact scale_table _ _ _ _ (fun _ => rfl) (fun _ => rfl) hp hb n j
  rw [det_scaled (p:=mass p) (q:=fun _ => 1) e]
  have t : 0 < ∏ i, mass p (r i) := prod_pos (fun _ _ => prod_pos (fun _ _ => hp _))
  simpa only [prod_const_one,one_mul,mul_one,mul_pos_iff_of_pos_left t] using
    And.intro (mul_nonneg t.le h.1) h.2

theorem constant_beta {a p : ℕ → ℝ} {β : ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) (hb : 0 < β) (hd : ∀ i, 0 ≤ p (i+1) - p i + β)
    {m : ℕ} (hm : m ≤ 3) (r c : Fin m → ℕ) (hr : StrictMono r) (hc : StrictMono c) :
    0 ≤ Triangles.det (table a p (fun _ => β)) r c ∧
      (0 < Triangles.det (table a p (fun _ => β)) r c ↔ ∀ i, c i ≤ r i) := by
  apply unified ha hp (fun _ => hb) _ hm r c hr hc
  intro i
  field_simp
  linarith [hd i]

end DebSokal.Three.Gen
