module

public import Lee.Completion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

public section

namespace Lee.Completion
open Finset Real
variable {α Y L : Type} [DecidableEq α] [Fintype Y] [DecidableEq Y] [DecidableEq L]
  {q R : ℕ} {V : Finset α} {H : Finset (Finset α)} {z : ℝ}

lemma base_bound (Y L : Type) [Fintype Y] [DecidableEq Y] [DecidableEq L] (H : Finset (Finset α))
    (hz : 0 < z) : Z (base Y L H) z ≤ Z H z ^ Fintype.card Y := by
  have he : base Y L H = univ.biUnion (fun y : Y => H.image (old (L := L) y)) := by
    ext e
    simp [base]
  rw [he, ← card_univ]
  exact Z_blocks _ _ (Z_pos hz).le hz.le
    (fun y _ => Z_copies H (f := fun v => Sum.inl (y,v)) (by intro i j h; simpa using h) hz.le)

lemma graph_bound (G : Grid Y L q R) (hq : 0 < q) (g : LinearOn V H (q+1))
    (cap : ∀ v ∈ V, deg H v ≤ R) (hz : 0 < z) :
    log (Z (graph G H (units V H R)) z) ≤
      Fintype.card Y * log (Z H z) + (deficit V H R * G.lines.card : ℝ) * log (1 + R*z) := by
  let U := units V H R
  let A := graph G H U
  let S := U ×ˢ G.lines
  let B := fun x : (α × ℕ) × L => A.filter (Sum.inr x ∈ ·)
  have hs : A ⊆ base Y L H ∪ S.biUnion B := by
    intro e he
    rcases mem_union.mp he with h|h
    · exact mem_union_left _ h
    obtain ⟨⟨y,u⟩,hu,rfl⟩ := mem_image.mp h
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (G.through y).card by rw [G.size]; exact hq)
    exact mem_union_right _ (mem_biUnion.mpr ⟨(u,l),mem_product.mpr
      ⟨(mem_product.mp hu).2, G.sub y hl⟩, mem_filter.mpr ⟨he,by simp [hl]⟩⟩)
  have hb : Z (S.biUnion B) z ≤ (1 + (R : ℝ)*z)^S.card := by
    apply Z_blocks _ _ (by positivity) hz.le
    intro x hx
    have hd : deg A (Sum.inr x) = R :=
      degree G hq g cap _ (inr_mem_disjSum.mpr hx)
    simpa only [hd] using Z_star A (Sum.inr x) hz.le
  have h := ((Z_mono hz.le hs).trans (Z_union _ _ hz.le)).trans
    (mul_le_mul (base_bound Y L H hz) hb (Z_pos hz).le (pow_pos (Z_pos hz) _).le)
  have h' := log_le_log (Z_pos hz) h
  rw [log_mul (by have := Z_pos (H := H) hz; positivity) (by positivity),
    log_pow, log_pow, show S.card = deficit V H R * G.lines.card by
      rw [show S = U ×ˢ G.lines from rfl, card_product, unit_count], Nat.cast_mul] at h'
  exact h'

end Lee.Completion

namespace Lee
open Finset Real Completion

variable {α : Type} [DecidableEq α] {V : Finset α} {H : Finset (Finset α)} {z : ℝ}

/-- Transfer any lower bound valid on regular graphs of order divisible by m.
Replacing the bound by its positive part before discarding surplus vertices
makes the statement valid even for a negative lower bound. -/
theorem transfer {m q R : ℕ} (hm : 0 < m) (hq : 0 < q) (hr : 0 < R)
    (g : LinearOn V H (q+1)) (cap : ∀ v ∈ V, deg H v ≤ R) (hz : 0 < z)
    {b : ℝ} (lower : ∀ {β : Type} [DecidableEq β] (W : Finset β) (K : Finset (Finset β)),
      Regular W K (q+1) R → m ∣ W.card → W.card * b ≤ log (Z K z)) :
    V.card * b ≤ log (Z H z) + (deficit V H R * (q : ℝ) / R) * log (1 + R*z) := by
  let Y := Grid.Point m q R
  let G := Grid.coordinate m q (⟨0,hr⟩ : Fin R)
  have use_lower {β : Type} {i : DecidableEq β} {W : Finset β} {K : Finset (Finset β)}
      (h : @Regular β i W K (q+1) R) (hh : m ∣ W.card) : W.card * b ≤ log (Z K z) :=
    @lower β i W K h hh
  let W := vertices G V (units V H R)
  let K := graph G H (units V H R)
  have hcard : Fintype.card Y = m * R^q := by simp [Y,Grid.Point]
  have hc : (0 : ℝ) < Fintype.card Y := by rw [hcard]; positivity
  have hl : G.lines.card * R = Fintype.card Y * q := G.balance
  have hm' : m ∣ G.lines.card := by
    have hq' : R^q = R^(q-1)*R := by rw [← pow_succ,Nat.sub_add_cancel hq]
    rw [hcard, hq'] at hl
    exact ⟨R^(q-1)*q, Nat.eq_of_mul_eq_mul_right hr (hl.trans (by ring))⟩
  have hw : W.card = Fintype.card Y * V.card + deficit V H R * G.lines.card := by
    unfold W vertices
    rw [card_disjSum, card_product, card_product, card_univ, unit_count]
  have hd : m ∣ W.card := by
    rw [hw, hcard]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_right hm' _)
  have hle : (Fintype.card Y : ℝ) * (V.card * b) ≤ log (Z K z) := by
    by_cases hb : 0 ≤ b
    · refine le_trans ?_ (use_lower (regular G hq g cap) hd)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show Fintype.card Y * V.card ≤ W.card by rw [hw]; omega)) hb
    exact (mul_nonpos_of_nonneg_of_nonpos hc.le
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hb))).trans
      (log_nonneg (one_le_Z _ hz.le))
  apply le_of_mul_le_mul_left _ hc
  refine (hle.trans (graph_bound G hq g cap hz)).trans (le_of_eq ?_)
  have he : (G.lines.card : ℝ) * R = Fintype.card Y * (q : ℝ) := by exact_mod_cast hl
  rw [(eq_div_iff (by positivity : (R : ℝ) ≠ 0)).mpr he]
  ring

end Lee
