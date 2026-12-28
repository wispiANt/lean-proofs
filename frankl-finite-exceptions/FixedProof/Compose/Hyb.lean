module

public import FixedProof.Compose.Expose

@[expose] public section

/-! The rows are exposed one by one, and the scores of the others are replaced by normal variables. -/
open Finset MeasureTheory
open scoped BigOperators Pointwise

namespace Last.Comp
open Greedy Lev LastTools Last.Sc
variable {N N' r : ℕ} {ι : Type*} [Fintype ι]

/-- the direction in which the conditional means of all rows move when row `k` is exposed -/
noncomputable def dirr (w : ℕ → ι → ℝ) (r k : ℕ) : ι → ℝ := w k - (1 / ((r : ℝ) - k - 1)) • ∑ j ∈ Ico (k + 1) r, w j

/-- the conditional means of the scores when the rows before `k` are exposed -/
noncomputable def mv (w : ℕ → ι → ℝ) (r : ℕ) (y : ℕ → ℝ) (k : ℕ) : ι → ℝ :=
  ∑ j ∈ range k, y j • w j - ((∑ j ∈ range k, y j) / ((r : ℝ) - k)) • ∑ j ∈ Ico k r, w j

omit [Fintype ι] in
theorem mv_succ (w : ℕ → ι → ℝ) (y : ℕ → ℝ) {k : ℕ} (h : k + 1 < r) :
    mv w r y (k + 1) = mv w r y k + ((∑ j ∈ range k, y j) / ((r : ℝ) - k)) • dirr w r k + y k • dirr w r k := by
  have h1 : (0 : ℝ) < (r : ℝ) - k - 1 := by have : (k : ℝ) + 1 < r := by exact_mod_cast h
                                            linarith
  unfold mv dirr
  rw [sum_range_succ, sum_range_succ, sum_eq_sum_Ico_succ_bot (show k < r by omega)]
  push_cast
  set s := ∑ j ∈ range k, y j
  set x := ∑ j ∈ range k, y j • w j
  set z := ∑ j ∈ Ico (k + 1) r, w j
  have e : (s + y k) / ((r : ℝ) - (k + 1)) = s / (r - k) + (s / (r - k)) * (1 / (r - k - 1)) + y k * (1 / (r - k - 1)) := by
    have : (r : ℝ) - k ≠ 0 := by linarith
    have : (r : ℝ) - (k + 1) ≠ 0 := by linarith
    have : (r : ℝ) - k - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [e]; module

omit [Fintype ι] in
theorem mv_last (w : ℕ → ι → ℝ) (y : ℕ → ℝ) (hr : 1 ≤ r) (h : ∑ j ∈ range r, y j = 0) : mv w r y (r - 1) = ∑ j ∈ range r, y j • w j := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  unfold mv
  rw [sum_range_succ] at h
  rw [Nat.add_sub_cancel, sum_range_succ _ k, show Ico k (k + 1) = {k} by ext; simp, sum_singleton, show ((k + 1 : ℕ) : ℝ) - k = 1 by push_cast; ring, div_one,
    show ∑ j ∈ range k, y j = -y k by linarith]
  module

/-- the last `m + 1` rows are normal -/
noncomputable def GG (w : ℕ → ι → ℝ) (r : ℕ) (Q : ℝ) (H : (ι → ℝ) → ℝ) : ℕ → (ι → ℝ) → ℝ
  | 0 => H
  | m + 1 => smo √(((m + 2 : ℕ) - 1 : ℝ) / ((m + 2 : ℕ) * r) * Q) (dirr w r (r - (m + 2))) (GG w r Q H m)

theorem GG_bw {w : ℕ → ι → ℝ} {Q C : ℝ} {H : (ι → ℝ) → ℝ} {n : ℕ} (h : Bw n H C) : ∀ m, Bw n (GG w r Q H m) C
  | 0 => h
  | m + 1 => (GG_bw h m).smo

section step
variable {d : Fin N → ℝ} {d' : Fin N' → ℝ} {lab : Fin N → ℕ} {lab' : Fin N' → ℕ}

/-- the positions of row `k` -/
def Ak (lab : Fin N → ℕ) (k : ℕ) : Finset (Fin N) := univ.filter fun q => lab q = k
/-- the positions of the rows before `k` -/
def Uk (lab : Fin N → ℕ) (k : ℕ) : Finset (Fin N) := univ.filter fun q => lab q < k

/-- the score of row `k` -/
def yk (d : Fin N → ℝ) (d' : Fin N' → ℝ) (lab : Fin N → ℕ) (lab' : Fin N' → ℕ) (π : Equiv.Perm (Fin N)) (π' : Equiv.Perm (Fin N')) (k : ℕ) : ℝ :=
  sc d (π • Ak lab k) + sc d' (π' • Ak lab' k)

theorem sc_smul (d : Fin N → ℝ) (π : Equiv.Perm (Fin N)) (P : Finset (Fin N)) : sc d (π • P) = ∑ q ∈ P, d (π q) := by
  unfold sc; rw [smul_eq, sum_image fun _ _ _ _ h => π.injective h]

theorem sc_Uk (d : Fin N → ℝ) (lab : Fin N → ℕ) (π : Equiv.Perm (Fin N)) (k : ℕ) : ∑ j ∈ range k, sc d (π • Ak lab j) = sc d (π • Uk lab k) := by
  simp only [sc_smul, Ak, Uk]
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun q => lab q < k) (t := range k) (g := lab) fun q hq => by simpa using hq]
  refine sum_congr rfl fun j hj => ?_
  rw [filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext q; simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ mem_range.mp hj, h⟩, fun h => h.2⟩

theorem sum_yk (π : Equiv.Perm (Fin N)) (π' : Equiv.Perm (Fin N')) (k : ℕ) :
    ∑ j ∈ range k, yk d d' lab lab' π π' j = sc d (π • Uk lab k) + sc d' (π' • Uk lab' k) := by
  unfold yk; rw [sum_add_distrib, sc_Uk, sc_Uk]

theorem fix_smul {P : Finset (Fin N)} {g : Equiv.Perm (Fin N)} (h : ∀ q ∈ P, g q = q) (π : Equiv.Perm (Fin N)) : (π * g) • P = π • P := by
  rw [mul_smul]; congr 1; rw [smul_eq]
  exact (image_congr fun q hq => h q hq).trans image_id

/-- one row -/
theorem hyb_step (hc : ∑ x, d x = 0) (hc' : ∑ x, d' x = 0) {a ϱ : ℝ} (ha : 0 ≤ a) (hϱ : 0 ≤ ϱ) (h : ∀ x, |d x| ≤ a) (h' : ∀ x, |d' x| ≤ a)
    {Q : ℝ} (hQ : ∑ x, d x ^ 2 + ∑ x, d' x ^ 2 = Q) {m : ℕ} (hm : m + 2 < r)
    (s : Sc.Share N (Uk lab (r - (m + 2))).card (Ak lab (r - (m + 2))).card (1 / (m + 2 : ℕ)) (((m + 2 : ℕ) - 1 : ℝ) / ((m + 2 : ℕ) * r)) ϱ r)
    (s' : Sc.Share N' (Uk lab' (r - (m + 2))).card (Ak lab' (r - (m + 2))).card (1 / (m + 2 : ℕ)) (((m + 2 : ℕ) - 1 : ℝ) / ((m + 2 : ℕ) * r)) ϱ r)
    {w : ℕ → ι → ℝ} (hw : ‖dirr w r (r - (m + 2))‖ ≤ 1) {H : (ι → ℝ) → ℝ} {C : ℝ} (hH : Bw 3 H C) (V : Finset (Fin N) → Finset (Fin N') → ℝ) :
    |avg N 0 fun π => avg N' 0 fun π' => V (π • Ak lab 0) (π' • Ak lab' 0) *
        (GG w r Q H m (mv w r (yk d d' lab lab' π π') (r - (m + 1))) - GG w r Q H (m + 1) (mv w r (yk d d' lab lab' π π') (r - (m + 2))))| ≤
      C * (200 * r * (a + ϱ) * (√Q + Q)) * √(avg N 0 fun π => avg N' 0 fun π' => V (π • Ak lab 0) (π' • Ak lab' 0) ^ 2) := by
  classical
  have C0 := hH.C0
  set k := r - (m + 2) with hk
  have k1 : r - (m + 1) = k + 1 := by omega
  have k0 : 1 ≤ k := by omega
  have kr : k + 1 < r := by omega
  have tk : ((m + 2 : ℕ) : ℝ) = r - k := by rw [hk, Nat.cast_sub (by omega)]; ring
  set G := GG w r Q H m with hG
  have hGb : Bw 3 G C := GG_bw hH m
  set θ : ℝ := 1 / (m + 2 : ℕ) with hθ
  set v : ℝ := ((m + 2 : ℕ) - 1 : ℝ) / ((m + 2 : ℕ) * r) with hv
  have v0 : 0 ≤ v := by
    have : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith [show (0 : ℝ) ≤ m by positivity]
    positivity
  set u := dirr w r k with hu
  set S := Uk lab k with hS
  set S' := Uk lab' k with hS'
  -- the base point and the test
  set b : Equiv.Perm (Fin N) → Equiv.Perm (Fin N') → ι → ℝ := fun π π' =>
    mv w r (yk d d' lab lab' π π') k + ((∑ j ∈ range k, yk d d' lab lab' π π' j) / ((r : ℝ) - k)) • u with hb
  have e1 : ∀ π π', mv w r (yk d d' lab lab' π π') (k + 1) = b π π' + (sc d (π • Ak lab k) + sc d' (π' • Ak lab' k)) • u := fun π π' => mv_succ w _ kr
  have fixA : ∀ j < k, ∀ (g : Equiv.Perm (Fin N)), (∀ q ∈ S, g q = q) → ∀ π, (π * g) • Ak lab j = π • Ak lab j := fun j hj g hg π =>
    fix_smul (fun q hq => hg q (by simp only [hS, Uk, Ak, mem_filter, mem_univ, true_and] at hq ⊢; omega)) π
  have fixA' : ∀ j < k, ∀ (g : Equiv.Perm (Fin N')), (∀ q ∈ S', g q = q) → ∀ π, (π * g) • Ak lab' j = π • Ak lab' j := fun j hj g hg π =>
    fix_smul (fun q hq => hg q (by simp only [hS', Uk, Ak, mem_filter, mem_univ, true_and] at hq ⊢; omega)) π
  have mvc : ∀ y y' : ℕ → ℝ, (∀ j < k, y j = y' j) → mv w r y k = mv w r y' k ∧ ∑ j ∈ range k, y j = ∑ j ∈ range k, y' j := fun y y' hy => by
    have h1 : ∑ j ∈ range k, y j = ∑ j ∈ range k, y' j := sum_congr rfl fun j hj => hy j (mem_range.mp hj)
    refine ⟨?_, h1⟩
    unfold mv; rw [h1, sum_congr rfl fun j hj => by rw [hy j (mem_range.mp hj)]]
  have bg : ∀ g, (∀ q ∈ S, g q = q) → ∀ π π', b (π * g) π' = b π π' := fun g hg π π' => by
    obtain ⟨h1, h2⟩ := mvc (yk d d' lab lab' (π * g) π') (yk d d' lab lab' π π') fun j hj => by unfold yk; rw [fixA j hj g hg]
    simp only [hb]; rw [h1, h2]
  have bg' : ∀ g, (∀ q ∈ S', g q = q) → ∀ π π', b π (π' * g) = b π π' := fun g hg π π' => by
    obtain ⟨h1, h2⟩ := mvc (yk d d' lab lab' π (π' * g)) (yk d d' lab lab' π π') fun j hj => by unfold yk; rw [fixA' j hj g hg]
    simp only [hb]; rw [h1, h2]
  have dS : Disjoint S (Ak lab k) := by rw [hS, disjoint_left]; intro q h1 h2; simp only [Uk, Ak, mem_filter, mem_univ, true_and] at h1 h2; omega
  have dS' : Disjoint S' (Ak lab' k) := by rw [hS', disjoint_left]; intro q h1 h2; simp only [Uk, Ak, mem_filter, mem_univ, true_and] at h1 h2; omega
  -- the conditional law
  have st : (avg N 0 fun π => avg N' 0 fun π' => V (π • Ak lab 0) (π' • Ak lab' 0) * G (mv w r (yk d d' lab lab' π π') (k + 1))) =
      avg N 0 fun π => avg N' 0 fun π' => V (π • Ak lab 0) (π' • Ak lab' 0) *
        smean (univ \ π • S) (Ak lab k).card fun Z => smean (univ \ π' • S') (Ak lab' k).card fun W => G (b π π' + (sc d Z + sc d' W) • u) := by
    simp only [e1]
    rw [cond_smean dS (fun π Z => avg N' 0 fun π' => V (π • Ak lab 0) (π' • Ak lab' 0) * G (b π π' + (sc d Z + sc d' (π' • Ak lab' k)) • u)) fun π g hg => by
      funext Z; simp only [bg g hg, fixA 0 (by omega) g hg]]
    refine avg_congr fun π _ => ?_
    have e2 : ∀ Z, (avg N' 0 fun π' => V (π • Ak lab 0) (π' • Ak lab' 0) * G (b π π' + (sc d Z + sc d' (π' • Ak lab' k)) • u)) =
        avg N' 0 fun π' => smean (univ \ π' • S') (Ak lab' k).card fun W => V (π • Ak lab 0) (π' • Ak lab' 0) * G (b π π' + (sc d Z + sc d' W) • u) := fun Z =>
      cond_smean dS' (fun π' W => V (π • Ak lab 0) (π' • Ak lab' 0) * G (b π π' + (sc d Z + sc d' W) • u)) fun π' g hg => by
        funext W; simp only [bg' g hg, fixA' 0 (by omega) g hg]
    simp only [e2]
    unfold smean
    rw [← avg_comm]
    refine avg_congr fun π' _ => ?_
    simp only [mul_expect]
  have nx : ∀ π π', |(smean (univ \ π • S) (Ak lab k).card fun Z => smean (univ \ π' • S') (Ak lab' k).card fun W => G (b π π' + (sc d Z + sc d' W) • u)) -
      GG w r Q H (m + 1) (mv w r (yk d d' lab lab' π π') k)| ≤ C * errR univ univ d d' a ϱ (π • S) (π' • S') := fun π π' => by
    have s1 : Sc.Share (univ : Finset (Fin N)).card S.card (Ak lab k).card θ v ϱ r := by rw [card_univ, Fintype.card_fin]; exact s
    have s1' : Sc.Share (univ : Finset (Fin N')).card S'.card (Ak lab' k).card θ v ϱ r := by rw [card_univ, Fintype.card_fin]; exact s'
    have := next_row s1 s1' v0 hc hc' ha (fun x _ => h x) (fun x _ => h' x) (hGb.tame (b π π') u hw) (subset_univ (π • S)) (card_smul' _ _) (subset_univ (π' • S')) (card_smul' _ _)
    refine le_trans (le_of_eq ?_) this
    congr 2
    have e3 : ∑ j ∈ range k, yk d d' lab lab' π π' j = ∑ x ∈ π • S, d x + ∑ x ∈ π' • S', d' x := sum_yk π π' k
    change smo _ _ G _ = _
    unfold smo
    rw [← hv, ← hk, ← hu, hQ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hb]
    rw [e3, ← tk, hθ]
    congr 1; module
  rw [k1]
  have e4 : (avg N 0 fun π => avg N' 0 fun π' => V (π • Ak lab 0) (π' • Ak lab' 0) *
        (G (mv w r (yk d d' lab lab' π π') (k + 1)) - GG w r Q H (m + 1) (mv w r (yk d d' lab lab' π π') k))) =
      avg N 0 fun π => avg N' 0 fun π' => V (π • Ak lab 0) (π' • Ak lab' 0) *
        ((smean (univ \ π • S) (Ak lab k).card fun Z => smean (univ \ π' • S') (Ak lab' k).card fun W => G (b π π' + (sc d Z + sc d' W) • u)) -
          GG w r Q H (m + 1) (mv w r (yk d d' lab lab' π π') k)) := by
    simp only [mul_sub, avg_sub]; rw [st]
  rw [e4]
  refine (abs_avg_le _).trans ((avg_mono fun π _ => (abs_avg_le _).trans (avg_mono fun π' _ =>
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (nx π π') (abs_nonneg _)))).trans ?_)
  have cs : (avg N 0 fun π => avg N' 0 fun π' => |V (π • Ak lab 0) (π' • Ak lab' 0)| * (C * errR univ univ d d' a ϱ (π • S) (π' • S'))) ≤
      C * (√(avg N 0 fun π => avg N' 0 fun π' => V (π • Ak lab 0) (π' • Ak lab' 0) ^ 2) * √(avg N 0 fun π => avg N' 0 fun π' => errR univ univ d d' a ϱ (π • S) (π' • S') ^ 2)) := by
    simp only [mul_left_comm _ C, avg_mul]
    refine mul_le_mul_of_nonneg_left ?_ C0
    refine (avg_mono fun π _ => avg_mul_le_sqrt _ _).trans ((avg_mul_le_sqrt _ _).trans_eq ?_)
    simp only [Real.sq_sqrt (avg_nonneg fun _ _ => sq_nonneg _), sq_abs]
  refine cs.trans ?_
  have := err_sq hc hc' ha hϱ h h' (by omega) s s' hQ
  calc _ ≤ C * (√(avg N 0 fun π => avg N' 0 fun π' => V (π • Ak lab 0) (π' • Ak lab' 0) ^ 2) * (200 * r * (a + ϱ) * (√Q + Q))) := by gcongr
    _ = _ := by ring

/-- `n` rows -/
theorem hyb_upto (hc : ∑ x, d x = 0) (hc' : ∑ x, d' x = 0) {a ϱ : ℝ} (ha : 0 ≤ a) (hϱ : 0 ≤ ϱ) (h : ∀ x, |d x| ≤ a) (h' : ∀ x, |d' x| ≤ a)
    {Q : ℝ} (hQ : ∑ x, d x ^ 2 + ∑ x, d' x ^ 2 = Q)
    (s : ∀ m, m + 2 < r → Sc.Share N (Uk lab (r - (m + 2))).card (Ak lab (r - (m + 2))).card (1 / (m + 2 : ℕ)) (((m + 2 : ℕ) - 1 : ℝ) / ((m + 2 : ℕ) * r)) ϱ r)
    (s' : ∀ m, m + 2 < r → Sc.Share N' (Uk lab' (r - (m + 2))).card (Ak lab' (r - (m + 2))).card (1 / (m + 2 : ℕ)) (((m + 2 : ℕ) - 1 : ℝ) / ((m + 2 : ℕ) * r)) ϱ r)
    {w : ℕ → ι → ℝ} (hw : ∀ k, k + 1 < r → ‖dirr w r k‖ ≤ 1) {H : (ι → ℝ) → ℝ} {C : ℝ} (hH : Bw 3 H C) (V : Finset (Fin N) → Finset (Fin N') → ℝ) :
    ∀ n, n + 1 < r → |avg N 0 fun π => avg N' 0 fun π' => V (π • Ak lab 0) (π' • Ak lab' 0) *
        (H (mv w r (yk d d' lab lab' π π') (r - 1)) - GG w r Q H n (mv w r (yk d d' lab lab' π π') (r - (n + 1))))| ≤
      n * (C * (200 * r * (a + ϱ) * (√Q + Q)) * √(avg N 0 fun π => avg N' 0 fun π' => V (π • Ak lab 0) (π' • Ak lab' 0) ^ 2)) := by
  intro n
  induction n with
  | zero => intro _; simp [GG]
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := hyb_step hc hc' ha hϱ h h' hQ (by omega) (s n (by omega)) (s' n (by omega)) (hw _ (by omega)) hH V
    have e : (avg N 0 fun π => avg N' 0 fun π' => V (π • Ak lab 0) (π' • Ak lab' 0) *
        (H (mv w r (yk d d' lab lab' π π') (r - 1)) - GG w r Q H (n + 1) (mv w r (yk d d' lab lab' π π') (r - (n + 1 + 1))))) =
        (avg N 0 fun π => avg N' 0 fun π' => V (π • Ak lab 0) (π' • Ak lab' 0) *
        (H (mv w r (yk d d' lab lab' π π') (r - 1)) - GG w r Q H n (mv w r (yk d d' lab lab' π π') (r - (n + 1))))) +
        avg N 0 fun π => avg N' 0 fun π' => V (π • Ak lab 0) (π' • Ak lab' 0) *
        (GG w r Q H n (mv w r (yk d d' lab lab' π π') (r - (n + 1))) - GG w r Q H (n + 1) (mv w r (yk d d' lab lab' π π') (r - (n + 2)))) := by
      simp only [← avg_add]; congr 1; funext π; congr 1; funext π'; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    push_cast; ring

/-- all rows but the first one are replaced by normal variables, given the first one -/
theorem hyb (hr : 3 ≤ r) (hc : ∑ x, d x = 0) (hc' : ∑ x, d' x = 0) {a : ℝ} (ha : 0 ≤ a) (h : ∀ x, |d x| ≤ a) (h' : ∀ x, |d' x| ≤ a)
    {Q : ℝ} (hQ : ∑ x, d x ^ 2 + ∑ x, d' x ^ 2 = Q) {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / (8 * r)) (hN : 1 ≤ e * N) (hN' : 1 ≤ e * N')
    (hl : ∀ q, lab q < r) (hl' : ∀ q, lab' q < r)
    (s1 : ∀ k, k < r → |((N : ℝ) - (Uk lab k).card) - ((r : ℝ) - k) * N / r| ≤ e * N) (s2 : ∀ k, k < r → |((Ak lab k).card : ℝ) - N / r| ≤ e * N)
    (s1' : ∀ k, k < r → |((N' : ℝ) - (Uk lab' k).card) - ((r : ℝ) - k) * N' / r| ≤ e * N') (s2' : ∀ k, k < r → |((Ak lab' k).card : ℝ) - N' / r| ≤ e * N')
    {w : ℕ → ι → ℝ} (hw : ∀ k, k + 1 < r → ‖dirr w r k‖ ≤ 1) {H : (ι → ℝ) → ℝ} {C : ℝ} (hH : Bw 3 H C) (V : Finset (Fin N) → Finset (Fin N') → ℝ) :
    |avg N 0 fun π => avg N' 0 fun π' => V (π • Ak lab 0) (π' • Ak lab' 0) *
        (H (∑ j ∈ range r, yk d d' lab lab' π π' j • w j) - GG w r Q H (r - 2) (yk d d' lab lab' π π' 0 • dirr w r 0))| ≤
      C * (200 * r ^ 2 * (a + 16 * r * e) * (√Q + Q)) * √(avg N 0 fun π => avg N' 0 fun π' => V (π • Ak lab 0) (π' • Ak lab' 0) ^ 2) := by
  have hϱ : 0 ≤ 16 * r * e := by positivity
  have C0 := hH.C0
  have Q0 : 0 ≤ Q := by rw [← hQ]; exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have tk : ∀ m, m + 2 < r → ((m + 2 : ℕ) : ℝ) = r - (r - (m + 2) : ℕ) := fun m hm => by rw [Nat.cast_sub (by omega)]; ring
  have key := hyb_upto hc hc' ha hϱ h h' hQ (lab := lab) (lab' := lab')
    (fun m hm => share_gen hr (by omega) (by omega) he0 he hN (by have := s1 (r - (m + 2)) (by omega); rwa [← tk m hm] at this) (s2 _ (by omega)))
    (fun m hm => share_gen hr (by omega) (by omega) he0 he hN' (by have := s1' (r - (m + 2)) (by omega); rwa [← tk m hm] at this) (s2' _ (by omega))) hw hH V (r - 2) (by omega)
  have full : ∀ {n : ℕ} {l : Fin n → ℕ}, (∀ q, l q < r) → Uk l r = univ := fun hl => by ext q; simp [Uk, hl q]
  have e1 : ∀ π π', mv w r (yk d d' lab lab' π π') (r - 1) = ∑ j ∈ range r, yk d d' lab lab' π π' j • w j := fun π π' => by
    refine mv_last w _ (by omega) ?_
    rw [sum_yk, full hl, full hl', sc_smul, sc_smul, Equiv.sum_comp π d, Equiv.sum_comp π' d', hc, hc', add_zero]
  have e2 : ∀ π π', mv w r (yk d d' lab lab' π π') (r - (r - 2 + 1)) = yk d d' lab lab' π π' 0 • dirr w r 0 := fun π π' => by
    rw [show r - (r - 2 + 1) = 0 + 1 by omega, mv_succ w _ (by omega)]
    unfold mv; simp
  simp only [e1, e2] at key
  refine key.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have : ((r - 2 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le _ _
  calc _ ≤ (r : ℝ) * (C * (200 * r * (a + 16 * r * e) * (√Q + Q))) := by gcongr
    _ = _ := by ring

end step
end Last.Comp
