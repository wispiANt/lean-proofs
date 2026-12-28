module

public import FixedProof.Greedy.Tilt

@[expose] public section

/-! Lemma 33: the tilted law of designations and the likelihood ratio of a row. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m d K L r t u : ℕ}
open Test (pos)

/-- the weights of the tilt: `1 - φ` inside and `1 + φ` outside -/
def wt (m : ℕ) (φ : Fin n → ℝ) (x : Fin n) : ℝ := if x.val < m then 1 - φ x else 1 + φ x

/-- the density of the tilted designation: independent on the two sides, on each side proportional to the product of the weights -/
noncomputable def tilt (n m t u : ℕ) (φ : Fin n → ℝ) (H R : Finset (Fin n)) : ℝ :=
  Greedy.dens (inside n m) (wt m φ) (t - 1) H * Greedy.dens (inside n m)ᶜ (wt m φ) (u + t - 1) R

/-- the offsets of the clip -/
abbrev Clip (r L : ℕ) := {l : ℤ // l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ)}

/-- the sets of a row with `D` repeats and a fixed start, through the clip -/
def rowSets (n m d K L r D : ℕ) (σ : Equiv.Perm (Fin n)) : Clip r L → Finset (Fin n) := fun l => σ • rowPos n m d D (rank K l)
/-- the sets of the uniform chain through the clip -/
def chainSets (n m d K L r : ℕ) (σ : Equiv.Perm (Fin n)) : Clip r L → Finset (Fin n) := fun l => chain m d σ (rank K l)

/-- the tilt is admissible: `ε₀` is the paper's `ε`, `κ` bounds the density of the designations, `β` is small -/
structure Mildly (r n t u m : ℕ) (φ : Fin n → ℝ) (ε₀ κ β : ℝ) : Prop where
  e0 : 0 < ε₀
  e1 : ε₀ ≤ 1
  hin : ∀ x : Fin n, x.val < m → φ x ≤ 1 - ε₀
  hout : ∀ x : Fin n, ¬ x.val < m → -1 + ε₀ ≤ φ x
  hi : ((t - 1 : ℕ) : ℝ) ≤ κ * m
  ho : ((u + t - 1 : ℕ) : ℝ) ≤ κ * (n - m : ℕ)
  k0 : 0 ≤ κ
  small : κ * (1 + √(normSq φ)) ≤ β
  hβ : 20 * r * β ≤ ε₀
  mi : √(normSq φ) ≤ β * √m
  mo : √(normSq φ) ≤ β * √(n - m : ℕ)

theorem Mildly.b0 {φ : Fin n → ℝ} {ε₀ κ β : ℝ} (g : Mildly r n t u m φ ε₀ κ β) : 0 ≤ β :=
  (mul_nonneg g.k0 (by positivity)).trans g.small

theorem wt_pos {φ : Fin n → ℝ} {ε₀ κ β : ℝ} (g : Mildly r n t u m φ ε₀ κ β) (x : Fin n) : ε₀ ≤ wt m φ x := by
  unfold wt; split
  · have := g.hin x ‹_›; linarith
  · have := g.hout x ‹_›; linarith

theorem wt_sq (m : ℕ) (φ : Fin n → ℝ) (x : Fin n) : (wt m φ x - 1) ^ 2 = φ x ^ 2 := by unfold wt; split <;> ring

theorem wt_le (m : ℕ) (φ : Fin n → ℝ) (x : Fin n) : wt m φ x ≤ 1 + √(normSq φ) := by
  have h : |wt m φ x - 1| ≤ √(normSq φ) := by
    rw [← Real.sqrt_sq_eq_abs, wt_sq]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun x => φ x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x))
  have := (abs_le.mp h).2; linarith

theorem wt_sum (φ : Fin n → ℝ) (I : Finset (Fin n)) : ∑ x ∈ I, (wt m φ x - 1) ^ 2 ≤ normSq φ := by
  simp only [wt_sq]; exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

/-- the likelihood of the designations of one side that lie in a set of positive density -/
theorem Mildly.lik {φ : Fin n → ℝ} {ε₀ κ β : ℝ} (g : Mildly r n t u m φ ε₀ κ β) (hr : 3 ≤ r) {I Z : Finset (Fin n)} (hI : IsSide n m I)
    (hZ : Z ⊆ I) {D : ℕ} (h0 : 0 < Z.card) (h1 : Z.card < I.card) (hD : D ≤ Z.card) (hκ : (D : ℝ) ≤ κ * I.card)
    (ha : (I.card : ℝ) ≤ 5 * r * Z.card) :
    avg n m (fun σ => Greedy.lik I (wt m φ) D (σ • Z)) = 1 ∧
      avg n m (fun σ => (Greedy.lik I (wt m φ) D (σ • Z) - 1) ^ 2) ≤ 2 * (10 * r * κ / ε₀) ^ 2 * normSq φ ∧
      (10 * r * κ / ε₀) ^ 2 * normSq φ ≤ 1 / 4 ∧ ∀ σ ∈ sides n m, 0 ≤ Greedy.lik I (wt m φ) D (σ • Z) := by
  have e0 := g.e0
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have M0 : (0 : ℝ) < I.card := by exact_mod_cast (by omega : 0 < I.card)
  have w0 : ∀ x ∈ I, 0 < wt m φ x := fun x _ => e0.trans_le (wt_pos g x)
  have s0 := Real.sqrt_nonneg (normSq φ)
  have nn : 0 ≤ normSq φ := sum_nonneg fun _ _ => sq_nonneg _
  have qs : √(normSq φ) ^ 2 = normSq φ := Real.sq_sqrt nn
  have small : 10 * r * κ / ε₀ * √(normSq φ) ≤ 1 / 2 := by
    have h2 : κ * √(normSq φ) ≤ β := le_trans (mul_le_mul_of_nonneg_left (by linarith) g.k0) g.small
    have h3 : 20 * r * (κ * √(normSq φ)) ≤ 20 * r * β := by gcongr
    have h4 := g.hβ
    rw [div_mul_eq_mul_div, div_le_iff₀ e0]; nlinarith
  have small' : (10 * r * κ / ε₀) ^ 2 * normSq φ ≤ 1 / 4 := by
    rw [← qs, ← mul_pow]
    have : 0 ≤ 10 * r * κ / ε₀ * √(normSq φ) := by have := g.k0; positivity
    nlinarith
  refine ⟨?_, ?_, small', fun σ hσ => ?_⟩
  · rw [avg_side hI hZ]; exact Greedy.lik_mean w0 h1.le hD
  · rw [avg_side hI hZ fun A => (Greedy.lik I (wt m φ) D A - 1) ^ 2]
    set s : ℝ := ε₀ * I.card / (10 * r) with hs
    have sp : 0 < s := by positivity
    have le : (D / s) ^ 2 * ∑ x ∈ I, (wt m φ x - 1) ^ 2 ≤ (10 * r * κ / ε₀) ^ 2 * normSq φ := by
      have : (D : ℝ) / s ≤ 10 * r * κ / ε₀ := by
        rw [hs, div_le_div_iff₀ sp e0]
        calc _ ≤ κ * I.card * ε₀ := by gcongr
          _ = _ := by rw [hs]; field_simp
      have h2 := wt_sum (m := m) φ I
      gcongr
    refine (Greedy.lik_var w0 (fun x _ => wt_le m φ x) h0 h1 hD sp (fun A hA => ?_) (le.trans (small'.trans (by norm_num)))).trans (by linarith)
    obtain ⟨_, h3⟩ := mem_powersetCard.mp hA
    have h4 : ε₀ * Z.card ≤ ∑ x ∈ A, wt m φ x := by
      rw [← h3, mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun x _ => wt_pos g x
    have h5 : (D : ℝ) * (1 + √(normSq φ)) ≤ s := by
      calc _ ≤ κ * I.card * (1 + √(normSq φ)) := by gcongr
        _ = κ * (1 + √(normSq φ)) * I.card := by ring
        _ ≤ β * I.card := by have := g.small; gcongr
        _ ≤ s := by rw [hs, le_div_iff₀ (by positivity)]; have := g.hβ; have := g.b0; nlinarith
    have h6 : 2 * s ≤ ε₀ * Z.card := by
      rw [hs, ← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  · have : σ • Z ⊆ I := by rw [← smul_side hI hσ]; exact smul_finset_subset_smul_finset hZ
    refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (LastTools.es_nonneg (fun x hx => (w0 x hx).le) _))
      (div_nonneg (LastTools.es_nonneg (fun x hx => (w0 x (this hx)).le) _) (Nat.cast_nonneg _))

theorem smul_sdiff'' (σ : Equiv.Perm (Fin n)) (X Y : Finset (Fin n)) : σ • (X \ Y) = σ • X \ σ • Y := image_sdiff _ _ σ.injective

/-! ## The positions that a row does not see -/

/-- the inside positions outside all sets of the clip -/
def Zin (n m d K L : ℕ) : Finset (Fin n) := inside n m \ start n m d (rank K L)
/-- the outside positions outside all sets (rows without repeats) or inside all sets (rows with repeats) -/
def Zout (n m d K L r D : ℕ) : Finset (Fin n) :=
  if D = 0 then (inside n m)ᶜ \ start n m d (rank K (-(((r - 1) * L : ℕ) : ℤ) + 1)) else start n m d (rank K L) ∩ (inside n m)ᶜ

theorem zin_sub : Zin n m d K L ⊆ inside n m := sdiff_subset
theorem zout_sub {D : ℕ} : Zout n m d K L r D ⊆ (inside n m)ᶜ := by unfold Zout; split <;> [exact sdiff_subset; exact inter_subset_right]

theorem sdiff_card_aux {I P : Finset (Fin n)} (hP : P ⊆ I) {c : ℝ} (h1 : P.card < I.card)
    (q : (I.card : ℝ) * (1 / P.card + 1 / (I.card - P.card)) ≤ c) : (I.card : ℝ) ≤ c * (I \ P).card := by
  have c' := card_sdiff_of_subset hP
  rw [c', Nat.cast_sub h1.le]
  have a1 : (0 : ℝ) < I.card - P.card := by rw [sub_pos]; exact_mod_cast h1
  rw [mul_add] at q
  have : (I.card : ℝ) * (1 / (I.card - P.card)) ≤ c := le_trans (le_add_of_nonneg_left (by positivity)) q
  rwa [mul_one_div, div_le_iff₀ a1] at this

theorem zin_card (s : Frame r n t u d m K L) : 0 < (Zin n m d K L).card ∧ (Zin n m d K L).card < (inside n m).card ∧
    t - 1 ≤ (Zin n m d K L).card ∧ ((inside n m).card : ℝ) ≤ 5 * r * (Zin n m d K L).card := by
  have b1 := s.B5; have b3 := s.LB; have b4 := s.K3; have b8 := s.ht
  have e : Zin n m d K L = inside n m \ pos n m d K (inside n m) L := by ext x; simp only [Zin, pos, mem_sdiff, mem_inter]; tauto
  have ph := s.ratio (.inl rfl) (l := L) (by omega) le_rfl
  have ci := s.card_in (l := L) (by omega) le_rfl
  have cI := card_inside s.mln
  have sub : pos n m d K (inside n m) L ⊆ inside n m := inter_subset_right
  rw [e]
  have c := card_sdiff_of_subset sub
  exact ⟨by omega, by omega, by omega, sdiff_card_aux sub ph.2.1 ph.2.2⟩

theorem zout_card (s : Frame r n t u d m K L) (D : ℕ) : 0 < (Zout n m d K L r D).card ∧ (Zout n m d K L r D).card < (inside n m)ᶜ.card ∧
    u + t - 1 ≤ (Zout n m d K L r D).card ∧ ((inside n m)ᶜ.card : ℝ) ≤ 5 * r * (Zout n m d K L r D).card := by
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b4 := s.K3; have b5 := s.N3'; have b8 := s.ht; have b7 := s.hL
  have cO := card_out s.mln
  have sub : ∀ l, pos n m d K (inside n m)ᶜ l ⊆ (inside n m)ᶜ := fun l => inter_subset_right
  unfold Zout
  split
  · have pl := s.ratio (.inr rfl) (l := -(((r - 1) * L : ℕ) : ℤ) + 1) (by omega) (by omega)
    have cl := s.card_ou (l := -(((r - 1) * L : ℕ) : ℤ) + 1) (by omega) (by omega)
    have e : (inside n m)ᶜ \ start n m d (rank K (-(((r - 1) * L : ℕ) : ℤ) + 1)) = (inside n m)ᶜ \ pos n m d K (inside n m)ᶜ (-(((r - 1) * L : ℕ) : ℤ) + 1) := by
      ext x; simp only [pos, mem_sdiff, mem_inter]; tauto
    rw [e]
    have c := card_sdiff_of_subset (sub (-(((r - 1) * L : ℕ) : ℤ) + 1))
    exact ⟨by omega, by omega, by omega, sdiff_card_aux (sub _) pl.2.1 pl.2.2⟩
  · have ph := s.ratio (.inr rfl) (l := L) (by omega) le_rfl
    have co := s.card_ou (l := L) (by omega) le_rfl
    change 0 < (pos n m d K (inside n m)ᶜ L).card ∧ (pos n m d K (inside n m)ᶜ L).card < _ ∧ _ ≤ (pos n m d K (inside n m)ᶜ L).card ∧ _ ≤ 5 * (r : ℝ) * (pos n m d K (inside n m)ᶜ L).card
    refine ⟨ph.1, ph.2.1, by omega, ?_⟩
    have q := ph.2.2
    have a0 : (0 : ℝ) < (pos n m d K (inside n m)ᶜ L).card := by exact_mod_cast ph.1
    have a1 : (0 : ℝ) < (inside n m)ᶜ.card - (pos n m d K (inside n m)ᶜ L).card := by rw [sub_pos]; exact_mod_cast ph.2.1
    rw [mul_add] at q
    have : ((inside n m)ᶜ.card : ℝ) * (1 / (pos n m d K (inside n m)ᶜ L).card) ≤ 5 * r :=
      le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr a1.le))) q
    rwa [mul_one_div, div_le_iff₀ a0] at this

/-- a permutation of unseen inside positions fixes all sets of the clip -/
theorem blind_in (s : Frame r n t u d m K L) {π : Equiv.Perm (Fin n)} (h : ∀ x, x ∉ Zin n m d K L → π x = x) (l : Clip r L) :
    π • start n m d (rank K l.1) = start n m d (rank K l.1) := by
  have hl := mem_Ioc.mp l.2
  have b1 := s.B5; have b2 := s.Bd
  have r1 := rank_mono K hl.2
  have e1 : ((rank K L : ℕ) : ℤ) = K + L := by unfold rank; omega
  have b3 := s.LB
  refine smul_disj h (disjoint_left.mpr fun x hx hz => ?_)
  rw [Zin, mem_sdiff, mem_inside, mem_startS (by omega)] at hz
  rw [mem_startS (by omega)] at hx; omega

theorem blind_out (s : Frame r n t u d m K L) {D : ℕ} {π : Equiv.Perm (Fin n)} (h : ∀ x, x ∉ Zout n m d K L r D → π x = x) (l : Clip r L) :
    π • start n m d (rank K l.1) = start n m d (rank K l.1) := by
  have hl := mem_Ioc.mp l.2
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b7 := s.hL
  have r1 := rank_mono K hl.2
  have r2 := rank_mono K (show -(((r - 1) * L : ℕ) : ℤ) + 1 ≤ l.1 by omega)
  have e1 : ((rank K L : ℕ) : ℤ) = K + L := by unfold rank; omega
  have r3 := rank_mono K (show -(((r - 1) * L : ℕ) : ℤ) + 1 ≤ L by omega)
  unfold Zout at h
  by_cases hD : D = 0
  · simp only [hD, ite_true] at h
    refine smul_disj h (disjoint_left.mpr fun x hx hz => ?_)
    rw [mem_sdiff, mem_compl, mem_inside, mem_startS (by omega)] at hz
    rw [mem_startS (by omega)] at hx; omega
  · simp only [hD, ite_false] at h
    refine smul_super h fun x hx => ?_
    rw [mem_inter, mem_compl, mem_inside, mem_startS (by omega)] at hx
    rw [mem_startS (by omega)]; omega

/-! ## Independent factors -/

/-- the variance of a product of two independent functions with mean one -/
theorem avg_prod {A A' : Finset (Fin n)} (hA : A ⊆ inside n m) (hA' : A' ⊆ (inside n m)ᶜ) (f g : Finset (Fin n) → ℝ)
    (hf : avg n m (fun σ => f (σ • A)) = 1) (hg : avg n m (fun σ => g (σ • A')) = 1) :
    avg n m (fun σ => (f (σ • A) * g (σ • A') - 1) ^ 2) = avg n m (fun σ => (f (σ • A) - 1) ^ 2) * avg n m (fun σ => (g (σ • A') - 1) ^ 2) +
      avg n m (fun σ => (f (σ • A) - 1) ^ 2) + avg n m fun σ => (g (σ • A') - 1) ^ 2 := by
  have i1 := avg_indep hA hA' (fun X => (f X - 1) ^ 2) fun X => (g X - 1) ^ 2
  have i2 := avg_indep hA hA' (fun X => (f X - 1) ^ 2) fun X => g X - 1
  have i3 := avg_indep hA hA' (fun X => f X - 1) fun X => (g X - 1) ^ 2
  have i4 := avg_indep hA hA' (fun X => f X - 1) fun X => g X - 1
  have za : avg n m (fun σ => f (σ • A) - 1) = 0 := by rw [avg_sub, hf, avg_const, sub_self]
  have zb : avg n m (fun σ => g (σ • A') - 1) = 0 := by rw [avg_sub, hg, avg_const, sub_self]
  rw [zb, mul_zero] at i2; rw [za, zero_mul] at i3; rw [za, zero_mul] at i4
  rw [← i1, ← avg_add, ← avg_add]
  have e : avg n m (fun σ => (f (σ • A) * g (σ • A') - 1) ^ 2) =
      avg n m (fun σ => (f (σ • A) - 1) ^ 2 * (g (σ • A') - 1) ^ 2 + (f (σ • A) - 1) ^ 2 + (g (σ • A') - 1) ^ 2) +
      (2 * avg n m (fun σ => (f (σ • A) - 1) ^ 2 * (g (σ • A') - 1)) + 2 * avg n m (fun σ => (f (σ • A) - 1) * (g (σ • A') - 1) ^ 2) +
        2 * avg n m (fun σ => (f (σ • A) - 1) * (g (σ • A') - 1))) := by
    rw [← avg_mul, ← avg_mul, ← avg_mul, ← avg_add, ← avg_add, ← avg_add]
    exact avg_congr fun σ _ => by ring
  rw [e, i2, i3, i4]; ring

end Last
