module

public import FixedProof.Scores.Bridge
public import FixedProof.Scores.Step
public import FixedProof.Last.Moments

@[expose] public section

/-!
# Lemma 39 for shifted feasible families
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- `p₁` for the two sides -/
noncomputable def p1 (r : ℕ) : ℝ := 1 / (4 * r)

/-- `R` for the clip `L` -/
def RR (r L : ℕ) : ℤ := 2 * r * (((r - 1) * L : ℕ) : ℤ) + r + 3

set_option maxHeartbeats 2000000 in
/-- the numbers of Lemma 39 from assumption (S) -/
theorem Cut.numO (c : Cut r n t u d m K h η F) (hη : 5 * r ^ 2 * η ≤ 1) {L : ℕ} (hL : 1 ≤ L) (hLm : 12 * r ^ 3 * L ≤ m) :
    NumO r (IU n m).card (OV n m).card (((r - 1) * L : ℕ) : ℤ) L K ((d : ℤ) - K) (p1 r) (RR r L) ∧ (IU n m).card ≤ 2 * (OV n m).card := by
  have hr := c.hr
  have hmn : m ≤ n := by have := c.hdm; omega
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLm' : 12 * (r : ℝ) ^ 3 * L ≤ m := by exact_mod_cast hLm
  have m0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hLm'
  have h0 := c.hh
  have η0 : 0 < η := h0.trans_le c.hhη
  have e1 : (m : ℝ) = t + r * K := by exact_mod_cast c.hm
  have e2 : (u : ℝ) + n = r * d := by exact_mod_cast c.hu
  have t1 : (1 : ℝ) ≤ t := by exact_mod_cast c.ht
  have rη : r * η ≤ 1 / 100 := c.hη
  have η1 : η ≤ 1 / 100 := by nlinarith
  have hN := c.hN
  set N : ℝ := (n : ℝ) - m with hNdef
  have N1 : 0.99 * (m : ℝ) ≤ N := by nlinarith
  have N0 : 0 < N := by linarith
  have rh : r * h ≤ r * η := mul_le_mul_of_nonneg_left c.hhη r0.le
  have rh0 : 0 < r * h := by positivity
  have small : η * (r * h) ≤ r * h := by nlinarith
  have tm : (t : ℝ) ≤ 2 * (r * η) * m := by
    have := (abs_le.1 c.tm).2
    have : (t : ℝ) / m ≤ 2 * (r * η) := by linarith
    rwa [div_le_iff₀ m0] at this
  have tN : (t : ℝ) + u ≤ 2 * (r * η) * N := by
    have := (abs_le.1 c.tN).2
    have : ((t : ℝ) + u) / N ≤ 2 * (r * η) := by linarith
    rwa [div_le_iff₀ N0] at this
  have cb : ((r - 1 : ℕ) : ℝ) = r - 1 := by push_cast [Nat.cast_sub (show 1 ≤ r by omega)]; ring
  have cB : ((((r - 1) * L : ℕ) : ℤ) : ℝ) = (r - 1) * L := by push_cast; rw [cb]
  have cR : ((RR r L : ℤ) : ℝ) = 2 * r * ((r - 1) * L) + r + 3 := by unfold RR; push_cast; rw [cb]
  have hRB : ((RR r L : ℤ) : ℝ) + (((r - 1) * L : ℕ) : ℤ) ≤ m / (4 * r) := by
    rw [cB, cR, le_div_iff₀ (by positivity)]
    have a1 : 2 * r * ((r - 1) * L) + r + 3 + (r - 1) * L ≤ 3 * r ^ 2 * (L : ℝ) := by
      nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ r ^ 2 + r + 1 - (r + 3)) (by linarith : (0 : ℝ) ≤ L), mul_nonneg (by linarith : (0 : ℝ) ≤ r + 3) (by linarith : (0 : ℝ) ≤ L - 1)]
    calc _ ≤ 3 * r ^ 2 * (L : ℝ) * (4 * r) := mul_le_mul_of_nonneg_right a1 (by positivity)
      _ = 12 * r ^ 3 * L := by ring
      _ ≤ _ := hLm'
  have hKm : (m : ℝ) / (2 * r) ≤ K := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have re : (r : ℝ) * (d - K) = N + (u + t) := by rw [hNdef]; linear_combination (-1 : ℝ) * e2 + e1
  have he : N / r ≤ d - K := by rw [div_le_iff₀ r0]; have : (0 : ℝ) ≤ u := Nat.cast_nonneg u
                                nlinarith
  have mr : (m : ℝ) / (4 * r) ≤ 0.26 * (N / r) := by
    rw [show 0.26 * (N / r) = (0.26 * N) / r by ring, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have Nr : 0 < N / r := by positivity
  have utr : (t : ℝ) + u ≤ 0.4 * (N / r) := by
    refine tN.trans ?_
    rw [show 0.4 * (N / r) = (0.4 * N) / r by ring, le_div_iff₀ r0]
    nlinarith
  have cU : (IU n m).card = m := card_IU hmn
  have cV : (OV n m).card = n - m := card_OV hmn
  have cVr : ((n - m : ℕ) : ℝ) = N := by rw [Nat.cast_sub hmn]
  have hp1 : p1 r * m = m / (4 * r) := by unfold p1; ring
  have hp2 : p1 r * N = 0.25 * (N / r) := by unfold p1; field_simp; norm_num
  rw [cU, cV]
  refine ⟨⟨⟨hr, by positivity, ?_, le_rfl, by unfold p1; positivity, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · push_cast [Nat.cast_sub (show 1 ≤ r by omega)]; linarith
  · rw [hp1]
    simp only [Int.cast_natCast] at hRB ⊢
    have : (m : ℝ) / (4 * r) + m / (4 * r) = m / (2 * r) := by field_simp; norm_num
    linarith
  · have := c.hm; have := c.ht
    exact_mod_cast (by omega : r * K + 1 ≤ m)
  · have : ((RR r L : ℤ) : ℝ) + (((r - 1) * L : ℕ) : ℤ) ≤ ((d : ℤ) - K : ℤ) := by push_cast at hRB ⊢; linarith
    exact_mod_cast this
  · have : ((r : ℝ) - 1) * ((d : ℤ) - K : ℤ) + (RR r L : ℤ) + (((r - 1) * L : ℕ) : ℤ) ≤ ((n - m : ℕ) : ℤ) := by
      simp only [Int.cast_natCast, Int.cast_sub] at hRB ⊢; rw [cVr]; linarith
    exact_mod_cast this
  · have : ((n - m : ℕ) : ℝ) + 1 ≤ r * ((d : ℝ) - K) := by rw [cVr, re]; have : (0 : ℝ) ≤ u := Nat.cast_nonneg u
                                                           linarith
    exact_mod_cast this
  · rw [cVr, hp2]; push_cast at hRB ⊢; linarith
  · rw [cVr, hp2]; push_cast at hRB ⊢; linarith
  · have : (m : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) := by rw [cVr]; linarith
    exact_mod_cast this

/-- the paper's `F(X) = -b E T'`, `b = r - 1`: `T'` is the clipped cutoff of a uniform chain of the labels outside `X` -/
noncomputable def partnerMean (r m d K L : ℕ) (F : Finset (Finset (Fin n))) (X : Finset (Fin n)) : ℝ :=
  FF r (IU n m) (OV n m) (famT n m (((r - 1) * L : ℕ) : ℤ) L F) K ((d : ℤ) - K) (((r - 1) * L : ℕ) : ℤ) L (X ∩ IU n m) (X ∩ OV n m)

/-- the member of the chain at the cutoff, `X_T` -/
def atCut (r m d K L : ℕ) (F : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) := chain m d σ (rank K (cutoff r m d K L F σ))

theorem union_parts {X Y : Finset (Fin n)} (hX : X ⊆ IU n m) (hY : Y ⊆ OV n m) : (X ∪ Y) ∩ IU n m = X ∧ (X ∪ Y) ∩ OV n m = Y := by
  constructor <;> ext z <;> simp only [mem_inter, mem_union]
  · constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h2 (mem_compl.1 (hY h1))
    · intro h; exact ⟨.inl h, hX h⟩
  · constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd (hX h1) (mem_compl.1 h2)
      · exact h1
    · intro h; exact ⟨.inr h, hY h⟩

/-- **Lemma 39** for shifted feasible families, with any bound `D` for the twelfth moment of the cutoff. -/
theorem Cut.lemma39 (c : Cut r n t u d m K h η F) (hη : 5 * r ^ 2 * η ≤ 1) {L : ℕ} (hL : 1 ≤ L) (hLm : 12 * r ^ 3 * L ≤ m) {D : ℝ} (hD1 : 1 ≤ D)
    (hDm : D ≤ m) (hD : avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)| ^ 12) ≤ D ^ 12) :
    avg n m (fun σ => max ((cutoff r m d K L F σ : ℝ) - partnerMean r m d K L F (atCut r m d K L F σ)) 0) ≤ 2 ^ 37 * r ^ 10 * D ^ 2 / m ∧
      |avg n m (fun σ => partnerMean r m d K L F (atCut r m d K L F σ)) + (r - 1) * avg n m fun σ => (cutoff r m d K L F σ : ℝ)| ≤ 2 ^ 37 * r ^ 10 * D ^ 2 / m ∧
      avg n m (fun σ => |(cutoff r m d K L F σ : ℝ) - partnerMean r m d K L F (atCut r m d K L F σ)|) ≤
        -(r * avg n m fun σ => (cutoff r m d K L F σ : ℝ)) + 2 ^ 37 * r ^ 10 * D ^ 2 / m := by
  obtain ⟨hn, -⟩ := c.numO hη hL hLm
  have hmn : m ≤ n := by have := c.hdm; omega
  have hB : (0 : ℤ) ≤ (((r - 1) * L : ℕ) : ℤ) := by positivity
  set B : ℤ := (((r - 1) * L : ℕ) : ℤ) with hBdef
  set f := famT n m B L F with hf
  have nest : Nest (OV n m) B L f := famT_nest c.shifted hB (by positivity)
  have cov : NoCover r (IU n m) (OV n m) B K ((d : ℤ) - K) f := famT_noCover c.feasible hmn c.hm
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast c.hr
  have cU : ((IU n m).card : ℝ) = m := by rw [card_IU hmn]
  have R0 : (0 : ℤ) ≤ RR r L := by unfold RR; positivity
  have hBL := hn.LB
  have hK : (r - 1) * L ≤ K := by
    have := hn.toNum.room.one (j := -B) (l := 0) (by rw [abs_neg, abs_of_nonneg hB]; linarith) (by simpa using by linarith)
    have := this.1
    have h' : B ≤ K := by linarith
    rw [hBdef] at h'
    exact_mod_cast h'
  have hd : K + L ≤ d := by
    have := hn.e1
    have : (K : ℤ) + L ≤ d := by linarith [hBL.2]
    exact_mod_cast this
  have T : ∀ σ : sides n m, cutoff r m d K L F σ.1 = co f K ((d : ℤ) - K) B L (wU hmn σ) (wV hmn σ) := fun σ => cutoff_co hmn σ hK hd
  have P : ∀ σ : sides n m, partnerMean r m d K L F (atCut r m d K L F σ.1) =
      FF r (IU n m) (OV n m) f K ((d : ℤ) - K) B L (XT f K ((d : ℤ) - K) B L (wU hmn σ) (wV hmn σ)) (YT f K ((d : ℤ) - K) B L (wU hmn σ) (wV hmn σ)) := by
    intro σ
    obtain ⟨t1, t2⟩ := co_mem (f := f) hn.toNum.room (wU hmn σ) (wV hmn σ)
    have hK' : B ≤ K := by rw [hBdef]; exact_mod_cast hK
    have hd' : (K : ℤ) + L ≤ d := by exact_mod_cast hd
    unfold partnerMean atCut
    rw [T σ, chain_parts hmn σ (by linarith) (by linarith)]
    obtain ⟨p1, p2⟩ := union_parts (n := n) (m := m) (Od.im_sub (wU hmn σ) (pI _ K (co f K ((d : ℤ) - K) B L (wU hmn σ) (wV hmn σ))))
      (Od.im_sub (wV hmn σ) (pO _ ((d : ℤ) - K) (co f K ((d : ℤ) - K) B L (wU hmn σ) (wV hmn σ))))
    rw [p1, p2]; rfl
  have tr : ∀ G : ℝ → ℝ → ℝ, avg n m (fun σ => G (cutoff r m d K L F σ) (partnerMean r m d K L F (atCut r m d K L F σ))) =
      E2 (IU n m) (OV n m) fun w w' => G (co f K ((d : ℤ) - K) B L w w') (FF r (IU n m) (OV n m) f K ((d : ℤ) - K) B L (XT f K ((d : ℤ) - K) B L w w') (YT f K ((d : ℤ) - K) B L w w')) :=
    fun G => avg_E2 hmn _ _ fun σ => by rw [T σ, P σ]
  have m1 := tr fun x _ => |x| ^ 12
  rw [m1] at hD
  have key := Last.lemma39 nest hn.toNum cov hD1 (by rw [cU]; exact hDm) hD
  rw [tr fun x y => max (x - y) 0, tr fun _ y => y, tr fun x _ => x, tr fun x y => |x - y|]
  have m0 : (0 : ℝ) < m := by linarith
  rw [cU] at key
  have r0 : (0 : ℝ) < r := by linarith
  have dv : ∀ (a c : ℝ), a / (1 / c * m) = a * c / m := fun a c => by rw [one_div, inv_mul_eq_div, div_div_eq_mul_div]
  have p6 : p1 r ^ 6 = 1 / (4 * r) ^ 6 := by unfold p1; rw [div_pow, one_pow]
  have p4 : p1 r ^ 4 = 1 / (4 * r) ^ 4 := by unfold p1; rw [div_pow, one_pow]
  have x1 : 2 ^ 25 * (r : ℝ) ^ 4 * D ^ 2 / (p1 r ^ 6 * m) = 2 ^ 37 * r ^ 10 * D ^ 2 / m := by
    rw [p6, dv]; congr 1; ring
  have x2 : 2 ^ 23 * (r : ℝ) ^ 4 * D ^ 2 / (p1 r ^ 6 * m) ≤ 2 ^ 37 * r ^ 10 * D ^ 2 / m := by
    rw [← x1]; have : 0 < p1 r := by unfold p1; positivity
    gcongr <;> norm_num
  have x3 : 2048 * r * D ^ 2 / (p1 r ^ 4 * m) ≤ 2 ^ 37 * r ^ 10 * D ^ 2 / m := by
    have : 2048 * r * D ^ 2 / (p1 r ^ 4 * m) = 2 ^ 19 * r ^ 5 * D ^ 2 / m := by
      rw [p4, dv]; congr 1; ring
    rw [this]
    have r1 : (r : ℝ) ^ 5 ≤ r ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    gcongr <;> norm_num
  exact ⟨key.1.trans x2, key.2.1.trans x3, by rw [← x1]; exact key.2.2⟩

/-- **Lemma 39** in the standing situation: errors `C S² / m`, `S` the transition length. -/
theorem lemma39_family (hr : 3 ≤ r) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ {n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))},
      Cut r n t u d m K h η F → η ≤ η₀ → ∀ L : ℕ, 1 ≤ L → 12 * r ^ 3 * L ≤ m → transition r m d K F δ₀ ≤ L → (((r - 1) * L : ℕ) : ℝ) * HH h m ≤ A →
        1 ≤ transition r m d K F δ₀ → C * transition r m d K F δ₀ ≤ m →
        avg n m (fun σ => max ((cutoff r m d K L F σ : ℝ) - partnerMean r m d K L F (atCut r m d K L F σ)) 0) ≤ C * (transition r m d K F δ₀ : ℝ) ^ 2 / m ∧
        |avg n m (fun σ => partnerMean r m d K L F (atCut r m d K L F σ)) + (r - 1) * avg n m fun σ => (cutoff r m d K L F σ : ℝ)| ≤
          C * (transition r m d K F δ₀ : ℝ) ^ 2 / m ∧
        avg n m (fun σ => |(cutoff r m d K L F σ : ℝ) - partnerMean r m d K L F (atCut r m d K L F σ)|) ≤
          -(r * avg n m fun σ => (cutoff r m d K L F σ : ℝ)) + C * (transition r m d K F δ₀ : ℝ) ^ 2 / m := by
  obtain ⟨δ₁, hδ, H⟩ := Cut.moments hr
  refine ⟨δ₁, hδ, fun A hA => ?_⟩
  obtain ⟨C₀, hC₀, H1⟩ := H A hA 11
  set E := 1 + C₀ with hE
  have E1 : 1 ≤ E := by linarith
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r1 : (1 : ℝ) ≤ r ^ 10 := one_le_pow₀ (by linarith)
  refine ⟨2 ^ 37 * r ^ 10 * E ^ 2, by positivity, fun δ₀ h1 h2 => ?_⟩
  obtain ⟨c₀, η₀, -, hη₀, H2⟩ := H1 δ₀ h1 h2
  refine ⟨min η₀ (1 / (5 * r ^ 2)), by positivity, fun {n t u d m K h η F} c hη L hL hLm hS hA' hS1 hCm => ?_⟩
  have h5 : 5 * (r : ℝ) ^ 2 * η ≤ 1 := by
    have := (hη.trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  set S : ℝ := (transition r m d K F δ₀ : ℝ) with hSdef
  have S1 : 1 ≤ S := by rw [hSdef]; exact_mod_cast hS1
  have mom := (H2 c (hη.trans (min_le_left _ _)) L hS hA').1
  have D12 : avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)| ^ 12) ≤ (E * S) ^ 12 := by
    refine mom.trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (by linarith : C₀ ≤ E).trans (le_self_pow₀ E1 (by norm_num))
  have Em : E * S ≤ m := by
    refine le_trans ?_ hCm
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    nlinarith [mul_le_mul r1 E1 (by norm_num) (by positivity)]
  have key := c.lemma39 h5 hL hLm (one_le_mul_of_one_le_of_one_le E1 S1) Em D12
  have e : 2 ^ 37 * (r : ℝ) ^ 10 * (E * S) ^ 2 / m = 2 ^ 37 * r ^ 10 * E ^ 2 * S ^ 2 / m := by ring
  rwa [e] at key

end Last
