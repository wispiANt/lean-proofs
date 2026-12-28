module

public import FixedProof.Locate.MeanLS
public import FixedProof.Locate.Nbd

@[expose] public section

/-!
# Lemma 53 (a)

The neighbourhoods of a family close to `H_c` have means close to the mean of the family.
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

/-- numbers of the last range: `r d = n + u`, `(2 t + u + r) / n ≤ q`, `q³ ≤ θ⁴` -/
structure Reg (r n d t u : ℕ) (p₀ q θ : ℝ) : Prop where
  hn : r * d = n + u
  room : 2 * (u + t) + r ≤ r * d
  lo : p₀ ≤ (d : ℝ) / n
  hi : (d : ℝ) / n ≤ 1 - p₀
  big : 16 ≤ n
  share : ((2 * t + u + r : ℕ) : ℝ) ≤ q * n
  q1 : q ≤ 1 / 2
  θ0 : 0 ≤ θ
  θ1 : θ ≤ 1
  qθ : q ^ 3 ≤ θ ^ 4

lemma Reg.num {r n d t u : ℕ} {p₀ q θ : ℝ} (R : Reg r n d t u p₀ q θ) {s : ℕ} (h : s ≤ t) : Num r n d (s - 1) (u + (s - 1)) p₀ q θ where
  hn := by have := R.hn; omega
  room := by have := R.room; omega
  lo := R.lo
  hi := R.hi
  big := R.big
  share := by
    refine le_trans ?_ R.share
    exact_mod_cast (by omega : s - 1 + (u + (s - 1)) + r ≤ 2 * t + u + r)
  q1 := R.q1
  θ0 := R.θ0
  θ1 := R.θ1
  qθ := R.qθ

variable {n d : ℕ}

lemma vf_ge {p₀ : ℝ} (hp : 0 < p₀) (h0 : 0 < d) (h : d < n) (lo : p₀ ≤ (d : ℝ) / n) (hi : (d : ℝ) / n ≤ 1 - p₀) : p₀ ^ 2 ≤ vf n d := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have e : (d : ℝ) / n * (1 - d / n) ≤ vf n d := by
    unfold vf
    have : (d : ℝ) / n * (1 - d / n) = d * (n - d) / (n * n) := by field_simp
    rw [this]
    have dn : (d : ℝ) < n := by exact_mod_cast h
    have d0 : (0 : ℝ) < d := by exact_mod_cast h0
    exact div_le_div_of_nonneg_left (mul_nonneg d0.le (by linarith)) (mul_pos n0 (by linarith)) (mul_le_mul_of_nonneg_left (by linarith) n0.le)
  refine le_trans ?_ e
  nlinarith

theorem nbd_mean {r : ℕ} (hr : 3 ≤ r) {p₀ : ℝ} (hp : 0 < p₀) : ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧
    ∀ {n d t u t' s : ℕ} {q θ : ℝ} (_ : Reg r n d t u p₀ q θ) (F : Finset (Finset (Fin n))) (c : Fin n → ℝ) (γ η B : ℝ),
      Last.Shifted F → Last.Feasible r t' F → t' ≤ t → r * s < t' → Dir c γ → 0 ≤ γ → γ ≤ ε → q ≤ ε →
      (E d fun X => |Last.ind F X - half c X|) ≤ ε → ∑ x, (dir d (Last.ind F) x - c x) ^ 2 ≤ η → 0 ≤ B → 1 / 2 - B ≤ E d (Last.ind F) →
      E d (Last.ind (nbi F s)) - E d (Last.ind F) ≤ ε →
      E d (Last.ind (nbi F s)) - E d (Last.ind F) ≤ C * (γ + θ + η + B) := by
  obtain ⟨κ₂, k0, k1, C₁, ε₁, C11, ε10, ε12, M⟩ := mean_bound hr hp
  obtain ⟨C₂, ε₂, C21, ε20, L⟩ := mean_ls hr hp
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + √(2 * momC 4) / p₀ ^ 2 := ⟨_, rfl⟩
  have K1 : 1 ≤ K := by have : 0 ≤ √(2 * momC 4) / p₀ ^ 2 := by positivity
                        linarith
  refine ⟨2 * (C₂ + 2 * C₂ * C₁ + C₁), min (min ε₁ (ε₂ / 2)) (1 / (4 * C₂ * K) ^ 2), by nlinarith, by positivity,
    fun {n d t u t' s q θ} R F c γ η B hs hf ht hst hc γ0 hγ hq hζ hη B0 hB he => ?_⟩
  have m1 : ∀ {x : ℝ}, x ≤ min (min ε₁ (ε₂ / 2)) (1 / (4 * C₂ * K) ^ 2) → x ≤ ε₁ := fun h => h.trans ((min_le_left _ _).trans (min_le_left _ _))
  have m2 : ∀ {x : ℝ}, x ≤ min (min ε₁ (ε₂ / 2)) (1 / (4 * C₂ * K) ^ 2) → x ≤ ε₂ / 2 := fun h => h.trans ((min_le_left _ _).trans (min_le_right _ _))
  have N := R.num ht
  have N' := R.num (s := t' - r * s) (by omega)
  obtain ⟨d0, dn⟩ := N.d0 hp
  obtain ⟨a1, -, -, a4⟩ := M N F c γ η B hs hf (by omega) hc γ0 (m1 hγ) (m1 hq) (m1 hζ) hη B0 hB
  have x0 : 0 ≤ E d (famB F c (κ₂ / (2 * (r - 1)))) := E_nonneg fun X _ => (famB_mem _ _ _ _).1
  have y0 : 0 ≤ E d (famD F c) := E_nonneg fun X _ => (famD_mem _ _ _).1
  have a2 : |E d (Last.ind F) - 1 / 2| ≤ C₁ * (γ + θ + η + B) := by linarith
  obtain ⟨e, hed⟩ : ∃ e, e = E d (Last.ind (nbi F s)) - E d (Last.ind F) := ⟨_, rfl⟩
  rw [← hed] at he ⊢
  have inc : ∀ X, Last.ind F X ≤ Last.ind (nbi F s) X := fun X => ind_mono (nbi_mono F (Nat.zero_le s)) X
  have eE : e = E d fun X => Last.ind (nbi F s) X - Last.ind F X := by rw [hed, E_sub]
  have e0 : 0 ≤ e := by rw [eE]; exact E_nonneg fun X _ => sub_nonneg.2 (inc X)
  have near : (E d fun X => |Last.ind (nbi F s) X - half c X|) ≤ ε₂ := by
    have : (E d fun X => |Last.ind (nbi F s) X - half c X|) ≤ e + E d fun X => |Last.ind F X - half c X| := by
      rw [eE, ← E_add]; refine E_mono fun X _ => ?_
      have := abs_add_le (Last.ind (nbi F s) X - Last.ind F X) (Last.ind F X - half c X)
      rw [abs_of_nonneg (sub_nonneg.2 (inc X))] at this
      refine le_trans (le_of_eq ?_) this; congr 1; ring
    linarith [m2 he, m2 hζ]
  have b1 := L N' (nbi F s) c γ (nbi_shifted hs s) (nbi_feasible hf s) (by omega) hc γ0 (by linarith [m2 hγ]) (by linarith [m2 hq]) near
  have b2 : layerSq d (fun X => Last.ind (nbi F s) X - half c X) ≤ 2 * layerSq d (fun X => Last.ind F X - half c X) + 2 * (K * pw e) := by
    have h1 := layerSq_add_le d0 dn (fun X => Last.ind F X - half c X) fun X => Last.ind (nbi F s) X - Last.ind F X
    have h2 := layerSq_event d0 dn (e := fun X => Last.ind (nbi F s) X - Last.ind F X) (g := fun X => Last.ind (nbi F s) X - Last.ind F X)
      (fun X => ⟨sub_nonneg.2 (inc X), by linarith [Last.ind_le_one (nbi F s) X, Last.ind_nonneg F X]⟩) fun X => (abs_of_nonneg (sub_nonneg.2 (inc X))).le
    rw [← eE] at h2
    have h3 : 1 + √(2 * momC 4) / vf n d ≤ K := by
      rw [hK]; have := vf_ge hp d0 dn N.lo N.hi; gcongr
    have h4 : layerSq d (fun X => Last.ind (nbi F s) X - Last.ind F X) ≤ K * pw e := h2.trans (mul_le_mul_of_nonneg_right h3 (pw_nonneg e0))
    have e1 : (fun X => Last.ind F X - half c X + (Last.ind (nbi F s) X - Last.ind F X)) = fun X => Last.ind (nbi F s) X - half c X := by ext X; ring
    rw [e1] at h1; linarith
  have K0 : 0 < K := by linarith
  have pe : C₂ * (2 * (K * pw e)) ≤ e / 2 := by
    have : √e ≤ 1 / (4 * C₂ * K) := Real.sqrt_le_iff.2 ⟨by positivity, by rw [div_pow, one_pow]; exact he.trans (min_le_right _ _)⟩
    calc C₂ * (2 * (K * pw e)) = 2 * C₂ * K * e * √e := by unfold pw; ring
      _ ≤ 2 * C₂ * K * e * (1 / (4 * C₂ * K)) := by gcongr
      _ = _ := by field_simp; ring
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = γ + θ + η + B := ⟨_, rfl⟩
  rw [← hZ] at a2 a4 ⊢
  have η0 : 0 ≤ η := (sum_nonneg fun _ _ => sq_nonneg _).trans hη
  have gz : γ + θ ≤ Z := by linarith
  have c1 := mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ C₂)
  have c2 := mul_le_mul_of_nonneg_left a4 (by linarith : 0 ≤ C₂)
  have c3 := mul_le_mul_of_nonneg_left gz (by linarith : 0 ≤ C₂)
  have c4 := (abs_le.1 a2).1
  have t1 : 2 * (C₂ + 2 * C₂ * C₁ + C₁) * Z = 2 * (C₂ * Z) + 4 * (C₂ * (C₁ * Z)) + 2 * (C₁ * Z) := by ring
  rw [t1]
  rw [mul_add] at b1 c1
  linarith

/-- the direction of a shifted family is nondecreasing -/
lemma cen_mono {F : Finset (Finset (Fin n))} (hs : Last.Shifted F) : Monotone (cen d (Last.ind F)) := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have : 0 ≤ E d fun X => Last.ind F X * (one y X - one x X) := by
    let u : Finset (Fin n) → ℝ := fun X => if x ∈ X ∧ y ∉ X then Last.ind F X else 0
    let v : Finset (Fin n) → ℝ := fun X => if y ∈ X ∧ x ∉ X then Last.ind F X else 0
    have e1 : E d (fun X => Last.ind F X * (one y X - one x X)) = E d v - E d u := by
      rw [← E_sub]; refine E_congr fun X _ => ?_
      simp only [u, v, one]; by_cases h1 : x ∈ X <;> by_cases h2 : y ∈ X <;> simp [h1, h2]
    have e2 : E d v = E d fun X => v (X.map (Equiv.swap x y).toEmbedding) := (E_perm _ _).symm
    rw [e1, e2, ← E_sub]
    refine E_nonneg fun X _ => ?_
    have m1 : x ∈ X.map (Equiv.swap x y).toEmbedding ↔ y ∈ X := by rw [mem_map_equiv]; simp
    have m2 : y ∈ X.map (Equiv.swap x y).toEmbedding ↔ x ∈ X := by rw [mem_map_equiv]; simp
    simp only [u, v, m1, m2]
    by_cases h : x ∈ X ∧ y ∉ X
    · rw [if_pos h, if_pos h, sub_nonneg]
      unfold Last.ind
      split
      · rename_i hF
        rw [if_pos]
        have := hs X hF x y hlt h.1 h.2
        convert this using 1
        ext z
        rw [mem_insert, mem_erase, mem_map_equiv, Equiv.symm_swap]
        by_cases z1 : z = x
        · subst z1; simp [h.2, hlt.ne]
        · by_cases z2 : z = y
          · subst z2; simp [h.1]
          · rw [Equiv.swap_apply_of_ne_of_ne z1 z2]; simp [z1, z2]
      · split <;> norm_num
    · rw [if_neg h, if_neg h, sub_self]
  have e : cen d (Last.ind F) y - cen d (Last.ind F) x = E d fun X => Last.ind F X * (one y X - one x X) := by
    unfold cen; rw [← E_sub]; refine E_congr fun X _ => ?_; ring
  linarith

/-- the largest entry of the direction is a gain of one step -/
lemma entry_gain (F : Finset (Finset (Fin n))) (h0 : 0 < n) (x : Fin n) :
    |cen d (Last.ind F) x| ≤ E d (Last.ind (nb F)) - E d (Last.ind F) := by
  have g : ∀ x y : Fin n, cen d (Last.ind F) x - cen d (Last.ind F) y ≤ E d (Last.ind (nb F)) - E d (Last.ind F) := fun x y => by
    have := nb_gain (d := d) F x y
    have e : cen d (Last.ind F) x - cen d (Last.ind F) y = E d fun X => Last.ind F X * (one x X - one y X) := by
      unfold cen; rw [← E_sub]; refine E_congr fun X _ => ?_; ring
    linarith
  have s0 := sum_cen (d := d) (Last.ind F) h0
  have n0 : (0 : ℝ) < n := by exact_mod_cast h0
  have h1 := sum_le_sum fun y (_ : y ∈ univ) => g x y
  have h2 := sum_le_sum fun y (_ : y ∈ univ) => g y x
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, s0] at h1 h2
  rw [abs_le]; constructor <;> nlinarith

end Locate
