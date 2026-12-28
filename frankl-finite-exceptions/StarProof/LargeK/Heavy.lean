module

public import StarProof.LargeK.Statement
public import StarProof.LargeK.Walk
public import StarProof.LargeK.Stars

@[expose] public section

open Finset
namespace StarProofLargeK
open UniformCross
variable {n r : ℕ}

/-- Families of complements. -/
def co (F : Family n) : Family n := univ.filter fun S => Sᶜ ∈ F

theorem mem_co {F : Family n} {S : PointSet n} : S ∈ co F ↔ Sᶜ ∈ F := by simp [co]

theorem card_co (F : Family n) : (co F).card = F.card :=
  card_nbij' compl compl (fun S hS => mem_co.mp hS) (fun S hS => mem_co.mpr (by simpa using hS))
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _)

theorem inter_compl_union (X : Fin r → PointSet n) :
    (univ.filter fun x => ∀ i, x ∈ (X i)ᶜ).card = n - (univ.biUnion X).card := by
  have h := card_compl (univ.biUnion X)
  rw [Fintype.card_fin] at h
  rw [← h]
  congr 1; ext x; simp

theorem co_union {t : ℕ} {F : Fin r → Family n} (h : CrossIntersecting t F) :
    UnionBound (n-t) fun i => co (F i) := by
  intro X hX
  have h1 := h (fun i => (X i)ᶜ) fun i => mem_co.mp (hX i)
  rw [inter_compl_union] at h1
  have := card_le_univ (univ.biUnion X)
  rw [Fintype.card_fin] at this
  omega

/-- Shifting keeps the union bound, the sizes of the members and the sizes of the families. -/
theorem Reachable.keeps {u d : ℕ} {F G : Fin r → Family n} (h : Reachable F G)
    (hu : UnionBound u F) (hd : ∀ i, ∀ Y ∈ F i, Y.card = d) :
    UnionBound u G ∧ (∀ i, ∀ Y ∈ G i, Y.card = d) ∧ ∀ i, (G i).card = (F i).card := by
  induction h with
  | refl => exact ⟨hu, hd, fun _ => rfl⟩
  | next _ hxy ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h1.shift_all hxy, fun i Y hY => ?_, fun i => ?_⟩
    · obtain ⟨Z, hZ, rfl⟩ := mem_image.mp hY
      rw [card_step]; exact h2 i Z hZ
    · rw [← h3 i]; exact card_image_of_injOn (step_inj _ _ _)

/-- Corollary 6 with (4.1) as a hypothesis: `r - s` families that are cross
`(t+s)`-intersecting, and the trivial bound for `s` more families. No constants are used. -/
theorem heavy {k t s : ℕ} (hsr : s ≤ r) (hk : t + s ≤ k) (hkn : k ≤ n) {x w g : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hw : w = ((n-k : ℕ) : ℝ)/((k:ℝ)-t+1))
    (hg : g = 1 - (1-x)*(((n-k : ℕ) : ℝ)/n)) (hth : g^(r-s)/x < 1)
    (hlt : (1+x*w)^(t*(r-s)) * g^((r-s)*s) / (1 - g^(r-s)/x) <
      (((n-t).choose (k-t) : ℝ) / n.choose k)^s)
    {F : Fin (r-s) → Family n} (hU : Uniform k F) (hF : CrossIntersecting (t+s) F) :
    (∏ i, (F i).card) * n.choose k ^ s < (n-t).choose (k-t) ^ r := by
  obtain ⟨d, rfl⟩ : ∃ d, n = k+d := ⟨n-k, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, k = a+t := ⟨k-t, by omega⟩
  rw [Nat.add_sub_cancel_left] at hw hg
  have hw' : w = d/((a:ℝ)+1) := by rw [hw]; push_cast; congr 1; ring
  have hw0 : 0 ≤ w := by rw [hw']; positivity
  have hdw : (d:ℝ) = w*((a:ℝ)+1) := by rw [hw']; field_simp
  have hg0 : 0 ≤ g := by
    have h1 : (d:ℝ)/((a+t+d:ℕ):ℝ) ≤ 1 := div_le_one_of_le₀ (by push_cast; linarith
      [(Nat.cast_nonneg a : (0:ℝ) ≤ a), (Nat.cast_nonneg t : (0:ℝ) ≤ t)]) (by positivity)
    have h2 : 0 ≤ (d:ℝ)/((a+t+d:ℕ):ℝ) := by positivity
    rw [hg]
    have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hx1.le)
    linarith
  obtain ⟨G, hG, hright⟩ := shift_exists (fun i => co (F i))
  obtain ⟨h1, h2, h3⟩ := hG.keeps (d := d) (co_union hF) (fun i S hS => by
    have := hU i _ (mem_co.mp hS)
    rw [card_compl, Fintype.card_fin] at this
    have := card_le_univ S
    rw [Fintype.card_fin] at this
    omega)
  have hS : a+t+d-t = a+d := by omega
  rw [hS, Nat.add_sub_cancel] at hlt ⊢
  set S : ℝ := (((a+d).choose a : ℕ) : ℝ) with hSdef
  set C : ℝ := (((a+t+d).choose (a+t) : ℕ) : ℝ) with hCdef
  have hS0 : 0 < S := by rw [hSdef]; exact_mod_cast Nat.choose_pos (by omega)
  have hC0 : 0 < C := by rw [hCdef]; exact_mod_cast Nat.choose_pos (by omega)
  have h4 := walk (t := t) (s := s) (d := d) (W := (1+x*w)^t * S) hright (by omega) h1 h2 hx0
    hx1.le hg hg0 hth (fun T hT => by
      have := wt_start (d := d) (k := a) hx0.le (by omega) hdw hw0 hT
      rwa [add_comm d a, ← Nat.choose_symm_add] at this)
  simp_rw [h3, card_co] at h4
  have key : ((∏ i, (F i).card : ℕ) : ℝ) * C^s < S^r := by
    calc _ ≤ (((1+x*w)^t * S)^(r-s) * g^((r-s)*s) * (1/(1 - g^(r-s)/x))) * C^s := by gcongr
      _ = S^(r-s) * C^s * ((1+x*w)^(t*(r-s)) * g^((r-s)*s) / (1 - g^(r-s)/x)) := by
          rw [mul_pow, ← pow_mul]; ring
      _ < S^(r-s) * C^s * (S/C)^s := by gcongr
      _ = S^((r-s)+s) := by rw [pow_add, div_pow]; field_simp
      _ = _ := by rw [Nat.sub_add_cancel hsr]
  rw [hSdef, hCdef] at key
  exact_mod_cast key

end StarProofLargeK
