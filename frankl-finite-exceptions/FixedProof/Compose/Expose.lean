module

public import FixedProof.Compose.Next
public import FixedProof.Compose.Share
public import FixedProof.Compose.Smooth
public import FixedProof.Compose.Two

@[expose] public section

/-! The labels at the positions `B` are a uniform set of the labels that are not at the positions `S`. The error of one conditional law in the mean. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Comp
open Greedy Lev LastTools Last.Sc
variable {N N' : ℕ}

theorem cond_smean {S B : Finset (Fin N)} (hd : Disjoint S B) (Ψ : Equiv.Perm (Fin N) → Finset (Fin N) → ℝ)
    (h : ∀ π g : Equiv.Perm (Fin N), (∀ q ∈ S, g q = q) → Ψ (π * g) = Ψ π) :
    (avg N 0 fun π => Ψ π (π • B)) = avg N 0 fun π => smean (univ \ π • S) B.card (Ψ π) := by
  classical
  set t : Fin (Sᶜ).card ↪ Fin N := ((Sᶜ).orderEmbOfFin rfl).toEmbedding with ht
  have rt : ∀ q, q ∈ Set.range t ↔ q ∈ Sᶜ := fun q => by
    have := (Sᶜ).range_orderEmbOfFin rfl
    have h' : q ∈ Set.range ((Sᶜ).orderEmbOfFin rfl) ↔ q ∈ Sᶜ := by rw [this]; rfl
    exact h'
  rw [avg_cond t]
  refine avg_congr fun π _ => ?_
  have fx : ∀ g, ∀ q ∈ S, lif t g q = q := fun g q hq => lif_out t g (by rw [rt]; simpa using hq)
  simp only [h _ _ (fx _)]
  set B₀ : Finset (Fin (Sᶜ).card) := univ.filter fun i => t i ∈ B with hB₀
  have mB : B₀.map t = B := by
    ext q; simp only [hB₀, mem_map, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨i, h1, h2⟩ => h2 ▸ h1, fun hq => ?_⟩
    obtain ⟨i, hi⟩ := (rt q).mpr (mem_compl.mpr (disjoint_right.mp hd hq))
    exact ⟨i, hi ▸ hq, hi⟩
  set f : Fin (Sᶜ).card ↪ Fin N := t.trans π.toEmbedding with hf
  have e1 : ∀ g : Equiv.Perm (Fin (Sᶜ).card), (π * lif t g) • B = (g • B₀).map f := fun g => by
    rw [← mB]; ext y
    simp only [smul_eq, mem_image, mem_map, hf, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨g i, ⟨i, hi, rfl⟩, by rw [lif_app]⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨t i, ⟨i, hi, rfl⟩, by rw [lif_app]⟩
  simp only [e1]
  rw [avg_card B₀ fun Z => Ψ π (Z.map f)]
  have e2 : univ \ π • S = (univ : Finset (Fin (Sᶜ).card)).map f := by
    ext y
    obtain ⟨q, rfl⟩ := π.surjective y
    simp only [mem_sdiff, mem_univ, true_and, mem_smul', mem_map, hf, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, π.injective.eq_iff]
    rw [← mem_compl, ← rt]; rfl
  have e3 : B.card = B₀.card := by rw [← mB, card_map]
  unfold smean
  rw [e2, e3, powersetCard_map]
  refine (expect_nbij (fun Z => Z.map f) (fun Z hZ => ?_) (fun Z hZ => ?_) (fun Z _ Z' _ hZ => ?_) fun Z hZ => ?_)
  · exact mem_map_of_mem _ hZ
  · rfl
  · exact map_injective f hZ
  · obtain ⟨Y, hY, rfl⟩ := mem_map.mp hZ; exact ⟨Y, hY, rfl⟩

theorem avg_smean (P : Finset (Fin N)) (φ : Finset (Fin N) → ℝ) : (avg N 0 fun π => φ (π • P)) = smean univ P.card φ := avg_card P φ

/-- the mean square of the error -/
theorem err_sq {d : Fin N → ℝ} {d' : Fin N' → ℝ} (hc : ∑ x, d x = 0) (hc' : ∑ x, d' x = 0) {a ϱ : ℝ} (ha : 0 ≤ a) (hϱ : 0 ≤ ϱ) (h : ∀ x, |d x| ≤ a) (h' : ∀ x, |d' x| ≤ a)
    {S : Finset (Fin N)} {S' : Finset (Fin N')} {p p' r : ℕ} {θ ω : ℝ} (hr : 1 ≤ r) (s : Sc.Share N S.card p θ ω ϱ r) (s' : Sc.Share N' S'.card p' θ ω ϱ r) {Q : ℝ} (hQ : ∑ x, d x ^ 2 + ∑ x, d' x ^ 2 = Q) :
    √(avg N 0 fun π => avg N' 0 fun π' => errR univ univ d d' a ϱ (π • S) (π' • S') ^ 2) ≤ 200 * r * (a + ϱ) * (√Q + Q) := by
  set q := ∑ x, d x ^ 2 with hq
  set q' := ∑ x, d' x ^ 2 with hq'
  have q0 : 0 ≤ q := sum_nonneg fun _ _ => sq_nonneg _
  have q0' : 0 ≤ q' := sum_nonneg fun _ _ => sq_nonneg _
  have Q0 : 0 ≤ Q := by linarith
  have rr : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have cN : (univ : Finset (Fin N)).card = N := by simp
  have cN' : (univ : Finset (Fin N')).card = N' := by simp
  have s1 : Sc.Share (univ : Finset (Fin N)).card S.card p θ ω ϱ r := by rw [cN]; exact s
  have s1' : Sc.Share (univ : Finset (Fin N')).card S'.card p' θ ω ϱ r := by rw [cN']; exact s'
  obtain ⟨a1, a2, a3⟩ := side_moments s1 (by linarith) hc ha fun x _ => h x
  obtain ⟨b1, b2, b3⟩ := side_moments s1' (by linarith) hc' ha fun x _ => h' x
  rw [← avg_smean] at a1 a2 a3 b1 b2 b3
  set y : Equiv.Perm (Fin N) → ℝ := fun π => ∑ x ∈ π • S, d x
  set y' : Equiv.Perm (Fin N') → ℝ := fun π => ∑ x ∈ π • S', d' x
  set f : Equiv.Perm (Fin N) → ℝ := fun π => ∑ x ∈ π • S, (d x ^ 2 - q / (univ : Finset (Fin N)).card)
  set f' : Equiv.Perm (Fin N') → ℝ := fun π => ∑ x ∈ π • S', (d' x ^ 2 - q' / (univ : Finset (Fin N')).card)
  set v : Equiv.Perm (Fin N) → ℝ := fun π => y π ^ 2 / ((univ : Finset (Fin N)).card - S.card : ℕ)
  set v' : Equiv.Perm (Fin N') → ℝ := fun π => y' π ^ 2 / ((univ : Finset (Fin N')).card - S'.card : ℕ)
  set E := a * (64 * √Q + 8 * Q)
  have pt : ∀ π π', errR univ univ d d' a ϱ (π • S) (π' • S') ^ 2 ≤
      8 * (E ^ 2 + ϱ ^ 2 * y π ^ 2 + ϱ ^ 2 * y' π' ^ 2 + f π ^ 2 + f' π' ^ 2 + v π ^ 2 + v' π' ^ 2 + (ϱ * Q) ^ 2) := fun π π' => by
    have h8 := sq_sum8 E (ϱ * |y π|) (ϱ * |y' π'|) |f π| |f' π'| (v π) (v' π') (ϱ * Q)
    simp only [mul_pow _ |_|, sq_abs] at h8
    refine le_trans (le_of_eq ?_) h8
    unfold errR; rw [card_smul', card_smul', ← hq, ← hq', hQ]; ring
  have m1 : (avg N 0 fun π => avg N' 0 fun π' => errR univ univ d d' a ϱ (π • S) (π' • S') ^ 2) ≤
      8 * (E ^ 2 + ϱ ^ 2 * q + ϱ ^ 2 * q' + a ^ 2 * q + a ^ 2 * q' + 3 * r * a ^ 2 * q + 3 * r * a ^ 2 * q' + (ϱ * Q) ^ 2) := by
    refine (avg_mono fun π _ => avg_mono fun π' _ => pt π π').trans ?_
    simp only [avg_mul, avg_add, avg_const]
    gcongr
  rw [Real.sqrt_le_left (by positivity)]
  refine m1.trans ?_
  have w1 := Real.sq_sqrt Q0
  have w0 := Real.sqrt_nonneg Q
  set z := √Q + Q with hz
  have z0 : 0 ≤ z := by positivity
  have z1 : Q ≤ z ^ 2 := by nlinarith [mul_nonneg w0 Q0, sq_nonneg Q]
  have z2 : Q ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ Q0 (by linarith) 2
  have z3 : E ^ 2 ≤ 4096 * a ^ 2 * z ^ 2 := by
    have : E ≤ 64 * a * z := by simp only [E, hz]; nlinarith [mul_nonneg ha Q0]
    calc E ^ 2 ≤ (64 * a * z) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      _ = _ := by ring
  calc _ = 8 * E ^ 2 + 8 * (ϱ ^ 2 + (1 + 3 * r) * a ^ 2) * Q + 8 * ϱ ^ 2 * Q ^ 2 := by rw [← hQ]; ring
    _ ≤ 8 * (4096 * a ^ 2 * z ^ 2) + 8 * (ϱ ^ 2 + (1 + 3 * r) * a ^ 2) * z ^ 2 + 8 * ϱ ^ 2 * z ^ 2 := by gcongr
    _ = z ^ 2 * (a ^ 2 * (32776 + 24 * r) + 16 * ϱ ^ 2) := by ring
    _ ≤ z ^ 2 * (40000 * r ^ 2 * (a + ϱ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have r2 : (r : ℝ) ≤ r ^ 2 := by nlinarith
        have r1 : (1 : ℝ) ≤ r ^ 2 := by nlinarith
        have k1 : a ^ 2 * (32776 + 24 * r) ≤ a ^ 2 * (40000 * r ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        have k2 : 16 * ϱ ^ 2 ≤ 40000 * r ^ 2 * ϱ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        have k3 : 0 ≤ 40000 * (r : ℝ) ^ 2 * (2 * (a * ϱ)) := by positivity
        linarith
    _ = _ := by ring

end Last.Comp
