module

public import BoundProof.First45.Block

@[expose] public section

open Finset LastStretch One31
namespace First45
variable {r t n d P : ℕ} {D : Finset (Finset ℕ)}

theorem wit_copies {s h : ℕ} (F : Fam (s+h) t n d D) {X : Fin s → Finset ℕ} (hX : ∀ i, X i ∈ D) {E : Finset ℕ} (hE : E ∈ D) :
    ∃ v ≤ n, v + (∑ i, (X i \ range v).card + h * (E \ range v).card) + t ≤ n := by
  obtain ⟨v, h1, h2⟩ := F.wit (Fin.addCases X fun _ => E) (fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using hX i
    · simpa using hE)
  refine ⟨v, h1, ?_⟩
  rw [Fin.sum_univ_add] at h2
  simpa using h2

/-- labels above a cut inside the exterior -/
theorem cut_low {v : ℕ} (hv : v ≤ P) (X : Finset ℕ) :
    (X \ range v).card = (X \ range P).card + (X ∩ Ico v P).card := by
  rw [← card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_sdiff, mem_union, mem_inter, mem_Ico, mem_range]; constructor
    · rintro ⟨h1, h2⟩; by_cases h : x < P
      · exact .inr ⟨h1, by omega, h⟩
      · exact .inl ⟨h1, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨h1, by omega⟩
  · refine disjoint_left.mpr fun x hx hx' => ?_
    have := (mem_sdiff.mp hx).2; have := (mem_Ico.mp (mem_inter.mp hx').2).2
    rw [mem_range] at *; omega

/-- labels above a cut inside the block -/
theorem cut_high (y : ℕ) (X : Finset ℕ) :
    (X \ range (P+y)).card + (X ∩ Ico P (P+y)).card = (X \ range P).card := by
  rw [← card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_sdiff, mem_union, mem_inter, mem_Ico, mem_range]; constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; by_cases h : x < P + y
      · exact .inr ⟨h1, by omega, h⟩
      · exact .inl ⟨h1, h⟩
  · refine disjoint_left.mpr fun x hx hx' => ?_
    have := (mem_sdiff.mp hx).2; have := (mem_Ico.mp (mem_inter.mp hx').2).2
    rw [mem_range] at *; omega

/-- The witness of `h` copies of a member `E` of rank `K + j` with `h j > b` and `r - h` covering members of rank `K`
lies in the block. -/
theorem wit_block {s h b K j : ℕ} (hr : s + h = r) (F : Fam r t n d D) (hn : P + (b + (t + r*K)) = n)
    {A G : Fin s → Finset ℕ} (hA : ∀ i, A i ⊆ Ico P n ∧ (A i).card = K ∧ G i ⊆ range P ∧ A i ∪ G i ∈ D)
    (hcov : ∀ y < P, ∃ i, y ∈ G i) {E : Finset ℕ} (hE : E ∈ D) (hEj : (E \ range P).card = K + j) (hj : b < h * j) :
    ∃ y ≤ n - P, y + h * j ≤ b + ∑ i, (A i ∩ Ico P (P+y)).card + h * (E ∩ Ico P (P+y)).card := by
  subst hr
  obtain ⟨v, h1, h2⟩ := wit_copies F (X := fun i => A i ∪ G i) (fun i => (hA i).2.2.2) hE
  have hrk : ∀ i, ((A i ∪ G i) \ range P).card = K := fun i => by rw [un_sdiff (hA i).1 (hA i).2.2.1, (hA i).2.1]
  rcases Nat.lt_or_ge P v with hv | hv
  · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_lt hv
    refine ⟨y+1, by omega, ?_⟩
    rw [show P + y + 1 = P + (y+1) by omega] at h2
    have h3 : ∑ i, ((A i ∪ G i) \ range (P+(y+1))).card + ∑ i, (A i ∩ Ico P (P+(y+1))).card = s * K := by
      rw [← sum_add_distrib]
      have : ∀ i, ((A i ∪ G i) \ range (P+(y+1))).card + (A i ∩ Ico P (P+(y+1))).card = K := by
        intro i
        have e : A i ∩ Ico P (P+(y+1)) = (A i ∪ G i) ∩ Ico P (P+(y+1)) := ?_
        · rw [e, cut_high, hrk i]
        ext x; simp only [mem_inter, mem_union, mem_Ico]
        constructor
        · rintro ⟨h, h'⟩; exact ⟨.inl h, h'⟩
        · rintro ⟨h | h, h'⟩
          · exact ⟨h, h'⟩
          · have := mem_range.mp ((hA i).2.2.1 h); omega
      simp [this]
    have h4 := cut_high (P := P) (y+1) E
    rw [hEj] at h4
    have h5 : h * (E \ range (P+(y+1))).card + h * (E ∩ Ico P (P+(y+1))).card = h * K + h * j := by
      rw [← mul_add, h4]; ring
    have h6 : (s+h) * K = s * K + h * K := by ring
    omega
  · exfalso
    have h3 : s * K + (P - v) ≤ ∑ i, ((A i ∪ G i) \ range v).card := by
      have : ∀ i, ((A i ∪ G i) \ range v).card = K + ((A i ∪ G i) ∩ Ico v P).card := fun i => by rw [cut_low hv, hrk i]
      simp only [this, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have h4 : Ico v P ⊆ univ.biUnion fun i => (A i ∪ G i) ∩ Ico v P := by
        intro y hy
        obtain ⟨i, hi⟩ := hcov y (mem_Ico.mp hy).2
        exact mem_biUnion.mpr ⟨i, mem_univ _, mem_inter.mpr ⟨mem_union_right _ hi, hy⟩⟩
      have := (card_le_card h4).trans card_biUnion_le
      rw [Nat.card_Ico] at this; omega
    have h4 : h * (K + j) ≤ h * (E \ range v).card := by
      rw [cut_low hv E, hEj]; exact Nat.mul_le_mul_left _ (by omega)
    have h5 : h * (K + j) = h * K + h * j := by ring
    have h6 : (s+h) * K = s * K + h * K := by ring
    omega

namespace Bd
variable {α ε δ : ℝ} {z₀ K g P₀ b : ℕ} (B : Bd α ε δ z₀ r t n K g P₀ b P D)
include B

/-- `(3.3)`: a member of rank `K + j` has at least `j` labels in a short window, if `b ≥ 1` -/
theorem extra_window (hb1 : 1 ≤ b) {E : Finset ℕ} (hE : E ∈ D) {j : ℕ} (hj : 1 ≤ j) (hEj : (E \ range P).card = K + j) :
    ∃ y ≤ n - P, j ≤ (E ∩ Ico P (P+y)).card ∧ α * y ≤ ((b + z₀ + 1 : ℕ) : ℝ) * (E ∩ Ico P (P+y)).card := by
  have hbr := B.br; have a0 := B.a0; have hr := B.r8
  have hb1' : (1:ℝ) ≤ b := by exact_mod_cast hb1
  have hh : ((b + z₀ + 1 : ℕ) : ℝ) ≤ α * r / 4 := by
    have h1 := B.d2; have h2 := B.c1; have h3 := B.d0; have h4 := B.a1
    have h5 : ((b + z₀ + 1 : ℕ) : ℝ) ≤ (z₀ + 2) * b := by push_cast; nlinarith [(Nat.cast_nonneg z₀ : (0:ℝ) ≤ z₀)]
    have h6 : δ * (z₀+2) ≤ α/8 := by
      have h7 : δ * (z₀+2) * (z₀+2) * 10^6 ≤ α * (1/4) := by nlinarith
      have h8 : 0 ≤ δ * (z₀+2) := by positivity
      nlinarith
    calc _ ≤ ((z₀:ℝ) + 2) * b := h5
      _ ≤ (z₀ + 2) * (2*δ*r) := by gcongr
      _ = (δ * (z₀+2)) * (2*r) := by ring
      _ ≤ α/8 * (2*r) := by gcongr
      _ = _ := by ring
  set h := b + z₀ + 1 with hhdef
  have hhr : h ≤ r := by
    have h4 := B.a1
    have : (h:ℝ) ≤ r := by nlinarith
    exact_mod_cast this
  obtain ⟨s, hs⟩ : ∃ s, s + h = r := ⟨r - h, by omega⟩
  have hsR : (s:ℝ) + h = r := by exact_mod_cast hs
  obtain ⟨A, G, h1, h2, h3⟩ := (B.pdat (r' := s) (by linarith) (by omega)).partners
  obtain ⟨y, y1, y2⟩ := wit_block hs B.F B.Pn (fun i => ⟨(h1 i).2.2.2.2.1, (h1 i).2.1, (h1 i).2.2.1, (h1 i).2.2.2.2.2⟩) h2 hE hEj
    (by have := Nat.mul_le_mul_left h hj; omega)
  have y3 := h3 y y1
  have y2' : (y:ℝ) + h * j ≤ b + (∑ i, (A i ∩ Ico P (P+y)).card : ℕ) + h * (E ∩ Ico P (P+y)).card := by exact_mod_cast y2
  set u := (E ∩ Ico P (P+y)).card
  have hhR : (h:ℝ) = b + z₀ + 1 := by rw [hhdef]; push_cast; ring
  have hy0 : 0 ≤ α * y := by positivity
  have y4 : α * y + h * j + 1 ≤ h * u + h := by linarith
  have hju : j ≤ u := by
    by_contra hn
    have : ((u+1 : ℕ):ℝ) ≤ j := by exact_mod_cast (by omega : u + 1 ≤ j)
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) h)
    push_cast at this; linarith
  refine ⟨y, y1, hju, ?_⟩
  have : (1:ℝ) ≤ j := by exact_mod_cast hj
  have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) h)
  linarith

end Bd
end First45
