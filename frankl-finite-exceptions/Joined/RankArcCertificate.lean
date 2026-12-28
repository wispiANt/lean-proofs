module

public import Joined.ArcRows

@[expose] public section

open Finset Window

namespace WindowRanks

private theorem rank_of_card_prefix {a : Parameters} (b : Split a) (X : Row a.n)
    (hcard : X.card = a.d) (offset : ℤ) (hoff : (prefixCount b.m X : ℤ) - b.K = offset) :
    X ∈ b.rank offset := by
  exact mem_filter.mpr ⟨mem_slice.mpr hcard, hoff⟩

/-- The actual ranks in the circular-arc construction of §22.3(2).
The size requirements say that each inside part has nonnegative size
and each outside arc fits in the residual circle. -/
theorem rank_arc_certificate {a : Parameters} (b : Split a) (shift j : ℕ)
    (hr : 2 ≤ a.r) (ht : 1 ≤ a.t) (hu : 0 ≤ a.u)
    (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) (hsplit : b.m = width a b.K + shift)
    (hj : shift < j) (hjg : j ≤ b.g)
    (hfit : ∀ i < a.r - 1,
      let l := partnerDeficit (a.r - 1) (j - shift - 1) i
      l ≤ b.K ∧ b.g + l ≤ b.N - (b.g - j)) :
    ∃ A ∈ b.rank j, ∃ B : Fin (a.r - 1) → Row a.n,
      (∀ i : Fin (a.r - 1),
        B i ∈ b.rank (-(partnerDeficit (a.r - 1) (j - shift - 1) i : ℤ)) ∧
          Disjoint A (B i)) ∧
      (univ.filter (fun x => x ∉ A ∧ ∀ i, x ∉ B i)).card < a.t := by
  let q := a.r - 1
  let E := b.K + j
  let F := b.g - j
  let deficit := partnerDeficit q (j - shift - 1)
  let inside (i : ℕ) := b.K - deficit i
  let outside (i : ℕ) := b.g + deficit i
  have hq : 0 < q := by omega
  have hq' : q + 1 = a.r := by omega
  have hsum : prefixSize deficit q = j - shift - 1 := partnerDeficit_sum hq
  have hinside : prefixSize inside q + prefixSize deficit q = q * b.K := by
    unfold prefixSize
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ range q, b.K := sum_congr rfl fun i hi => by
        have hh := (hfit i (mem_range.mp hi)).1
        change deficit i ≤ b.K at hh
        exact Nat.sub_add_cancel hh
      _ = _ := by simp
  have houtside : prefixSize outside q = q * b.g + (j - shift - 1) := by
    unfold outside prefixSize at *
    rw [sum_add_distrib, sum_const, card_range, Nat.nsmul_eq_mul, hsum]
  have hg : b.K + b.g = a.d := by unfold Split.g; omega
  have htotalI : E + prefixSize inside q = a.r * b.K + shift + 1 := by
    have hprod : a.r * b.K = q * b.K + b.K := by
      rw [← hq', Nat.add_mul, one_mul]
    dsimp [E]
    omega
  have hgap : b.m - (E + prefixSize inside q) = a.t - 1 := by
    rw [htotalI, hsplit, width]
    omega
  have htotalO : F + prefixSize outside q + shift + 1 = a.r * b.g := by
    have hprod : a.r * b.g = q * b.g + b.g := by
      rw [← hq', Nat.add_mul, one_mul]
    dsimp [F]
    rw [houtside]
    omega
  have hsize (i : ℕ) (hi : i < q) : outside i ≤ a.n - b.m - F := (hfit i hi).2
  have hF : F < a.n - b.m := by
    have hh := hsize 0 hq
    dsimp [outside] at hh
    omega
  have hins : E + prefixSize inside q ≤ b.m := by
    rw [htotalI, hsplit, width]
    omega
  have houts : a.n - b.m ≤ F + prefixSize outside q := by
    have hrd : a.r * b.K + a.r * b.g = a.r * a.d := by rw [← Nat.mul_add, hg]
    have hna : a.n ≤ a.r * a.d := by
      unfold Parameters.u at hu
      exact_mod_cast (sub_nonneg.mp hu)
    rw [hsplit, width]
    omega
  obtain ⟨A, B, hAc, hAi, hB, hmiss⟩ :=
    circular_layout_rows a.n b.m E F q inside outside hm hF hins houts hsize
  refine ⟨A, rank_of_card_prefix b A (by dsimp [E, F] at hAc; omega) j ?_,
    B, ?_, ?_⟩
  · dsimp [E] at hAi
    omega
  · intro i
    obtain ⟨hc, hi, hd⟩ := hB i
    have hh := (hfit i i.isLt).1
    change deficit i ≤ b.K at hh
    refine ⟨rank_of_card_prefix b (B i) ?_ _ ?_, hd⟩
    · dsimp [inside, outside] at hc
      omega
    · dsimp [inside] at hi
      change (prefixCount b.m (B i) : ℤ) - b.K = -(deficit i : ℤ)
      omega
  · change (univ.filter (fun x => x ∉ A ∧ ∀ i : Fin q, x ∉ B i)).card < a.t
    omega

/-- The covering pair law is valid after any relabelling. If its extra
row is accepted, admissibility forces at least one partner to fail. -/
theorem covering_extra_has_rejected_partner {a : Parameters} (D : Family a.n)
    (hD : Admissible a D) {q : ℕ} (hq : q + 1 = a.r)
    (A : Row a.n) (B : Fin q → Row a.n)
    (hmiss : (univ.filter (fun x => x ∉ A ∧ ∀ i, x ∉ B i)).card < a.t)
    (π : Equiv.Perm (Fin a.n)) (hA : A.image π ∈ D) :
    ∃ i, (B i).image π ∉ D := by
  classical
  by_contra hnone
  let rows (i : Fin (q + 1)) : Row a.n := Fin.cases (A.image π) (fun j => (B j).image π) i
  have ha : ∀ i, rows i ∈ D := by
    intro i
    refine Fin.cases hA (fun j => ?_) i
    by_contra hj
    exact hnone ⟨j, hj⟩
  have h := hD.2 (fun i => rows (Fin.cast hq.symm i)) (fun i => ha _)
  have hfilter :
      univ.filter (fun x => ∀ i, x ∉ rows (Fin.cast hq.symm i)) =
      (univ.filter (fun x => x ∉ A ∧ ∀ i, x ∉ B i)).image π := by
    ext x
    obtain ⟨y, rfl⟩ := π.surjective x
    simp only [mem_filter, mem_univ, true_and]
    rw [show (∀ i : Fin a.r, π y ∉ rows (Fin.cast hq.symm i)) ↔
        π y ∉ A.image π ∧ ∀ i, π y ∉ (B i).image π from by
      constructor
      · intro hx
        exact ⟨hx (Fin.cast hq 0), fun i => hx (Fin.cast hq i.succ)⟩
      · rintro ⟨h₁, h₂⟩ i
        exact Fin.cases h₁ h₂ (Fin.cast hq.symm i)]
    simp [mem_image, π.injective.eq_iff]
  rw [hfilter, card_image_of_injective _ π.injective] at h
  omega

end WindowRanks
