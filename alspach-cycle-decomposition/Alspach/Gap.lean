module

public import Alspach.C5R

@[expose] public section

/-!
# Hamilton decompositions with a gap (V Lemmas 90 and 91)

* `gap_odd` (V Lemma 90): `n` odd, `1 ≤ h ≤ (n-3)/2`, not (`h = 1` and `n ≡ 3 (mod 6)`):
  `⟨{(n-1)/2 - h} ∪ {(n-1)/2 - h + 2, ..., (n-1)/2}⟩_n` is `h` Hamilton cycles.
* `gap_even` (V Lemma 91): `n` even, `1 ≤ h ≤ (n-4)/2`, not (`h = 1` and `n ≡ 0 (mod 4)`):
  `⟨{n/2 - h - 1} ∪ {n/2 - h + 1, ..., n/2}⟩_n` is a perfect matching (`C5R.IsPM`) and `h`
  Hamilton cycles.

The connection set is split as in V: consecutive pairs (`pairs`, `Alspach.bfm`), one more pair or a
triple (`DeanV.dean_V90`, `DeanV.dean_V91`, `C5R.c5r`), a unit singleton (`DeanV.ham_unit`) and,
for `n ≡ 0 (mod 4)`, the matching `⟨{n/2}⟩_n`.
-/

namespace Alspach
namespace Gap

open Finset C5R

section Glue
variable {n : ℕ} [NeZero n]

theorem glue {S T : Finset ℕ} {cs ds : List (List (ZMod n))}
    (h1 : IsDecomp (circulant n S) cs) (h2 : IsDecomp (circulant n T) ds) (hST : Disjoint S T)
    (hS : ∀ s ∈ S, 1 ≤ s ∧ 2 * s ≤ n) (hT : ∀ t ∈ T, 1 ≤ t ∧ 2 * t ≤ n) :
    IsDecomp (circulant n (S ∪ T)) (cs ++ ds) := by
  rw [circulant_union]
  exact h1.append h2 (disjoint_circulant hST hS hT)

theorem assemble {T R : Finset ℕ} {F : Finset (Sym2 (ZMod n))} {cs ds : List (List (ZMod n))}
    (hF : F ⊆ circulant n T) (h1 : IsDecomp (circulant n T \ F) cs)
    (h2 : IsDecomp (circulant n R) ds) (hTR : Disjoint T R)
    (hT : ∀ s ∈ T, 1 ≤ s ∧ 2 * s ≤ n) (hR : ∀ s ∈ R, 1 ≤ s ∧ 2 * s ≤ n) :
    F ⊆ circulant n (T ∪ R) ∧ IsDecomp (circulant n (T ∪ R) \ F) (cs ++ ds) := by
  have hd := disjoint_circulant hTR hT hR
  rw [circulant_union]
  refine ⟨hF.trans Finset.subset_union_left, ?_⟩
  have hset : (circulant n T ∪ circulant n R) \ F = (circulant n T \ F) ∪ circulant n R := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr h
    · rintro (⟨h, h'⟩ | h)
      · exact ⟨Or.inl h, h'⟩
      · exact ⟨Or.inr h, fun hf => Finset.disjoint_left.1 hd (hF hf) h⟩
  rw [hset]
  exact h1.append h2 (Finset.disjoint_of_subset_left Finset.sdiff_subset hd)

theorem finish {S T R : Finset ℕ} {F : Finset (Sym2 (ZMod n))} {cs ds : List (List (ZMod n))}
    {L : List ℕ} (hS : S = T ∪ R) (hF : F ⊆ circulant n T) (hPM : IsPM F)
    (h1 : IsDecomp (circulant n T \ F) cs) (h2 : IsDecomp (circulant n R) ds)
    (hTR : Disjoint T R) (hT : ∀ s ∈ T, 1 ≤ s ∧ 2 * s ≤ n) (hR : ∀ s ∈ R, 1 ≤ s ∧ 2 * s ≤ n)
    (hlen : (cs ++ ds).map List.length = L) :
    ∃ F : Finset (Sym2 (ZMod n)), ∃ cs : List (List (ZMod n)),
      F ⊆ circulant n S ∧ IsPM F ∧ IsDecomp (circulant n S \ F) cs ∧
        cs.map List.length = L := by
  obtain ⟨a, b⟩ := assemble hF h1 h2 hTR hT hR
  exact ⟨F, cs ++ ds, by rw [hS]; exact a, hPM, by rw [hS]; exact b, hlen⟩

theorem gcd_succ (j N : ℕ) : Nat.gcd (Nat.gcd j (j + 1)) N = 1 := by
  have h : Nat.gcd j (j + 1) = 1 := by
    have h1 := Nat.gcd_dvd_left j (j + 1)
    have h2 := Nat.gcd_dvd_right j (j + 1)
    exact Nat.dvd_one.1 ((Nat.dvd_add_right h1).1 h2)
  rw [h, Nat.gcd_one_left]

theorem gcd_one_of {a b N : ℕ} (hb : Nat.Coprime b N) : Nat.gcd (Nat.gcd a b) N = 1 :=
  Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right a b) hb

/-- `⟨{lo, ..., lo + 2t - 1}⟩_n` is `2t` Hamilton cycles (consecutive pairs, `bfm`). -/
theorem pairs (lo t : ℕ) (hlo : 1 ≤ lo) (hup : 2 * (lo + 2 * t) ≤ n + 1) :
    ∃ cs : List (List (ZMod n)), IsDecomp (circulant n (Finset.Ico lo (lo + 2 * t))) cs ∧
      cs.map List.length = List.replicate (2 * t) n := by
  induction t with
  | zero => exact ⟨[], by simpa using (isDecomp_nil (V := ZMod n)), rfl⟩
  | succ t ih =>
    obtain ⟨cs, hcs, hl⟩ := ih (by omega)
    obtain ⟨H1, H2, hH, l1, l2⟩ := bfm (n := n) (a := lo + 2 * t) (b := lo + 2 * t + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (gcd_succ _ _)
    have hset : Finset.Ico lo (lo + 2 * (t + 1)) =
        Finset.Ico lo (lo + 2 * t) ∪ {lo + 2 * t, lo + 2 * t + 1} := by
      ext s
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    refine ⟨cs ++ [H1, H2], ?_, ?_⟩
    · rw [hset]
      refine glue hcs hH ?_ ?_ ?_
      · rw [Finset.disjoint_left]
        intro s hs hs'
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hs hs'
        omega
      · intro s hs
        simp only [Finset.mem_Ico] at hs
        omega
      · intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        omega
    · rw [List.map_append, hl]
      simp only [List.map_cons, List.map_nil, l1, l2]
      show List.replicate (2 * t) n ++ List.replicate 2 n = List.replicate (2 * (t + 1)) n
      rw [← List.replicate_add, show 2 * t + 2 = 2 * (t + 1) by ring]

end Glue

/-! ## Units -/

theorem cop_odd (k : ℕ) : Nat.Coprime k (2 * k + 1) := by
  have g1 := Nat.gcd_dvd_left k (2 * k + 1)
  have g2 := Nat.gcd_dvd_right k (2 * k + 1)
  exact Nat.dvd_one.1 ((Nat.dvd_add_right (Dvd.dvd.mul_left g1 2)).1 g2)

theorem cop_pred {k : ℕ} (hk : 1 ≤ k) : Nat.Coprime (k - 1) k := by
  have g1 := Nat.gcd_dvd_left (k - 1) k
  have g2 := Nat.gcd_dvd_right (k - 1) k
  have := Nat.dvd_sub g2 g1
  rw [show k - (k - 1) = 1 by omega] at this
  exact Nat.dvd_one.1 this

theorem cop_pred_even {k : ℕ} (hk : k % 2 = 0) (hk2 : 2 ≤ k) : Nat.Coprime (k - 1) (k * 2) := by
  have g1 := Nat.gcd_dvd_left (k - 1) (k * 2)
  have g2 := Nat.gcd_dvd_right (k - 1) (k * 2)
  have g3 : Nat.gcd (k - 1) (k * 2) ∣ 2 := by
    have := Nat.dvd_sub g2 (Dvd.dvd.mul_left g1 2)
    rwa [show k * 2 - 2 * (k - 1) = 2 by omega] at this
  rcases (Nat.dvd_prime Nat.prime_two).1 g3 with h | h
  · exact h
  · rw [h] at g1; omega

theorem cop_sub2_odd {k : ℕ} (hk : k % 2 = 1) (hk3 : 3 ≤ k) : Nat.Coprime (k - 2) (k * 2) := by
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd (k - 2) (k * 2) := ⟨_, rfl⟩
  have g1 : g ∣ k - 2 := by rw [hg]; exact Nat.gcd_dvd_left _ _
  have g2 : g ∣ k * 2 := by rw [hg]; exact Nat.gcd_dvd_right _ _
  have g4 : g ∣ 4 := by
    have := Nat.dvd_sub g2 (Dvd.dvd.mul_left g1 2)
    rwa [show k * 2 - 2 * (k - 2) = 4 by omega] at this
  have gp : 0 < g := Nat.pos_of_dvd_of_pos g4 (by norm_num)
  have gl : g ≤ 4 := Nat.le_of_dvd (by norm_num) g4
  show Nat.gcd (k - 2) (k * 2) = 1
  rw [← hg]
  interval_cases g <;> omega

/-! ## V Lemma 90 -/

/-- **V Lemma 90 (`n` odd).** For `n` odd and `1 ≤ h ≤ (n-3)/2`, except `h = 1` with
`n ≡ 3 (mod 6)`, `⟨{(n-1)/2 - h} ∪ {(n-1)/2 - h + 2, ..., (n-1)/2}⟩_n` is `h` Hamilton cycles. -/
theorem gap_odd {n h : ℕ} [NeZero n] (hn : n % 2 = 1) (h1 : 1 ≤ h) (hle : 2 * h + 3 ≤ n)
    (hexc : ¬ (h = 1 ∧ n % 6 = 3)) :
    ∃ cs : List (List (ZMod n)),
      IsDecomp (circulant n
        (insert ((n - 1) / 2 - h) (Finset.Icc ((n - 1) / 2 - h + 2) ((n - 1) / 2)))) cs ∧
      cs.map List.length = List.replicate h n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rw [show (2 * k + 1 - 1) / 2 = k by omega]
  rcases Nat.lt_or_ge h 2 with hh | hh
  · -- `h = 1`: one cycle `⟨{(n-3)/2}⟩_n`
    have h1' : h = 1 := by omega
    subst h1'
    have hu : Nat.Coprime (k - 1) (2 * k + 1) := by
      have g1 := Nat.gcd_dvd_left (k - 1) (2 * k + 1)
      have g2 := Nat.gcd_dvd_right (k - 1) (2 * k + 1)
      have g3 : Nat.gcd (k - 1) (2 * k + 1) ∣ 3 := by
        have := Nat.dvd_sub g2 (Dvd.dvd.mul_left g1 2)
        rwa [show 2 * k + 1 - 2 * (k - 1) = 3 by omega] at this
      rcases (Nat.dvd_prime Nat.prime_three).1 g3 with h3 | h3
      · exact h3
      · rw [h3] at g2
        exfalso
        apply hexc
        omega
    obtain ⟨l, hl, hll⟩ := DeanV.ham_unit (n := 2 * k + 1) (a := k - 1) (by omega) (by omega) hu
    have hS : insert (k - 1) (Finset.Icc (k - 1 + 2) k) = ({k - 1} : Finset ℕ) := by
      ext s
      simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_singleton]
      omega
    refine ⟨[l], ?_, ?_⟩
    · rw [hS]; exact hl
    · rw [List.map_cons, List.map_nil, hll] <;> rfl
  rcases Nat.mod_two_eq_zero_or_one h with he | ho
  · -- `h` even: the pair `{k - h, k}` and consecutive pairs
    obtain ⟨t, rfl⟩ : ∃ t, h = 2 * t + 2 := ⟨(h - 2) / 2, by omega⟩
    obtain ⟨H1, H2, hH, l1, l2⟩ := bfm (n := 2 * k + 1) (a := k - (2 * t + 2)) (b := k)
      (by omega) (by omega) (by omega) (by omega) (by omega) (gcd_one_of (cop_odd k))
    obtain ⟨ps, hps, lps⟩ := pairs (n := 2 * k + 1) (k - (2 * t + 2) + 2) t (by omega) (by omega)
    have hS : insert (k - (2 * t + 2)) (Finset.Icc (k - (2 * t + 2) + 2) k) =
        {k - (2 * t + 2), k} ∪ Finset.Ico (k - (2 * t + 2) + 2) (k - (2 * t + 2) + 2 + 2 * t) := by
      ext s
      simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_Ico]
      omega
    refine ⟨[H1, H2] ++ ps, ?_, ?_⟩
    · rw [hS]
      refine glue hH hps ?_ ?_ ?_
      · rw [Finset.disjoint_left]
        intro s hs hs'
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hs hs'
        omega
      · intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        omega
      · intro s hs
        simp only [Finset.mem_Ico] at hs
        omega
    · rw [List.map_append, lps]
      simp only [List.map_cons, List.map_nil, l1, l2]
      show List.replicate 2 (2 * k + 1) ++ List.replicate (2 * t) (2 * k + 1) = _
      rw [← List.replicate_add]
      congr 1
      omega
  · -- `h` odd, `h ≥ 3`: Dean's triple and consecutive pairs
    obtain ⟨t, rfl⟩ : ∃ t, h = 2 * t + 3 := ⟨(h - 3) / 2, by omega⟩
    obtain ⟨ds, hds, lds⟩ := DeanV.dean_V90 (n := 2 * k + 1) (h := 2 * t + 3) hn (by omega)
      (by omega) hle
    rw [show (2 * k + 1 - 1) / 2 = k by omega] at hds
    obtain ⟨ps, hps, lps⟩ := pairs (n := 2 * k + 1) (k - (2 * t + 3) + 3) t (by omega) (by omega)
    have hS : insert (k - (2 * t + 3)) (Finset.Icc (k - (2 * t + 3) + 2) k) =
        {k - (2 * t + 3), k - (2 * t + 3) + 2, k} ∪
          Finset.Ico (k - (2 * t + 3) + 3) (k - (2 * t + 3) + 3 + 2 * t) := by
      ext s
      simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_Ico]
      omega
    refine ⟨ds ++ ps, ?_, ?_⟩
    · rw [hS]
      refine glue hds hps ?_ ?_ ?_
      · rw [Finset.disjoint_left]
        intro s hs hs'
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hs hs'
        omega
      · intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        omega
      · intro s hs
        simp only [Finset.mem_Ico] at hs
        omega
    · rw [List.map_append, lps, lds]
      show List.replicate 3 (2 * k + 1) ++ List.replicate (2 * t) (2 * k + 1) = _
      rw [← List.replicate_add]
      congr 1
      omega

/-! ## V Lemma 91 -/

/-- **V Lemma 91 (`n` even).** For `n` even and `1 ≤ h ≤ (n-4)/2`, except `h = 1` with
`n ≡ 0 (mod 4)`, `⟨{n/2 - h - 1} ∪ {n/2 - h + 1, ..., n/2}⟩_n` is a perfect matching `F` and `h`
Hamilton cycles. -/
theorem gap_even {n h : ℕ} [NeZero n] (hn : n % 2 = 0) (h1 : 1 ≤ h) (hle : 2 * h + 4 ≤ n)
    (hexc : ¬ (h = 1 ∧ n % 4 = 0)) :
    ∃ F : Finset (Sym2 (ZMod n)), ∃ cs : List (List (ZMod n)),
      F ⊆ circulant n (insert (n / 2 - h - 1) (Finset.Icc (n / 2 - h + 1) (n / 2))) ∧ IsPM F ∧
      IsDecomp (circulant n (insert (n / 2 - h - 1) (Finset.Icc (n / 2 - h + 1) (n / 2))) \ F)
        cs ∧
      cs.map List.length = List.replicate h n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k * 2 := ⟨n / 2, by omega⟩
  rw [show k * 2 / 2 = k by omega]
  haveI : NeZero k := ⟨by omega⟩
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · -- `n ≡ 0 (mod 4)`: the matching `⟨{n/2}⟩_n`; `h ≥ 2`
    have h0 : IsDecomp (circulant (k * 2) {k} \ circulant (k * 2) {k})
        ([] : List (List (ZMod (k * 2)))) := by
      rw [Finset.sdiff_self]; exact isDecomp_nil
    rcases Nat.mod_two_eq_zero_or_one h with he | ho
    · -- `h` even: the pair `{k - h - 1, k - 1}` and consecutive pairs
      obtain ⟨t, rfl⟩ : ∃ t, h = 2 * t + 2 := ⟨(h - 2) / 2, by omega⟩
      obtain ⟨H1, H2, hH, l1, l2⟩ := bfm (n := k * 2) (a := k - (2 * t + 2) - 1) (b := k - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (gcd_one_of (cop_pred_even hk (by omega)))
      obtain ⟨ps, hps, lps⟩ := pairs (n := k * 2) (k - (2 * t + 2) + 1) t (by omega) (by omega)
      have hR := glue (S := {k - (2 * t + 2) - 1, k - 1}) hH hps
        (by
          rw [Finset.disjoint_left]
          intro s hs hs'
          simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hs hs'
          omega)
        (by
          intro s hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          omega)
        (by
          intro s hs
          simp only [Finset.mem_Ico] at hs
          omega)
      refine finish (T := {k}) ?_ (Finset.Subset.refl _) isPM_half h0 hR ?_ ?_ ?_ ?_
      · ext s
        simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_Ico]
        omega
      · rw [Finset.disjoint_left]
        intro s hs hs'
        simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
          at hs hs'
        omega
      · intro s hs
        simp only [Finset.mem_singleton] at hs
        omega
      · intro s hs
        simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
          at hs
        omega
      · rw [List.nil_append, List.map_append, lps]
        simp only [List.map_cons, List.map_nil, l1, l2]
        show List.replicate 2 (k * 2) ++ List.replicate (2 * t) (k * 2) = _
        rw [← List.replicate_add]
        congr 1
        omega
    · -- `h` odd, `h ≥ 3`: Dean's triple and consecutive pairs
      have h3 : 3 ≤ h := by
        by_contra hc
        apply hexc
        omega
      obtain ⟨t, rfl⟩ : ∃ t, h = 2 * t + 3 := ⟨(h - 3) / 2, by omega⟩
      obtain ⟨ds, hds, lds⟩ := DeanV.dean_V91 (n := k * 2) (h := 2 * t + 3) (by omega)
        (by omega) (by omega) hle
      rw [show k * 2 / 2 = k by omega, show (k * 2 - 2) / 2 = k - 1 by omega] at hds
      obtain ⟨ps, hps, lps⟩ := pairs (n := k * 2) (k - (2 * t + 3) + 2) t (by omega) (by omega)
      have hR := glue (S := {k - (2 * t + 3) - 1, k - (2 * t + 3) + 1, k - 1}) hds hps
        (by
          rw [Finset.disjoint_left]
          intro s hs hs'
          simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hs hs'
          omega)
        (by
          intro s hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          omega)
        (by
          intro s hs
          simp only [Finset.mem_Ico] at hs
          omega)
      refine finish (T := {k}) ?_ (Finset.Subset.refl _) isPM_half h0 hR ?_ ?_ ?_ ?_
      · ext s
        simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_Ico]
        omega
      · rw [Finset.disjoint_left]
        intro s hs hs'
        simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
          at hs hs'
        omega
      · intro s hs
        simp only [Finset.mem_singleton] at hs
        omega
      · intro s hs
        simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
          at hs
        omega
      · rw [List.nil_append, List.map_append, lps, lds]
        show List.replicate 3 (k * 2) ++ List.replicate (2 * t) (k * 2) = _
        rw [← List.replicate_add]
        congr 1
        omega
  · -- `n ≡ 2 (mod 4)`
    rcases Nat.lt_or_ge h 2 with hh | hh
    · -- `h = 1`: `⟨{n/2}⟩_n` and the cycle `⟨{(n-4)/2}⟩_n`
      have h1' : h = 1 := by omega
      subst h1'
      have h0 : IsDecomp (circulant (k * 2) {k} \ circulant (k * 2) {k})
          ([] : List (List (ZMod (k * 2)))) := by
        rw [Finset.sdiff_self]; exact isDecomp_nil
      obtain ⟨l, hl, hll⟩ := DeanV.ham_unit (n := k * 2) (a := k - 2) (by omega) (by omega)
        (cop_sub2_odd hk (by omega))
      refine finish (T := {k}) (R := {k - 2}) ?_ (Finset.Subset.refl _) isPM_half h0 hl ?_ ?_ ?_ ?_
      · ext s
        simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
        omega
      · rw [Finset.disjoint_left]
        intro s hs hs'
        simp only [Finset.mem_singleton] at hs hs'
        omega
      · intro s hs
        simp only [Finset.mem_singleton] at hs
        omega
      · intro s hs
        simp only [Finset.mem_singleton] at hs
        omega
      · rw [List.nil_append, List.map_cons, List.map_nil, hll] <;> rfl
    -- `h ≥ 2`: the 5-regular triple `{k - h - 1, k - 1, k}` (C5R) and pairs (and `{k - 2}`)
    obtain ⟨F, H1, H2, hF, hPM, hH, l1, l2⟩ := c5r (n := k * 2) (a := k - h - 1) (b := k - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [show k * 2 / 2 = k by omega]; exact gcd_one_of (cop_pred (by omega)))
    rw [show k * 2 / 2 = k by omega] at hF hH
    rcases Nat.mod_two_eq_zero_or_one h with he | ho
    · obtain ⟨t, rfl⟩ : ∃ t, h = 2 * t + 2 := ⟨(h - 2) / 2, by omega⟩
      obtain ⟨ps, hps, lps⟩ := pairs (n := k * 2) (k - (2 * t + 2) + 1) t (by omega) (by omega)
      refine finish ?_ hF hPM hH hps ?_ ?_ ?_ ?_
      · ext s
        simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_Ico]
        omega
      · rw [Finset.disjoint_left]
        intro s hs hs'
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hs hs'
        omega
      · intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        omega
      · intro s hs
        simp only [Finset.mem_Ico] at hs
        omega
      · rw [List.map_append, lps]
        simp only [List.map_cons, List.map_nil, l1, l2]
        show List.replicate 2 (k * 2) ++ List.replicate (2 * t) (k * 2) = _
        rw [← List.replicate_add]
        congr 1
        omega
    · obtain ⟨t, rfl⟩ : ∃ t, h = 2 * t + 3 := ⟨(h - 3) / 2, by omega⟩
      obtain ⟨ps, hps, lps⟩ := pairs (n := k * 2) (k - (2 * t + 3) + 1) t (by omega) (by omega)
      obtain ⟨l, hl, hll⟩ := DeanV.ham_unit (n := k * 2) (a := k - 2) (by omega) (by omega)
        (cop_sub2_odd hk (by omega))
      have hR := glue (T := {k - 2}) hps hl
        (by
          rw [Finset.disjoint_left]
          intro s hs hs'
          simp only [Finset.mem_Ico, Finset.mem_singleton] at hs hs'
          omega)
        (by
          intro s hs
          simp only [Finset.mem_Ico] at hs
          omega)
        (by
          intro s hs
          simp only [Finset.mem_singleton] at hs
          omega)
      refine finish ?_ hF hPM hH hR ?_ ?_ ?_ ?_
      · ext s
        simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_Ico]
        omega
      · rw [Finset.disjoint_left]
        intro s hs hs'
        simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
          at hs hs'
        omega
      · intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        omega
      · intro s hs
        simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hs
        omega
      · simp only [List.map_append, List.map_cons, List.map_nil, lps, l1, l2, hll]
        show List.replicate 2 (k * 2) ++ (List.replicate (2 * t) (k * 2) ++ List.replicate 1 (k * 2)) = _
        rw [← List.replicate_add, ← List.replicate_add]
        congr 1
        omega

end Gap
end Alspach
