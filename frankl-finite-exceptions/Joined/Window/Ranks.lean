module

public import Joined.Window.Basic

@[expose] public section

open Finset

namespace Window

/-- A rank is the product of the two uniform slices on its parts. -/
theorem sum_rank {a : Parameters} (b : Split a) (k l : ℕ) (hd : k + l = a.d)
    {M : Type*} [AddCommMonoid M] (f : Row a.n → M) :
    ∑ X ∈ b.rank ((k : ℤ) - b.K), f X =
      ∑ p ∈ (initialSegment a.n b.m).powersetCard k ×ˢ
        (initialSegment a.n b.m)ᶜ.powersetCard l, f (p.1 ∪ p.2) := by
  let I := initialSegment a.n b.m
  have cut (A B : Row a.n) (hA : A ⊆ I) (hB : B ⊆ Iᶜ) :
      (A ∪ B) ∩ I = A := by
    rw [union_inter_distrib_right, inter_eq_left.mpr hA,
      disjoint_iff_inter_eq_empty.mp ((show Disjoint Iᶜ I from disjoint_compl_left).mono_left hB),
      union_empty]
  symm
  apply sum_bij (fun p _ => p.1 ∪ p.2)
  · rintro ⟨A, B⟩ h
    obtain ⟨hA, hk⟩ := mem_powersetCard.mp (mem_product.mp h).1
    obtain ⟨hB, hl⟩ := mem_powersetCard.mp (mem_product.mp h).2
    have hdj : Disjoint A B := disjoint_compl_right.mono hA hB
    apply mem_filter.mpr
    refine ⟨mem_slice.mpr (by rw [card_union_of_disjoint hdj, hk, hl, hd]), ?_⟩
    change (((A ∪ B) ∩ I).card : ℤ) - b.K = (k : ℤ) - b.K
    rw [cut A B hA hB, hk]
  · rintro ⟨A, B⟩ hp ⟨A', B'⟩ hp' he
    obtain ⟨hA, _⟩ := mem_powersetCard.mp (mem_product.mp hp).1
    obtain ⟨hB, _⟩ := mem_powersetCard.mp (mem_product.mp hp).2
    obtain ⟨hA', _⟩ := mem_powersetCard.mp (mem_product.mp hp').1
    obtain ⟨hB', _⟩ := mem_powersetCard.mp (mem_product.mp hp').2
    refine Prod.ext ((cut A B hA hB).symm.trans (he ▸ cut A' B' hA' hB')) ?_
    have cut' (U V : Row a.n) (hU : U ⊆ I) (hV : V ⊆ Iᶜ) : (U ∪ V) ∩ Iᶜ = V := by
      rw [union_inter_distrib_right, inter_eq_left.mpr hV,
        disjoint_iff_inter_eq_empty.mp ((show Disjoint I Iᶜ from disjoint_compl_right).mono_left hU),
        empty_union]
    exact (cut' A B hA hB).symm.trans (he ▸ cut' A' B' hA' hB')
  · intro X hX
    obtain ⟨hXd, hXj⟩ := mem_filter.mp hX
    have hk : (X ∩ I).card = k := by
      change (((X ∩ I).card : ℤ) - b.K) = (k : ℤ) - b.K at hXj
      omega
    have hl : (X \ I).card = l := by
      have := card_sdiff_add_card_inter X I
      have hx := mem_slice.mp hXd
      omega
    refine ⟨⟨X ∩ I, X \ I⟩, mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨inter_subset_right, hk⟩, mem_powersetCard.mpr
        ⟨fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2, hl⟩⟩, ?_⟩
    rw [union_comm, sdiff_union_inter]
  · intros
    rfl

theorem rank_card {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) (k l : ℕ)
    (hd : k + l = a.d) :
    (b.rank ((k : ℤ) - b.K)).card = b.m.choose k * b.N.choose l := by
  simpa only [sum_const, nsmul_eq_mul, mul_one, card_product, card_powersetCard,
    card_compl, Fintype.card_fin, card_initialSegment hm, Split.N, Nat.cast_id] using
    (sum_rank b k l hd (fun _ => (1 : ℕ)))

theorem rank_bounds {a : Parameters} {b : Split a} (hm : b.m ≤ a.n) (hK : b.K ≤ a.d)
    {j : ℤ} (hj : (b.rank j).Nonempty) :
    0 ≤ (b.K : ℤ) + j ∧ (b.K : ℤ) + j ≤ b.m ∧
    0 ≤ (b.g : ℤ) - j ∧ (b.g : ℤ) - j ≤ b.N := by
  obtain ⟨X, hX⟩ := hj
  let I := initialSegment a.n b.m
  obtain ⟨hXd, hXj⟩ := mem_filter.mp hX
  have hk : (X ∩ I).card ≤ b.m := (card_le_card inter_subset_right).trans_eq (card_initialSegment hm)
  have hl : (X \ I).card ≤ b.N := by
    have hs : X \ I ⊆ Iᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
    have cI : Iᶜ.card = b.N := by
      rw [card_compl, Fintype.card_fin, card_initialSegment hm]
      rfl
    exact (card_le_card hs).trans_eq cI
  have hgeom := card_sdiff_add_card_inter X I
  have hd := mem_slice.mp hXd
  change (((X ∩ I).card : ℤ) - b.K) = j at hXj
  rcases b with ⟨m, K⟩
  simp only [Split.g, Split.N] at *
  omega

theorem rank_ratio_antitone {a : Parameters} (b : Split a) {i j : ℤ}
    (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) (hij : i ≤ j)
    (hi : (b.rank i).Nonempty) (hj : (b.rank j).Nonempty) :
    rankRatio b j ≤ rankRatio b i := by
  have ⟨hik, _, hig, hiN⟩ := rank_bounds hm hK hi
  have ⟨hjk, hjm, hjg, _⟩ := rank_bounds hm hK hj
  have hik' : (0 : ℝ) ≤ (b.K : ℝ) + i := by exact_mod_cast hik
  have hiN' : (b.g : ℝ) - i ≤ b.N := by exact_mod_cast hiN
  have hjm' : (b.K : ℝ) + j ≤ b.m := by exact_mod_cast hjm
  have hjg' : (0 : ℝ) ≤ (b.g : ℝ) - j := by exact_mod_cast hjg
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  unfold rankRatio
  apply div_le_div₀
  · exact mul_nonneg (by linarith) (by linarith)
  · exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)


theorem rank_ratio {a : Parameters} (b : Split a) (j : ℤ)
    (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) (hj : (b.rank j).Nonempty) :
    b.W (j + 1) / b.W j = rankRatio b j := by
  obtain ⟨hkj₀, hkjm, hlj₀, hljN⟩ := rank_bounds hm hK hj
  let k := ((b.K : ℤ) + j).toNat
  let l := ((b.g : ℤ) - j).toNat
  have hk : (k : ℤ) = (b.K : ℤ) + j := Int.toNat_of_nonneg hkj₀
  have hl : (l : ℤ) = (b.g : ℤ) - j := Int.toNat_of_nonneg hlj₀
  have hkm : k ≤ b.m := by omega
  have hlN : l ≤ b.N := by omega
  have hkl : k + l = a.d := by
    have hg : b.g = a.d - b.K := rfl
    omega
  have hcard : (b.rank j).card = b.m.choose k * b.N.choose l := by
    exact (congrArg (fun z => (b.rank z).card)
      (show j = (k : ℤ) - b.K by omega)).trans (rank_card b hm k l hkl)
  have hnum : (0 : ℝ) < (slice a.n a.d).card := by
    obtain ⟨X, hX⟩ := hj
    exact_mod_cast card_pos.mpr (show (slice a.n a.d).Nonempty from ⟨X, (mem_filter.mp hX).1⟩)
  have hmChoose : 0 < b.m.choose k := Nat.choose_pos hkm
  have hNChoose : 0 < b.N.choose l := Nat.choose_pos hlN
  have hRk : (k : ℝ) = (b.K : ℝ) + j := by exact_mod_cast hk
  have hRl : (l : ℝ) = (b.g : ℝ) - j := by exact_mod_cast hl
  have hratio :
      rankRatio b j = (((b.m : ℝ) - k) * l) / (((k : ℝ) + 1) * ((b.N : ℝ) - l + 1)) := by
    unfold rankRatio
    have e₁ : (b.m : ℝ) - b.K - j = b.m - k := by linarith
    have e₂ : (b.N : ℝ) - b.g + j + 1 = b.N - l + 1 := by linarith
    rw [e₁, e₂, ← hRk, ← hRl]
  rw [hratio, Split.W, Split.W, hcard]
  by_cases hlzero : l = 0
  · have hz : b.rank (j + 1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hX
      have h := (rank_bounds hm hK ⟨X, hX⟩).2.2.1
      omega
    simp [hz, hlzero]
  · obtain ⟨l₀, hl₀⟩ := Nat.exists_eq_succ_of_ne_zero hlzero
    have hcard' : (b.rank (j + 1)).card = b.m.choose (k + 1) * b.N.choose l₀ := by
      exact (congrArg (fun z => (b.rank z).card)
        (show j + 1 = ((k + 1 : ℕ) : ℤ) - b.K by omega)).trans
        (rank_card b hm (k + 1) l₀ (by omega))
    rw [hcard']
    push_cast
    have hch₁ : (b.m.choose (k + 1) : ℝ) * (k + 1 : ℝ) =
        (b.m.choose k : ℝ) * ((b.m : ℝ) - k) := by
      have e := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq b.m k)
      simpa [Nat.cast_sub hkm] using e
    have hch₂ : (b.N.choose l₀ : ℝ) * ((b.N : ℝ) - l + 1) =
        (b.N.choose l : ℝ) * l := by
      have hl₀N : l₀ ≤ b.N := by omega
      have e := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq b.N l₀)
      have hcast : (l : ℝ) = (l₀ : ℝ) + 1 := by exact_mod_cast hl₀
      rw [show (b.N : ℝ) - l + 1 = (b.N : ℝ) - l₀ by linarith]
      simpa [hl₀, Nat.cast_sub hl₀N] using e.symm
    have hNℝ : (l : ℝ) ≤ b.N := by exact_mod_cast hlN
    have hp : (0 : ℝ) < (b.N : ℝ) - l + 1 := by linarith
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hch₁' : (b.m.choose (k + 1) : ℝ) =
        (b.m.choose k : ℝ) * ((b.m : ℝ) - k) / ((k : ℝ) + 1) :=
      (eq_div_iff (ne_of_gt hkpos)).mpr hch₁
    have hch₂' : (b.N.choose l₀ : ℝ) = (b.N.choose l : ℝ) * l / ((b.N : ℝ) - l + 1) :=
      (eq_div_iff (ne_of_gt hp)).mpr hch₂
    rw [hch₁', hch₂']
    have hmC : (b.m.choose k : ℝ) ≠ 0 := by exact_mod_cast hmChoose.ne'
    have hNC : (b.N.choose l : ℝ) ≠ 0 := by exact_mod_cast hNChoose.ne'
    field_simp [hnum.ne', hmC, hNC, hp.ne', hkpos.ne']

end Window
