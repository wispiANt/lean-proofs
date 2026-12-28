module

public import FixedProof.Greedy.Run
public import FixedProof.Greedy.List

@[expose] public section

/-! Lemma 31: rows, starts and prefixes under a uniform order of the free labels. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Greedy
variable {M M' r K B L : ℕ} {e : ℕ → ℕ} {G : Acc M M'}

/-- acceptance after the labels have been ordered by `π`, `π'` -/
def tw (G : Acc M M') (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')) : Acc M M' := fun i l X Y => G i l (π • X) (π' • Y)

theorem smul_erase' (π : Equiv.Perm (Fin M)) (X : Finset (Fin M)) (x : Fin M) : π • X.erase x = (π • X).erase (π x) := by
  ext y; obtain ⟨y, rfl⟩ := π.surjective y
  rw [mem_smul', mem_erase, mem_erase, mem_smul', π.injective.ne_iff]

theorem smul_insert' (π : Equiv.Perm (Fin M)) (X : Finset (Fin M)) (x : Fin M) : π • insert x X = insert (π x) (π • X) := by
  ext y; obtain ⟨y, rfl⟩ := π.surjective y
  rw [mem_smul', mem_insert, mem_insert, mem_smul', π.injective.eq_iff]

theorem smul_sdiff' (π : Equiv.Perm (Fin M)) (X Y : Finset (Fin M)) : π • (X \ Y) = π • X \ π • Y := image_sdiff _ _ π.injective

theorem Rules.tw (g : Rules B L G) (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')) : Rules B L (tw G π π') where
  low i l X Y h := g.low i l _ _ h
  high i l X Y h := g.high i l _ _ h
  step i l X Y x y h hx hy := by
    unfold Greedy.tw at h ⊢
    rw [smul_erase', smul_insert']
    exact g.step _ _ _ _ _ _ h (mem_smul'.mpr hx) (mt mem_smul'.mp hy)

theorem Feas.tw {π : Equiv.Perm (Fin M)} {π' : Equiv.Perm (Fin M')} : ∀ {a : ℕ} {j : ℤ} {X : Finset (Fin M)} {Y : Finset (Fin M')},
    Feas K e (tw G π π') a j X Y → Feas K e G a j (π • X) (π' • Y)
  | 0, j, X, Y, ⟨h1, h2, h3⟩ => ⟨h1, by rw [h2]; exact smul_finset_empty _, by rw [h3]; exact smul_finset_empty _⟩
  | a + 1, j, X, Y, ⟨X₁, hX, Y₁, hY, l, h1, h2, h3, h4⟩ => by
    refine ⟨π • X₁, smul_finset_subset_smul_finset hX, π' • Y₁, smul_finset_subset_smul_finset hY, l, h1, by rw [card_smul']; exact h2,
      by rw [card_smul']; exact h3, ?_⟩
    rw [← smul_sdiff', ← smul_sdiff']; exact h4.tw

theorem Feas_tw {π : Equiv.Perm (Fin M)} {π' : Equiv.Perm (Fin M')} {a : ℕ} {j : ℤ} {X : Finset (Fin M)} {Y : Finset (Fin M')} :
    Feas K e (tw G π π') a j X Y ↔ Feas K e G a j (π • X) (π' • Y) := by
  refine ⟨Feas.tw, fun h => ?_⟩
  have e1 : tw (tw G π π') π⁻¹ π'⁻¹ = G := by
    funext i l X Y; unfold tw; rw [smul_inv_smul, smul_inv_smul]
  rw [← e1] at h
  have := h.tw
  rwa [inv_smul_smul, inv_smul_smul] at this

/-! ## Moving the start -/

/-- a rotation takes the first positions to the positions from `p` on -/
theorem exists_rot {p : ℤ} (h0 : 0 ≤ p) (h1 : p < M) : ∃ g : Equiv.Perm (Fin M), ∀ s : ℤ, p + s ≤ M → g • iv M 0 s = iv M p (p + s) := by
  have : NeZero M := ⟨by omega⟩
  refine ⟨Equiv.addRight (⟨p.toNat, by omega⟩ : Fin M), fun s hs => ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := (Equiv.addRight (⟨p.toNat, by omega⟩ : Fin M)).surjective y
  rw [mem_smul', mem_iv, mem_iv, Equiv.coe_addRight, Fin.val_add_eq_ite]
  have := x.2
  dsimp only
  split <;> omega

theorem rev_iv {s : ℤ} : (Fin.revPerm : Equiv.Perm (Fin M)) • iv M 0 s = iv M (M - s) M := by
  ext y
  obtain ⟨x, rfl⟩ := (Fin.revPerm : Equiv.Perm (Fin M)).surjective y
  rw [mem_smul', mem_iv, mem_iv, Fin.revPerm_apply, Fin.val_rev]
  have := x.2
  omega

/-- the cutoff at a start is the cutoff at the start zero for another order -/
theorem Tc_move {i : ℕ} {p p' : ℤ} (hr : Room M M' K B L e i p p') (hKL : 0 < K + L) (hei : 0 < e i + B) :
    ∃ (g : Equiv.Perm (Fin M)) (g' : Equiv.Perm (Fin M')), ∀ (G : Acc M M') (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')),
      Tc K B L e (tw G π π') i p p' = Tc K B L e (tw G (π * g) (π' * g')) i 0 0 := by
  classical
  obtain ⟨r1, r2, r3, r4⟩ := hr
  obtain ⟨g, hg⟩ := exists_rot (M := M) r1 (by omega)
  obtain ⟨g', hg'⟩ := exists_rot (M := M') r3 (by omega)
  refine ⟨g, g', fun G π π' => ?_⟩
  unfold Tc
  congr 2
  refine congrArg card (filter_congr fun l hl => ?_)
  rw [mem_Ioc] at hl
  unfold At tw
  rw [mul_smul, mul_smul, show (0 : ℤ) + K + l = K + l by ring, show (0 : ℤ) + e i - l = e i - l by ring, hg _ (by omega), hg' _ (by omega),
    show p + (K + l) = p + K + l by ring, show p' + (e i - l) = p' + e i - l by ring]

/-- the last row, read from the right ends -/
theorem lastCut (s : Sizes M M' r K B L e) (g : Rules B L G) (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')) :
    LastCut K B L e (tw G π π') r (Tc K B L e (tw G (π * Fin.revPerm) (π' * Fin.revPerm)) (r - 1) 0 0) := by
  have hr := s.hr
  refine ⟨Tc_ge _ _ _, Tc_le _ _ _, fun l hl => ?_⟩
  have a1 := s.rB; have a2 := s.MZ; have a3 := Sizes.mulK (r := r) (K := K) (a := r - 1) (by omega); have a4 := s.LB; have a5 := s.BK
  have a6 := s.last; have a7 := s.hM'
  have r1 : (0 : ℤ) ≤ r * r := by positivity
  have r2 : (0 : ℤ) ≤ r * B := by positivity
  have r3 : (K : ℤ) ≤ ((r - 1 : ℕ) : ℤ) * K := by
    have : (1 : ℤ) * K ≤ ((r - 1 : ℕ) : ℤ) * K := by gcongr; exact_mod_cast (by omega : 1 ≤ r - 1)
    linarith
  have r4 := E_mono e (show 1 ≤ r - 1 by omega); rw [E_succ, E_zero] at r4
  have r5 := s.re (i := 0) (by omega)
  have key := (le_Tc (g.tw (π * Fin.revPerm) (π' * Fin.revPerm)) (by omega) (i := r - 1) (p := 0) (p' := 0)
    ⟨le_rfl, by omega, le_rfl, by omega⟩ (s.Le (by omega))).mp hl
  unfold At tw at key
  unfold tw
  rw [mul_smul, mul_smul, rev_iv, rev_iv] at key
  rwa [show (M : ℤ) - (0 + K + l) = M - K - l by ring, show (M' : ℤ) - (0 + e (r - 1) - l) = M' - e (r - 1) + l by ring] at key

end Last.Greedy
