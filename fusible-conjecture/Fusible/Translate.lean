module

public import Fusible.S3Link

@[expose] public section

/-! # The translate price (`Translate`)

("the pure price at a translate"); the one open
input of `S3Link`, `S3Link.TranslatePrice z`:
  h(z+1−b_p) ≥ 2p+2 for every p > h(z+1).

It holds for **every** occupied z ≥ 1, with no IH and no named hypothesis (`translate_price`).
The proof only exhibits fusion trees:

* `translate_fus`: z+1−b_p is the fusion of z with z+1−b_{p−1}, so it is occupied for all p.
* `limit_chain` (z a limit): z+1−b_(p+1) is the fusion of z−b_(H+1) with S(z+1−b_p), where
  H = h(z+1−b_p). Both are occupied (ENX Lemma 2.15 on grid H+1, and the successor), and
  h(z−b_(H+1)) ≥ H+1 because z−b_(H+2) is occupied. So each step gains two places:
  h(z+1−b_p) ≥ h(z)+2p.
* `succ_step` (z = S y): z+1−b_p = edge y (p−h(y)) is the fusion of S^(p−h y) y with y+1−b_p,
  so h(S y+1−b_p) ≥ h(y+1−b_p)+1.
* `translate_height`: well-founded induction over occupied z ≥ 1 gives h(z+1−b_p) ≥ h(z)+2p
  for every p ≥ h(z).
* `hmax_lower`: h(z) ≥ 2 for z ≥ 1 (the larger parent of a fusion ≥ 1 is ≥ 1/2), and
  h(z+1) ≥ h(z)+2. Together these give 2p+2.

Exact data (ENX Succ): equality h = 2p+2 at z = 1 and h = 2p+3 at z = 9/8 = S 1,
so the bound h(z)+2p is sharp at both.

Downstream, `positive_edge_price`, `next_edge` and `amplify_edge` of `S3Link` lose
their `TranslatePrice` argument (`positive_edge_priced`, `next_edge_priced`, `amplify_priced`).
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.Translate
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit)
open S3Link (TranslatePrice)
open S3Project (Projection)
noncomputable section

/-- A legal fusion is at least one place above both parents. -/
theorem fuse_hmax {a c : ℚ} (fa : IsFusible a) (fc : IsFusible c) (leg : |a - c| < 1) :
    max (hmax a) (hmax c) + 1 ≤ hmax ((a + c + 1)/2) :=
  le_hmax (FusH.fuse _ _ _ _ (fusH_hmax fa) (fusH_hmax fc) leg)

/-- h(v) ≥ 1 for v ≥ 1/2 and h(v) ≥ 2 for v ≥ 1: the larger parent of v ≥ 1 is ≥ 1/2. -/
theorem hmax_lower {v : ℚ} (fv : IsFusible v) :
    (1/2 ≤ v → 1 ≤ hmax v) ∧ (1 ≤ v → 2 ≤ hmax v) := by
  induction fv with
  | zero => exact ⟨fun h => by norm_num at h, fun h => by norm_num at h⟩
  | fuse a b fa fb hab iha ihb =>
    have h := fuse_hmax fa fb hab
    have m1 := le_max_left (hmax a) (hmax b)
    have m2 := le_max_right (hmax a) (hmax b)
    refine ⟨fun _ => by omega, fun hv => ?_⟩
    rcases le_total a b with ab | ba
    · have := ihb.1 (by linarith)
      omega
    · have := iha.1 (by linarith)
      omega

theorem bit_le_one (p : ℕ) : bit p ≤ 1 := by
  show (1:ℚ)/2^p ≤ 1
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (by norm_num)

/-- z+1−b_p is occupied for every p (fusion of z with z+1−b_(p−1)). -/
theorem translate_fus {z : ℚ} (fz : IsFusible z) : ∀ p, IsFusible (z + 1 - bit p) := by
  intro p
  induction p with
  | zero =>
    have e : z + 1 - bit 0 = z := by norm_num [bit]
    rw [e]; exact fz
  | succ p ih =>
    have b1 := bit_le_one p
    have bp := Theorem6.bit_pos p
    have h := IsFusible.fuse _ _ fz ih (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩)
    have e : (z + (z + 1 - bit p) + 1)/2 = z + 1 - bit (p+1) := by
      rw [Theorem6.bit_succ]; ring
    rwa [e] at h

/-- An occupied a with a + b_(k+1) occupied has h(a) ≥ k (ENX Lemma 2.12). -/
theorem hmax_ge_of_fus {a : ℚ} {k : ℕ} (fa : IsFusible a) (fb : IsFusible (a + bit (k+1))) :
    k ≤ hmax a := by
  by_contra! hk
  have lt : bit (k+1) < bit (hmax a + 1) := Theorem6.bit_lt (by omega)
  have pos := Theorem6.bit_pos (k+1)
  exact (succ_eq fa).2 _ fb ⟨by linarith,
    by show a + bit (k+1) < a + bit (hmax a + 1); linarith⟩

/-- **Limit translates gain two places per step.** For a limit z with h(z) ≥ 1:
h(z+1−b_p) ≥ h(z)+2p for every p. -/
theorem limit_chain {z : ℚ} (lz : Limit z) (h1 : 1 ≤ hmax z) :
    ∀ p, hmax z + 2*p ≤ hmax (z + 1 - bit p) := by
  intro p
  induction p with
  | zero =>
    have e : z + 1 - bit 0 = z := by norm_num [bit]
    rw [e]; omega
  | succ p ih =>
    have fw : IsFusible (z + 1 - bit p) := translate_fus lz.1 p
    obtain ⟨H, hH⟩ : ∃ H, hmax (z + 1 - bit p) = H := ⟨_, rfl⟩
    rw [hH] at ih
    have fa : IsFusible (z - bit (H+1)) :=
      limit_sub_grid lz.1 lz.2.1 lz.2.2 (Splits.gridF lz.1 (by omega))
    have fa' : IsFusible (z - bit (H+1+1)) :=
      limit_sub_grid lz.1 lz.2.1 lz.2.2 (Splits.gridF lz.1 (by omega))
    have ea : z - bit (H+1) + bit (H+1+1) = z - bit (H+1+1) := by
      rw [Theorem6.bit_succ (H+1)]; ring
    have ha : H + 1 ≤ hmax (z - bit (H+1)) := hmax_ge_of_fus fa (by rw [ea]; exact fa')
    have fc0 := (succ_eq fw).1
    have fc : IsFusible (z + 1 - bit p + bit (H+1)) := by rw [hH] at fc0; exact fc0
    have b1 := bit_le_one p
    have two : 2 * bit (H+1) = bit H := by rw [Theorem6.bit_succ]; ring
    have bH : bit H < bit p := Theorem6.bit_lt (by omega)
    have bpos := Theorem6.bit_pos (H+1)
    have leg : |(z - bit (H+1)) - (z + 1 - bit p + bit (H+1))| < 1 :=
      abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have e : ((z - bit (H+1)) + (z + 1 - bit p + bit (H+1)) + 1)/2 = z + 1 - bit (p+1) := by
      rw [Theorem6.bit_succ p]; ring
    have h := fuse_hmax fa fc leg
    rw [e] at h
    have m := le_max_left (hmax (z - bit (H+1))) (hmax (z + 1 - bit p + bit (H+1)))
    omega

/-- **Successor translates gain one place per predecessor.** For occupied y and p ≥ h(y):
S y+1−b_p = edge y (p−h y) is the fusion of S^(p−h y) y with y+1−b_p. -/
theorem succ_step {y : ℚ} (fy : IsFusible y) {p : ℕ} (hp : hmax y ≤ p) :
    hmax (y + 1 - bit p) + 1 ≤ hmax (y + gapOf y + 1 - bit p) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = hmax y + k := ⟨p - hmax y, by omega⟩
  have fs := (Splits.sj_fus fy k).1
  have es : Splits.sj y k = y + 2 * gapOf y - bit (hmax y + k) := by
    rw [Splits.sj_eq]
    show y + 1 / 2 ^ hmax y - 1 / 2 ^ hmax y / 2 ^ k =
      y + 2 * (1 / 2 ^ (hmax y + 1)) - 1 / 2 ^ (hmax y + k)
    field_simp
    ring
  rw [es] at fs
  have g := gapOf_pos y
  have g2 : 2 * gapOf y ≤ 1 := by
    have := Splits.two_gap y
    rw [this]
    exact bit_le_one (hmax y)
  have fw := translate_fus fy (hmax y + k)
  have leg : |(y + 2 * gapOf y - bit (hmax y + k)) - (y + 1 - bit (hmax y + k))| < 1 :=
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have h := fuse_hmax fs fw leg
  have e : ((y + 2 * gapOf y - bit (hmax y + k)) + (y + 1 - bit (hmax y + k)) + 1)/2 =
      y + gapOf y + 1 - bit (hmax y + k) := by ring
  rw [e] at h
  have m := le_max_right (hmax (y + 2 * gapOf y - bit (hmax y + k)))
    (hmax (y + 1 - bit (hmax y + k)))
  omega

/-- A successor above one has its predecessor at or above one. -/
theorem pred_one_le {y : ℚ} (fy : IsFusible y) (z1 : 1 ≤ y + gapOf y) : 1 ≤ y := by
  by_contra! small
  rcases z1.lt_or_eq with lt | eq
  · exact (succ_eq fy).2 1 R2.one_fus ⟨small, by unfold gapOf at lt; exact lt⟩
  · exact S3Core.one_not_succ ⟨y, fy, eq⟩

/-- **The translate height (all occupied z ≥ 1).** h(z+1−b_p) ≥ h(z)+2p for every p ≥ h(z).
Well-founded induction over occupied bases: limits by `limit_chain`, successors by
`succ_step`. -/
theorem translate_height (z : OmegaBase) : ∀ p, hmax z.val ≤ p →
    hmax z.val + 2*p ≤ hmax (z.val + 1 - bit p) := by
  refine omegaBase_wellFounded.induction (C := fun z : OmegaBase => ∀ p, hmax z.val ≤ p →
    hmax z.val + 2*p ≤ hmax (z.val + 1 - bit p)) z ?_
  intro z ih p hp
  obtain ⟨zv, fz, z1⟩ := z
  replace hp : hmax zv ≤ p := hp
  show hmax zv + 2*p ≤ hmax (zv + 1 - bit p)
  by_cases sz : IsSucc zv
  · obtain ⟨y, fy, rfl⟩ := sz
    have y1 : 1 ≤ y := pred_one_le fy z1
    have hy : hmax (y + gapOf y) = hmax y + 1 := hmax_succ fy
    have lt : y < y + gapOf y := lt_add_of_pos_right _ (gapOf_pos y)
    have hrec : hmax y + 2*p ≤ hmax (y + 1 - bit p) :=
      ih ⟨y, fy, y1⟩ lt p (show hmax y ≤ p by omega)
    have st := succ_step fy (p := p) (by omega)
    omega
  · have lz : Limit zv := ⟨fz, by linarith, sz⟩
    have h2 := (hmax_lower fz).2 z1
    exact limit_chain lz (by omega) p

/-- h(z+1) ≥ h(z)+2: z+1 is the fusion of z+1/2 with itself, and z+1/2 that of z with z. -/
theorem hmax_translate {z : ℚ} (fz : IsFusible z) : hmax z + 2 ≤ hmax (z + 1) := by
  have h1 := fuse_hmax fz fz (by simp)
  have f1 := IsFusible.fuse _ _ fz fz (by simp)
  have h2 := fuse_hmax f1 f1 (by simp)
  have e : ((z + z + 1)/2 + (z + z + 1)/2 + 1)/2 = z + 1 := by ring
  rw [e] at h2
  rw [max_self] at h1 h2
  omega

/-- **`S3Link.TranslatePrice z` for every occupied z ≥ 1** ("the pure price at a
translate"). No IH and no named hypothesis. -/
theorem translate_price {z : ℚ} (fz : IsFusible z) (z1 : 1 ≤ z) : TranslatePrice z := by
  refine ⟨fun p hp => ?_⟩
  have ht := hmax_translate fz
  have h2 := (hmax_lower fz).2 z1
  have th : hmax z + 2*p ≤ hmax (z + 1 - bit p) :=
    translate_height ⟨z, fz, z1⟩ p (show hmax z ≤ p by omega)
  omega

/-- `S3Link` `positive_edge_price` with the translate price discharged:
every positive edge over an occupied z ≥ 1 below P is a priced bottom (2q+1). -/
theorem positive_edge_priced {P z : ℚ} (ih : IH P) (fz : IsFusible z) (z1 : 1 ≤ z) (m : ℕ)
    (EP : Theorem6.edge z (m+1) ≤ P) :
    S3Amplify.BottomPrice (Theorem6.edge z (m+1)) :=
  S3Link.positive_edge_price ih fz z1 m EP (translate_price fz z1)

/-- `S3Link` `translate_bottom_price` with the translate price discharged. -/
theorem translate_bottom_priced {z : ℚ} (fz : IsFusible z) (z1 : 1 ≤ z) :
    S3Amplify.BottomPrice (z + 1) :=
  S3Link.translate_bottom_price fz z1 (translate_price fz z1)

/-- The base of x ≥ 2 is an occupied z ≥ 1 (as in `S3Link` `next_edge`). -/
theorem base_price {x : ℚ} (x2 : 2 ≤ x) : TranslatePrice (base x) := by
  have x1 : 1 ≤ x := by linarith
  have fz : IsFusible (base x) := (strip_spec x1).1
  have z1 : 1 ≤ base x := (base_spec x1).2.2 1 R2.one_fus (by linarith)
  exact translate_price fz z1

/-- `S3Link` `next_edge` with no remaining hypothesis. -/
theorem next_edge_priced {P : ℚ} (ih : IH P) {b : OmegaBase} {a N : ℚ} {s : ℕ}
    (fa : IsFusible a) (pr : Projection b a s N) (NP : N ≤ P) (x2 : 2 ≤ T^[s] a) (n : ℕ) :
    ∃ E, S3Amplify.BottomPrice E ∧ T^[s] a < E ∧ E ≤ (T^[s] a + b.val + 1)/2 ∧
      EnxLimit.Grid E (hmax ((T^[s] a + b.val + 1)/2) + 1 + n) :=
  S3Link.next_edge ih fa pr NP x2 n (base_price x2)

/-- **`S3Amplify` `amplify` with `MarkLift`, the next edge and the
translate price all discharged.** Only the caller's plain inputs remain. -/
theorem amplify_priced {P : ℚ} (ih : IH P) {b : OmegaBase} {a N : ℚ} {s n : ℕ}
    (fa : IsFusible a) (pr : Projection b a s N) (NP : N ≤ P) (la : Limit a)
    (lo : 15/8 ≤ T^[s] a) (core : b.val = 1 ∨ 5/4 ≤ b.val) (unit : b.val = 1 → T^[s] a < 2)
    (j : ℕ) (grid : EnxLimit.Grid (S^[j] a) (hmax ((a+N)/2) + n)) :
    ∃ d m, CellTrace (S^[j] a + 1) (cellR ((a+N)/2) n) d (cellR (S^[j] a) m) ∧
      2*(hmax ((a+N)/2) + 1 + n) + 2 ≤ hmax (S^[j] a) + 1 + m + s :=
  S3Link.amplify_edge ih fa pr NP la lo core unit (fun _ hx => base_price hx) j grid

end
end FusibleNumber.TheoremC.HeightBridge.EB.Translate

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Translate.fuse_hmax
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Translate.hmax_lower
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Translate.translate_fus
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Translate.hmax_ge_of_fus
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Translate.limit_chain
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Translate.succ_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Translate.pred_one_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Translate.translate_height
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Translate.hmax_translate
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Translate.translate_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Translate.positive_edge_priced
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Translate.translate_bottom_priced
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Translate.base_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Translate.next_edge_priced
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Translate.amplify_priced
