-- `LeafHighPrice`: HighStop and EntryWalk from one approach lemma.
module

public import Fusible.LeafHighWalk
public import Fusible.LeafMiddleWalk

@[expose] public section

/-!
The two leaves `Leaf_highwalk.HighStop` and `Leaf_middlewalk.EntryWalk`
 both rest on the same two counts:

* **the approach**: a pure walk whose bases all lie at or above 3/2 and which stops
  at precision K has taken at most (K−5)(K−2)/2 steps (`approach`). Bases at or above 3/2 have
  height at least four (`four_le_hmax`), a successor step raises the index, and a limit step
  raises the precision (`landing_height`).
* **the marked limits**: from a pure cell over z ≥ 7/4 at precision K, the walk
  down to 1 departs by a limit from every B_{iJ} = 7/4 − b_{i+3} − b_{i+J+3}, J ≥ 1,
  i+J+3 ≤ K; there are (K−2)(K−3)/2 of them (`marked_count`). The walk cannot step past a
  limit that lies on its grid (`itinerary_marks`).

`highStop_proved` and `entryWalk_proved` derive both leaves from these counts. Each keeps only
the walk geometry as one named hypothesis (`HighCross`, `EntryCross`): which cell the y' walk
stops at, the x' visit with its index lead, and the pay cases. Walks are `StoppedSync.Counted`,
the existing pure-step walk object. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_highprice
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos bit_le bit_lt)
open Integration (Comparison)
open StoppedSync (Counted)
open PriceLaws (gateH blockA blockB L blockBase gateH_succ)
open L_middle (Paid Entry SameBlock DiffBlock)
noncomputable section

/-! ### Heights -/

/-- A fusion tree of height n has value at most n/2. -/
theorem fusH_le_half {z : ℚ} {n : ℕ} (h : FusH z n) : z ≤ n / 2 := by
  induction h with
  | zero => simp
  | fuse a b i j _ _ _ iha ihb =>
    have hi := le_max_left (i : ℚ) j
    have hj := le_max_right (i : ℚ) j
    rw [Nat.cast_add, Nat.cast_max, Nat.cast_one]
    linarith

private theorem four_le_aux {u v : ℚ} {iu iv : ℕ} (hu : FusH u iu) (hv : FusH v iv)
    (huv : |u - v| < 1) (le : u ≤ v) (h32 : 3/2 ≤ (u + v + 1) / 2) :
    4 ≤ hmax ((u + v + 1) / 2) := by
  rcases (show (1 : ℚ) ≤ v by linarith).eq_or_lt with e | lt
  · have u1 : u = 1 := by linarith
    have e3 : (u + v + 1) / 2 = 3/2 := by rw [u1, ← e]; norm_num
    rw [e3, PriceLaws.three_halves_data.2]
  · have fv := hv.isFusible
    have hv3 : 3 ≤ hmax v := by
      have := fusH_le_half (fusH_hmax fv)
      by_contra! h
      have : (hmax v : ℚ) ≤ 2 := by exact_mod_cast (by omega : hmax v ≤ 2)
      linarith
    have := le_hmax (FusH.fuse u v iu (hmax v) hu (fusH_hmax fv) huv)
    omega

/-- Every fusible number at or above 3/2 has height at least four. -/
theorem four_le_hmax {y : ℚ} (fy : IsFusible y) (hy : 3/2 ≤ y) : 4 ≤ hmax y := by
  obtain ⟨n, hn⟩ := fy.exists_fusH
  cases hn with
  | zero => linarith
  | fuse a b i j ha hb hab =>
    rcases le_total a b with h | h
    · exact four_le_aux ha hb hab h hy
    · have e : (a + b + 1) / 2 = (b + a + 1) / 2 := by ring
      rw [e] at hy ⊢
      exact four_le_aux hb ha (by rwa [abs_sub_comm]) h hy

/-- A limit departure from (y, n) lands at a base of height at least the departure precision
h(y)+1+n, so the landing precision is strictly higher ("a limit raises precision"). -/
theorem landing_height {y : ℚ} (fy : IsFusible y) (n : ℕ)
    (f' : IsFusible (y - bit (hmax y + n + 1))) :
    hmax y + n + 1 ≤ hmax (y - bit (hmax y + n + 1)) := by
  by_contra! h
  have g1 : EnxLimit.Grid y (hmax y + n) := Splits.gridF fy (by omega)
  have g2 : EnxLimit.Grid (y - bit (hmax y + n + 1)) (hmax y + n) := Splits.gridF f' (by omega)
  have g3 := gSub g1 g2
  rw [sub_sub_cancel] at g3
  exact Splits.not_grid_half (hmax y + n) g3

/-- A successor is never on the grid below its height. -/
theorem not_succ_of_grid {x : ℚ} {g : ℕ} (gx : EnxLimit.Grid x g) (lt : g < hmax x) : ¬ IsSucc x := by
  rintro ⟨b, fb, rfl⟩
  have hh : hmax (b + gapOf b) = hmax b + 1 := hmax_succ fb
  rw [hh] at lt
  have gx' : EnxLimit.Grid (b + gapOf b) (hmax b) := gUp gx (by omega)
  have gb : EnxLimit.Grid b (hmax b) := Splits.gridF fb le_rfl
  have d := gSub gx' gb
  rw [add_sub_cancel_left] at d
  exact Splits.not_grid_half (hmax b) d

/-! ### The approach count -/

theorem counted_fus {y a : ℚ} {i n d c : ℕ} (w : Counted y i a n d c) : IsFusible y ∧ 1 ≤ y := by
  induction w with
  | stop fy lo => exact ⟨fy, lo⟩
  | succ _ _ _ ih => exact ih
  | lim _ _ _ _ ih => exact ih

/-- Twice the number of departures available below the cell (h, n): (P−5)(P−4) + 2n with
P = h+1+n its precision. -/
def pot (h n : ℕ) : ℤ := ((h : ℤ) + n - 4) * ((h : ℤ) + n - 3) + 2 * n

theorem pot_nonneg (h n : ℕ) : 0 ≤ pot h n := by
  unfold pot
  rcases le_or_gt ((h : ℤ) + n - 3) 0 with t | t
  · nlinarith
  · nlinarith

/-- Each step of a pure walk on bases at or above 3/2 raises `pot` by at least two. -/
theorem approach_gain {z a : ℚ} {m n s c : ℕ} (w : Counted z m a n s c) (hz : 3/2 ≤ z) :
    z ≤ a ∧ pot (hmax a) n + 2 * (s : ℤ) ≤ pot (hmax z) m := by
  induction w with
  | stop _ _ => exact ⟨le_rfl, by simp⟩
  | @succ b n d c fb lo tail ih =>
    obtain ⟨zb, g⟩ := ih
    have hh : hmax (S b) = hmax b + 1 := hmax_succ fb
    refine ⟨zb.trans (show b ≤ b + gapOf b by linarith [gapOf_pos b]), ?_⟩
    have key : pot (hmax b + 1) n + 2 = pot (hmax b) (n + 1) := by unfold pot; push_cast; ring
    rw [hh]
    push_cast
    linarith
  | @lim a n d c fa ns lo tail ih =>
    obtain ⟨za, g⟩ := ih
    have bp := bit_pos (hmax a + n + 1)
    refine ⟨za.trans (by linarith), ?_⟩
    have ha4 := four_le_hmax fa (by linarith)
    have f' : IsFusible (a - bit (hmax a + n + 1)) :=
      limit_sub_grid fa (by linarith) ns (Splits.gridF fa (by omega))
    have lh := landing_height fa n f'
    have key : pot (hmax a) n + 2 ≤ pot (hmax (a - bit (hmax a + n + 1))) 0 := by
      unfold pot
      have l1 : (hmax a : ℤ) + n + 1 ≤ hmax (a - bit (hmax a + n + 1)) := by exact_mod_cast lh
      have l2 : (4 : ℤ) ≤ hmax a := by exact_mod_cast ha4
      have l3 : (0 : ℤ) ≤ n := by positivity
      have p1 : (0 : ℤ) ≤ ((hmax (a - bit (hmax a + n + 1)) : ℤ) - (hmax a + n) - 1) *
          ((hmax (a - bit (hmax a + n + 1)) : ℤ) + (hmax a + n) - 6) :=
        mul_nonneg (by linarith) (by linarith)
      push_cast
      nlinarith
    push_cast
    linarith

/-- **The approach lemma**.
A pure walk from any cell to the cell (z, m), with z ≥ 3/2, has K = h(z)+1+m ≥ 5 and took
s ≤ (K−5)(K−2)/2 steps. -/
theorem approach {z a : ℚ} {m n s c : ℕ} (w : Counted z m a n s c) (hz : 3/2 ≤ z) :
    5 ≤ hmax z + 1 + m ∧ 2 * s ≤ (hmax z + 1 + m - 5) * (hmax z + 1 + m - 2) := by
  obtain ⟨-, g⟩ := approach_gain w hz
  have h4 := four_le_hmax (counted_fus w).1 hz
  have p0 := pot_nonneg (hmax a) n
  unfold pot at p0
  obtain ⟨u, hu⟩ : ∃ u, hmax z = u + 4 := ⟨hmax z - 4, by omega⟩
  refine ⟨by omega, ?_⟩
  rw [show hmax z + 1 + m - 5 = u + m by omega, show hmax z + 1 + m - 2 = u + m + 3 by omega]
  have : (2 * s : ℤ) ≤ ((u + m : ℕ) : ℤ) * ((u + m + 3 : ℕ) : ℤ) := by
    unfold pot at g
    rw [hu] at g
    have u0 : (0 : ℤ) ≤ u := by positivity
    have m0 : (0 : ℤ) ≤ m := by positivity
    push_cast at g p0 ⊢
    nlinarith
  exact_mod_cast this

/-! ### The marked limits -/

/-- An itinerary down to 1 departs by a limit from every limit above 1 that lies at or below its
start and on the grid of its starting precision: the walk cannot step past such a point. -/
theorem itinerary_marks {y : ℚ} {n D J l : ℕ} (w : CellItinerary 2 y n D J l) :
    ∀ W : Finset ℚ, (∀ x ∈ W, IsFusible x ∧ ¬ IsSucc x ∧ 1 < x ∧ x ≤ y ∧
      EnxLimit.Grid x (hmax y + 1 + n)) → W.card ≤ l := by
  induction w with
  | gate n =>
    intro W hW
    rcases W.eq_empty_or_nonempty with e | ⟨x, hx⟩
    · simp [e]
    · obtain ⟨-, -, x1, xy, -⟩ := hW x hx
      push_cast at xy
      linarith
  | @succ b n d j l fb lo tail ih =>
    intro W hW
    apply ih
    intro x hx
    obtain ⟨fx, nx, x1, xy, gx⟩ := hW x hx
    have hh : hmax (S b) = hmax b + 1 := hmax_succ fb
    refine ⟨fx, nx, x1, ?_, ?_⟩
    · by_contra! hb
      rcases xy.eq_or_lt with e | lt
      · exact nx ⟨b, fb, e⟩
      · exact (succ_eq fb).2 x fx ⟨hb, lt⟩
    · have e : hmax b + 1 + (n + 1) = hmax (S b) + 1 + n := by rw [hh]; omega
      rw [e]; exact gx
  | @lim y n d j l fy ns lo tail ih =>
    intro W hW
    have bp := bit_pos (hmax y + n + 1)
    have y0 : 0 < y := by push_cast at lo; linarith
    have f' : IsFusible (y - bit (hmax y + n + 1)) :=
      limit_sub_grid fy y0 ns (Splits.gridF fy (by omega))
    have lh := landing_height fy n f'
    have key := ih (W.erase y) (by
      intro x hx
      obtain ⟨hxy, hxW⟩ := Finset.mem_erase.mp hx
      obtain ⟨fx, nx, x1, xy, gx⟩ := hW x hxW
      have lt : x < y := lt_of_le_of_ne xy hxy
      have gx' : EnxLimit.Grid x (hmax y + n + 1) := by
        rw [show hmax y + n + 1 = hmax y + 1 + n by omega]; exact gx
      have gy : EnxLimit.Grid y (hmax y + n + 1) := Splits.gridF fy (by omega)
      have step := gStep gx' gy lt
      refine ⟨fx, nx, x1, ?_, gUp gx' (by omega)⟩
      have : bit (hmax y + n + 1) = 1 / 2 ^ (hmax y + n + 1) := rfl
      linarith)
    have := Finset.pred_card_le_card_erase (s := W) (a := y)
    omega

/-- The marked limits B_{iJ} = 7/4 − b_{i+3} − b_{i+J+3} with J ≥ 1 (the deficits
b_2 + b_{i'} + b_{j'}, i' = i+3 < j' = i+J+3). -/
theorem mark_props (i J : ℕ) (hJ : 1 ≤ J) :
    IsFusible (blockBase i J) ∧ ¬ IsSucc (blockBase i J) ∧ 1 < blockBase i J ∧
      blockBase i J < 7/4 ∧ EnxLimit.Grid (blockBase i J) (i + J + 3) := by
  obtain ⟨f, h⟩ := PriceLaws.blockBase_data i J
  have e : blockBase i J = 7/4 - bit (i + 1 + 2) - bit (i + J + 3) := rfl
  have g : EnxLimit.Grid (blockBase i J) (i + J + 3) := by
    have g74 : EnxLimit.Grid (7/4 : ℚ) (i + J + 3) := gUp (n := 2) ⟨7, by norm_num⟩ (by omega)
    have gb1 : EnxLimit.Grid (bit (i + 1 + 2)) (i + J + 3) := gUp (n := i + 1 + 2) ⟨1, by simp [bit]⟩ (by omega)
    have gb2 : EnxLimit.Grid (bit (i + J + 3)) (i + J + 3) := ⟨1, by simp [bit]⟩
    rw [e]; exact gSub (gSub g74 gb1) gb2
  refine ⟨f, not_succ_of_grid g (by omega), ?_, ?_, g⟩
  · have a := bit_le (show 3 ≤ i + 1 + 2 by omega)
    have b := bit_le (show 4 ≤ i + J + 3 by omega)
    have b3 : bit 3 = 1/8 := by norm_num [bit]
    have b4 : bit 4 = 1/16 := by norm_num [bit]
    have a' : bit (i + 1 + 2) ≤ 1/8 := a.trans_eq b3
    have b' : bit (i + J + 3) ≤ 1/16 := b.trans_eq b4
    rw [e]
    generalize bit (i + 1 + 2) = X at a' ⊢
    generalize bit (i + J + 3) = Y at b' ⊢
    linarith
  · rw [e]; linarith [bit_pos (i + 1 + 2), bit_pos (i + J + 3)]

theorem bit_inj {a b : ℕ} (h : bit a = bit b) : a = b := by
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact absurd h (bit_lt h1).ne'
  · exact h1
  · exact absurd h (bit_lt h1).ne

theorem blockBase_inj {i J i' J' : ℕ} (e : blockBase i J = blockBase i' J') : i = i' ∧ J = J' := by
  have h1 := (PriceLaws.blockBase_data i J).2
  have h2 := (PriceLaws.blockBase_data i' J').2
  rw [e] at h1
  have hs : i' + J' + 3 = i + J + 3 := by omega
  have e2 : L (i + 1) = L (i' + 1) := by
    unfold blockBase at e; rw [hs] at e; linarith
  unfold L at e2
  have := bit_inj (show bit (i + 1 + 2) = bit (i' + 1 + 2) by linarith)
  omega

theorem tri_sum (M : ℕ) : 2 * (∑ i ∈ Finset.range M, (M - i)) = M * (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ']
    have : ∑ i ∈ Finset.range M, (M + 1 - (i + 1)) = ∑ i ∈ Finset.range M, (M - i) :=
      Finset.sum_congr rfl (fun i _ => by omega)
    rw [this, Nat.sub_zero, mul_add, ih]
    ring

/-- **The marked-limit count**: the itinerary from a pure cell over z ≥ 7/4 at
precision K = h(z)+1+m has λ ≥ (K−2)(K−3)/2 limit departures. -/
theorem marked_count {z : ℚ} {m D J l : ℕ} (fz : IsFusible z) (it : CellItinerary 2 z m D J l)
    (hz : 7/4 ≤ z) : (hmax z + 1 + m - 2) * (hmax z + 1 + m - 3) ≤ 2 * l := by
  have h4 := four_le_hmax fz (by linarith)
  obtain ⟨M, hM⟩ : ∃ M, M = hmax z + 1 + m - 3 := ⟨_, rfl⟩
  have hW : ∀ x ∈ ((Finset.range M).sigma (fun i => Finset.Icc 1 (M - i))).image
      (fun x => blockBase x.1 x.2),
      IsFusible x ∧ ¬ IsSucc x ∧ 1 < x ∧ x ≤ z ∧ EnxLimit.Grid x (hmax z + 1 + m) := by
    intro x hx
    obtain ⟨⟨i, J'⟩, hd, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hd
    show IsFusible (blockBase i J') ∧ ¬ IsSucc (blockBase i J') ∧ 1 < blockBase i J' ∧
      blockBase i J' ≤ z ∧ EnxLimit.Grid (blockBase i J') (hmax z + 1 + m)
    obtain ⟨f, ns, one, lt, g⟩ := mark_props i J' hd.2.1
    exact ⟨f, ns, one, by linarith, gUp g (by omega)⟩
  have card : (((Finset.range M).sigma (fun i => Finset.Icc 1 (M - i))).image
      (fun x => blockBase x.1 x.2)).card = ∑ i ∈ Finset.range M, (M - i) := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_sigma]
      exact Finset.sum_congr rfl (fun i _ => by simp)
    · rintro ⟨i, J1⟩ _ ⟨i', J2⟩ _ e
      have e' : blockBase i J1 = blockBase i' J2 := e
      obtain ⟨a, b⟩ := blockBase_inj e'
      subst a; subst b; rfl
  have cl := itinerary_marks it _ hW
  have t := tri_sum M
  rw [show hmax z + 1 + m - 2 = M + 1 by omega, ← hM]
  have : M * (M + 1) ≤ 2 * l := by rw [← t, ← card]; omega
  rw [mul_comm]; exact this

/-! ### HighStop -/

/-- **Named hypothesis** (the walk geometry; the counts are
proved here). For a comparison at or above 7/4, write x' = 𝒞(a,i) − b_j, y' = 𝒞(b,k) − b_{e'},
j = N−p, e' = N−q. Either

* the pay case: r makes the visit that (9) needs; or
* the stop: y' is a pure cell 𝒞(b',n') and its walk reaches (z, m), its first base
  z ≤ a', which is at least 7/4 ("it cannot skip 7/4"); x' reaches (z, m+d) with index lead
  d ≥ 1 and arrival precision K+d ≥ j−1, K = h(z)+1+m; e' ≥ 4. -/
def HighCross : Prop := ∀ {P F r a b : ℚ} {N p q i k : ℕ},
  Comparison P F r a b N p q i k → a < b → 7/4 ≤ a →
    (IsFusible r ∧ Paid r a N p) ∨
    ∃ (z b' : ℚ) (n' m d s t c : ℕ), 7/4 ≤ z ∧ 1 ≤ d ∧ 4 ≤ N - q ∧
      N - p ≤ hmax z + 1 + m + d + 1 ∧
      cellR b k - bit (N-q) = cellR b' n' ∧ Counted z m b' n' s c ∧
      CellTrace 1 (cellR a i - bit (N-p)) t (cellR z (m+d))

/-- HighStop with K = h(z)+1+m: the approach count and the marked-limit count are proved. -/
theorem highStop_proved (h : HighCross) : Leaf_highwalk.HighStop := by
  intro P F r a b N p q i k c ab ha
  rcases h c ab ha with pay | ⟨z, b', n', m, d, s, t, c', z74, d1, e4, jK, ey, w, wx⟩
  · exact Or.inl pay
  · right
    obtain ⟨fz, z1⟩ := counted_fus w
    obtain ⟨K5, hs⟩ := approach w (by linarith)
    obtain ⟨D, J, l, it⟩ := counted_itinerary (C := 2) (by norm_num) fz (by push_cast; linarith) m
    have hl := marked_count fz it z74
    refine ⟨z, hmax z + 1 + m, d, s, l, m, t, D, J, fz, z1, K5, d1, e4, jK, hs, hl, ?_, wx, it⟩
    rw [ey]
    exact (w.trace).lower (by norm_num)

/-- The High slot under the walk geometry alone. -/
theorem high_of_cross (h : HighCross) : Integration.High :=
  Leaf_highwalk.high_of_stop (highStop_proved h)

/-! ### EntryWalk -/

/-- The price of a cell over the gate L_i: (16) with J = T = 0. -/
theorem price_gate {P : ℚ} (ih : IH P) (i n : ℕ) (lt : cellR (L i) n < P) :
    (hmax (cellR (L i) n) : ℤ) = gateH i (6 + n) := by
  have h := PriceLaws.block_price_cell ih i 0 0 n (by simpa [PriceLaws.blockBase_zero] using lt)
  simpa [PriceLaws.blockBase_zero] using h

theorem price_gate0 {P : ℚ} (ih : IH P) (i : ℕ) (lt : cellR (L i) 0 < P) :
    (hmax (cellR (L i) 0) : ℤ) = gateH i 6 := by
  have h := price_gate ih i 0 lt
  simpa using h

/-- The y' side of the entry case: y' is the translate on L_m (approach cost 0),
or its walk reaches 𝒞(7/4, n) and one limit step later is the translate on L_m, m = K−2. The x'
side is the entry case's own data (`L_middle.Entry`). -/
def EntryApproach (y' : ℚ) (hx' j : ℤ) : Prop :=
  ∃ (m : ℕ) (P1 : ℤ), 7 ≤ P1 ∧ gateH m P1 ≤ hx' ∧ j ≤ P1 + m + 2 ∧
    (y' = cellR (L m) 0 ∨
      ∃ (b' : ℚ) (n' n s c : ℕ), y' = cellR b' n' ∧ Counted (7/4) n b' n' s c ∧
        m + 2 = hmax (7/4 : ℚ) + 1 + n)

/-- The y' side of the different-block case: the y' walk reaches 𝒞(L_{i+1}, n)
(precision K = i+6+n) after s steps, and y gains the gate increment there. The x' side is the
different-block case's own data (`L_middle.DiffBlock`). -/
def DiffApproach (y' : ℚ) (hx' hx hy j : ℤ) : Prop :=
  ∃ (i J T n s c : ℕ) (b' : ℚ) (n' : ℕ) (P1 δ lift : ℤ), (δ = 0 ∨ δ = 1) ∧ (lift = 0 ∨ lift = 1) ∧
    hx' + lift = gateH i P1 + J * (P1 - J - 4) + T ∧
    hx - hx' = 2 * blockA i * P1 + blockA i + blockB i + J + δ ∧
    2 * (J : ℤ) + T + 6 ≤ P1 ∧ j ≤ P1 + i + 1 ∧
    y' = cellR b' n' ∧ Counted (L (i+1)) n b' n' s c ∧
    gateH i (2 * ((n : ℤ) + 6) + 2) - gateH i (2 * ((n : ℤ) + 6)) ≤ hy - hmax y'

/-- **Named hypothesis** (the walk geometry for y from at or above
7/4; the approach count and the y' prices are proved here). `EntryWalk`'s four cases with
`Entry` and `DiffBlock` replaced by the walks they are computed from. -/
structure EntryCross : Prop where
  walk : ∀ {P F r a b : ℚ} {N p q i k : ℕ}, Comparison P F r a b N p q i k →
    IsFusible r → a < b → 3/2 ≤ a → a < 7/4 → 7/4 ≤ b → hmax b + 1 + k < N - p →
    Paid r a N p ∨
    EntryApproach (cellR b k - bit (N-q)) (hmax (cellR a i - bit (N-p))) ((N-p : ℕ) : ℤ) ∨
    SameBlock (hmax (cellR a i - bit (N-p))) (hmax (cellR a i))
      (hmax (cellR b k - bit (N-q))) (hmax (cellR b k)) ((N-p : ℕ) : ℤ) ((N-q : ℕ) : ℤ) ∨
    DiffApproach (cellR b k - bit (N-q)) (hmax (cellR a i - bit (N-p))) (hmax (cellR a i))
      (hmax (cellR b k)) ((N-p : ℕ) : ℤ)

/-- Entry pricing: y' costs at most s + 1 + H_m(6) with 2s ≤ m². -/
theorem entry_price {P y' : ℚ} {m : ℕ} (ih : IH P) (fy : IsFusible y') (yP : y' < P)
    (start : y' = cellR (L m) 0 ∨
      ∃ (b' : ℚ) (n' n s c : ℕ), y' = cellR b' n' ∧ Counted (7/4) n b' n' s c ∧
        m + 2 = hmax (7/4 : ℚ) + 1 + n) :
    ∃ s : ℕ, 2 * (s : ℤ) ≤ (m : ℤ) ^ 2 ∧ (hmax y' : ℤ) ≤ s + 1 + gateH m 6 := by
  rcases start with e | ⟨b', n', n, s, c, ey, w, hm⟩
  · refine ⟨0, by positivity, ?_⟩
    have h0 := price_gate0 ih m (by rw [← e]; exact yP)
    rw [e]
    push_cast
    linarith
  · obtain ⟨f74, -⟩ := counted_fus w
    obtain ⟨-, hs⟩ := approach w (by norm_num)
    have one : (1 : ℚ) ≤ cellR (7/4) n := by
      linarith [(ReferenceBit.cell_bounds (7/4 : ℚ) n).1]
    have land := StoppedSync.landing f74 n
    have eL : (7/4 : ℚ) - bit (hmax (7/4 : ℚ) + n + 1) = L m := by
      unfold L; rw [show m + 2 = hmax (7/4 : ℚ) + n + 1 by omega]
    have st : CellTrace 1 (cellR (7/4) n) (0 + 1) (cellR (L m) 0) := by
      have := CellTrace.step one (CellTrace.nil (floor := 1) (T (cellR (7/4) n)))
      rwa [land, eL] at this
    have full := ((w.trace).lower (by norm_num)).append st
    rw [← ey] at full
    obtain ⟨-, lt, hp⟩ := CellTrace.price_below ih fy yP full
    have hL := price_gate0 ih m lt
    refine ⟨s, ?_, ?_⟩
    · have : 2 * s ≤ m * m := by
        rw [show hmax (7/4 : ℚ) + 1 + n = m + 2 by omega] at hs
        exact hs.trans (Nat.mul_le_mul (by omega) (by omega))
      rw [sq]; exact_mod_cast this
    · rw [hp]; push_cast; linarith [hL]

/-- Different-block pricing of y': s ≤ K²/2 and the gate price at L_{i+1}. -/
theorem diff_price {P y' b' : ℚ} {i n n' s c : ℕ} (ih : IH P) (fy : IsFusible y') (yP : y' < P)
    (ey : y' = cellR b' n') (w : Counted (L (i+1)) n b' n' s c) :
    2 * (s : ℤ) ≤ ((i + 6 + n : ℕ) : ℤ) ^ 2 ∧
      (hmax y' : ℤ) ≤ s + (((i + 6 + n : ℕ) : ℤ) - i - 2) ^ 2 +
        gateH i (2 * (((i + 6 + n : ℕ) : ℤ) - i)) := by
  have hL1 := (PriceLaws.L_data (i+1)).2
  have L32 : (3/2 : ℚ) ≤ L (i+1) := by
    have := bit_le (show 3 ≤ i + 1 + 2 by omega)
    have b3 : bit 3 = 1/8 := by norm_num [bit]
    have e : L (i+1) = 7/4 - bit (i + 1 + 2) := rfl
    have a' : bit (i + 1 + 2) ≤ 1/8 := this.trans_eq b3
    rw [e]
    generalize bit (i + 1 + 2) = X at a' ⊢
    linarith
  obtain ⟨-, hs⟩ := approach w L32
  rw [hL1] at hs
  have full := (w.trace).lower (by norm_num : (1 : ℚ) ≤ 2)
  rw [← ey] at full
  obtain ⟨-, lt, hp⟩ := CellTrace.price_below ih fy yP full
  have hg := price_gate ih (i+1) n lt
  rw [gateH_succ] at hg
  have eK : ((i + 6 + n : ℕ) : ℤ) - i = (6 + n : ℤ) := by push_cast; ring
  refine ⟨?_, ?_⟩
  · have : 2 * s ≤ (i + 6 + n) * (i + 6 + n) := by
      rw [show i + 1 + 4 + 1 + n = i + 6 + n by omega] at hs
      exact hs.trans (Nat.mul_le_mul (by omega) (by omega))
    rw [sq]; exact_mod_cast this
  · rw [hp, eK]; push_cast; linarith [hg]

/-- EntryWalk from the walk geometry alone. -/
theorem entryWalk_proved (h : EntryCross) : Leaf_middlewalk.EntryWalk := by
  refine ⟨fun {P F r a b N p q i k} c fr ab al au bl yj => ?_⟩
  obtain ⟨fy', yP⟩ := Leaf_highwalk.shifted_cell c.lr c.gr c.rp c.positive
  rcases h.walk c fr ab al au bl yj with pay | entry | same | diff
  · exact Or.inl pay
  · obtain ⟨m, P1, P7, px, jb, start⟩ := entry
    obtain ⟨s, s2, py⟩ := entry_price c.ih fy' yP start
    exact Or.inr (Or.inl ⟨m, s, P1, P7, s2, px, py, jb⟩)
  · exact Or.inr (Or.inr (Or.inl same))
  · obtain ⟨i', J, T, n, s, c', b', n', P1, δ, lift, δ01, l01, px, ix, JP, jb, ey, w, iy⟩ := diff
    obtain ⟨s2, py⟩ := diff_price c.ih fy' yP ey w
    have eK : ((i' + 6 + n : ℕ) : ℤ) - i' = (n : ℤ) + 6 := by push_cast; ring
    refine Or.inr (Or.inr (Or.inr ⟨i', J, T, i' + 6 + n, s, P1, δ, lift, δ01, l01, by omega,
      px, ix, JP, jb, py, s2, ?_⟩))
    rw [eK]; exact iy

/-- The Middle slot (corrected by `IsFusible r`) under the walk geometry alone. -/
theorem middle_of_cross (h : EntryCross) : L_middle.MiddleR :=
  Leaf_middlewalk.middle_of_entry (entryWalk_proved h)

#print axioms four_le_hmax
#print axioms landing_height
#print axioms approach
#print axioms itinerary_marks
#print axioms marked_count
#print axioms highStop_proved
#print axioms high_of_cross
#print axioms entry_price
#print axioms diff_price
#print axioms entryWalk_proved
#print axioms middle_of_cross

end
end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_highprice
