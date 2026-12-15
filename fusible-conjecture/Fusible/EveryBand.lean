module

public import Fusible.Band
public import Fusible.NonHigh
public import Fusible.Freeze

@[expose] public section

/-!
# the every-band induction for Conjecture 7.1 with the tie-tolerant price

Ingredients: the tie-tolerant price, the row classes and item order, the band step
and the integer endpoint.

1. Symbolic cut `C` (any natural number): `DropC C x d z` is the first drop below `C`;
   `WeakRace C r F` is the scalar price `d_F + h(z_F) ≤ d_r + h(z_r)` ((1));
   `StrictRace C r F` is the old two-coordinate race at cut `C`.
   `InputN C P v F g n` is the `InputAll` with the band field `C - 1 < v < C` (non-integer base) and
   no row-kind field. `normalizeN` is `RA.normalizeAll` with the band field generic.
2. The band step with the weak price : at a limit `P ≥ 3` with base `v`,
   * a non-HIGH split of `S P` rolls back to a legal non-HIGH split of `P` (`upper_of_nonHigh`), which
     `nonHighBounds` prices: `h(P) ≤ h(T P) + 1`;
   * a HIGH split of `S P` at a non-integer base normalizes (`normalizeN`) to an admitted row with
     `h(F) + 1 = h(P)`; the weak price gives `h(F) ≤ h(T P)` and the squeeze gives Good at `P`;
   * at an integer base the named hypothesis `IntBase` supplies a non-HIGH split of `S P`.
   At a successor `q = S p ≥ 3`, `T q = S (T p)` (`good_succ`). Below 3: `Band.below3_inv`.
   The invariant is Good only (`IH P` = Good below `P`); no HighFromOne, no MD/SW screen.
3. The four row classes, in disjoint order: `F < C` (item 1), GATE/RUN (item 3),
   remaining cell operands (item 2), remaining operands (item 4). Top theorem `conj_7_1_everyband`.
   `sform_of_good`: Good everywhere gives the S-form at every first successor.
   `items_of_good`: Good everywhere implies Item1, Item2, Item4 and IntBase (no vacuity).
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-! ## 1. Drops below a symbolic cut, weak and strict prices -/

/-- `DropC C x d z`: `z = T^d x`, every point before `z` is `≥ C`, and `z < C`. -/
inductive DropC (C : ℚ) : ℚ → ℕ → ℚ → Prop
  | here {t} : t < C → DropC C t 0 t
  | step {t j z} : C ≤ t → DropC C (T t) j z → DropC C t (j+1) z

/-- The drop is determined by its start. -/
theorem dropC_unique {C x : ℚ} {d z d' z'} (h : DropC C x d z) (h' : DropC C x d' z') :
    d = d' ∧ z = z' := by
  induction h generalizing d' z' with
  | here lt =>
    cases h' with
    | here _ => exact ⟨rfl, rfl⟩
    | step ge _ => exact absurd ge (not_le.mpr lt)
  | step ge _ ih =>
    cases h' with
    | here lt => exact absurd ge (not_le.mpr lt)
    | step _ rest =>
      obtain ⟨e1, e2⟩ := ih rest
      exact ⟨by omega, e2⟩

/-- **The tie-tolerant scalar price** `Race^Σ_C` ((1)): `d_F + h(z_F) ≤ d_r + h(z_r)`. -/
def WeakRace (C r F : ℚ) : Prop := ∃ dr zr dF zF, DropC C r dr zr ∧ DropC C F dF zF ∧
  dF + hmax zF ≤ dr + hmax zr

/-- The old two-coordinate drop race (`Race.DropRace`) at cut `C`. -/
def StrictRace (C r F : ℚ) : Prop := ∃ dr zr dF zF, DropC C r dr zr ∧ DropC C F dF zF ∧
  dF ≤ dr ∧ hmax zF ≤ hmax zr ∧ (dF < dr ∨ hmax zF < hmax zr)

theorem weak_of_strict {C r F : ℚ} (h : StrictRace C r F) : WeakRace C r F := by
  obtain ⟨dr, zr, dF, zF, pr, pF, t1, t2, _⟩ := h
  exact ⟨dr, zr, dF, zF, pr, pF, by omega⟩

/-- Smaller Good prices a drop path below `P` (`Race.price3` at cut `C ≥ 1`). -/
theorem priceC {C t z P : ℚ} {j : ℕ} (C1 : 1 ≤ C) (path : DropC C t j z) (ih : IH P)
    (ht : IsFusible t) (lt : t < P) : IsFusible z ∧ hmax t = j + hmax z := by
  induction path with
  | here => exact ⟨ht, by simp⟩
  | @step t _ _ lo _ rec =>
    have t1 : (1:ℚ) ≤ t := C1.trans lo
    have hh := ih _ ht lt _ _ _ (strip_spec t1)
    change IsFusible (T _) ∧ hmax _ = hmax (T _) + 1 at hh
    obtain ⟨fz, e⟩ := rec hh.1 ((T_lt t1).trans lt)
    exact ⟨fz, by omega⟩

/-! ## Admitted rows at cut `C` -/

/-- the `InputAll` at a symbolic cut: base `C - 1 < v < C` (so `v` is not an integer and `P < C + 1`),
no row-kind field. -/
structure InputN (C : ℕ) (P v F g : ℚ) (n : ℕ) : Prop where
  lim : Limit P
  band : 2 < v
  cut : (C : ℚ) - 1 < v ∧ v < C
  iv : InIv v (S v) P n
  upper : InIv v (S v) ((g + S F + 1)/2) n
  split : Split P F g
  legal : |S F - g| < 1
  sg : IsSucc g
  coarse : hmax g < hmax (S F)
  high : Z v ≤ F ∧ Z v ≤ g

/-- The record certificate pays strictly (`RA.paysAll`, cut-free). -/
theorem record_pays {C : ℕ} {P v F g : ℚ} {n} (h : InputN C P v F g n) (ih : IH P)
    (cert : RecordAbove (ref P v n) F) : hmax F+1 < hmax P := by
  let r := ref P v n
  have hr : IsFusible r := membership h.lim.1 h.iv ih
  have ⟨_, _, _, _, rp⟩ := descent_value h.iv
  have ⟨leg, eq⟩ := Theorem6.window_fusion (v := v) (q := P) (n := n)
    (by simpa [Theorem6.edge, S, sub_self, add_sub_cancel_left] using h.iv.2.2.2.2.1)
    (by simpa [Theorem6.edge, S, sub_self, add_sub_cancel_left] using h.iv.2.2.2.2.2)
  have cap := (Splits.fuse_lb (Splits.sj_fus h.iv.1 (n+1)).1 hr leg eq.symm).2.2
  change hmax r+1 ≤ hmax P at cap
  suffices hmax F < hmax r by omega
  obtain ⟨j,z,d,path,grid,record⟩ := cert
  have f1 : 1 ≤ F := by linarith [h.high.1, h.band, gapOf_pos v]
  obtain ⟨fz, e⟩ := price path f1 ih hr rp
  have hd := grid _ (Splits.gridF fz le_rfl)
  change hmax r = j+hmax z at e
  omega

/-- The weak price, under smaller Good, gives `h(F) ≤ h(T P)`. -/
theorem weak_pays {C : ℕ} {P v F g : ℚ} {n} (h : InputN C P v F g n) (ih : IH P)
    (race : WeakRace C (ref P v n) F) : hmax F ≤ hmax (ref P v n) := by
  obtain ⟨dr, zr, dF, zF, pr, pF, t⟩ := race
  have C1 : (1:ℚ) ≤ C := by linarith [h.cut.2, h.band]
  have hr : IsFusible (ref P v n) := membership h.lim.1 h.iv ih
  have ⟨_, _, _, _, rp⟩ := descent_value h.iv
  have fP : F < P := by
    have h1 := h.split.value; have h2 := h.split.valid; rw [abs_lt] at h2; linarith
  obtain ⟨_, er⟩ := priceC C1 pr ih hr rp
  obtain ⟨_, eF⟩ := priceC C1 pF ih h.split.left fP
  omega

/-! ## Band-free normalization (`RA.normalizeAll` with the band field generic) -/

theorem normalizeN {C : ℕ} {P v a b : ℚ} {n} (row : PairedHigh P v a b n) (band : 2 < v)
    (cut : (C : ℚ) - 1 < v ∧ v < C) :
    ∃ F g, InputN C P v F g n ∧ hmax F+1 = hmax P := by
  have hv := row.window.1
  have lo : Theorem6.edge v n ≤ S P := by
    simpa [Theorem6.edge, S, add_sub_cancel_left] using row.window.2.2.2.2.1
  have hi : S P < Theorem6.edge v (n+1) := by
    simpa [Theorem6.edge, S, add_sub_cancel_left] using row.window.2.2.2.2.2
  have piv := Theorem6.iv_of_edges hv (Theorem6.limit_le_pred (Theorem6.edge_limit hv (by linarith) n) row.pred.1 lo)
    ((show P < S P by linarith [gapOf_pos P]).trans hi)
  have za := row.high
  have zb := za.trans row.ordered
  have sp := row.split
  have sP : IsSucc (S P) := ⟨P,row.pred.1,rfl⟩
  have succOf {f g : ℚ} (s : Split (S P) f g) (zf : Z v ≤ f) : IsSucc f := by
    by_contra no
    exact (s.value ▸ R2.limit_fuse_ns s.left (by linarith [gapOf_pos v]) no s.right s.valid) sP
  have sa := succOf sp za
  have sb := succOf sp.swap zb
  have hp : hmax (S P) = hmax P+1 := hmax_succ row.pred.1
  have bounds := (Splits.fuse_lb sp.left sp.right sp.valid sp.value.symm).2
  have tall : hmax a = hmax P ∨ hmax b = hmax P := by
    by_contra! small
    have apos := SE1.hmax_pos sp.left (by linarith [gapOf_pos v] : 0 < a)
    have gg := gFuse (Splits.gridF sp.left (m := hmax P-1) (by omega))
      (Splits.gridF sp.right (m := hmax P-1) (by omega))
    rw [sp.value, show hmax P-1+1=hmax P by omega] at gg
    exact RunLow32.not_succ_of_grid hp gg sP
  obtain ⟨f,g,s,sf,sg,zf,zg,hh⟩ : ∃ f g, Split (S P) f g ∧ IsSucc f ∧ IsSucc g ∧ Z v ≤ f ∧ Z v ≤ g ∧
      hmax f = hmax P := by
    rcases tall with h|h
    · exact ⟨a,b,sp,sa,sb,za,zb,h⟩
    · exact ⟨b,a,sp.swap,sb,sa,zb,za,h⟩
  obtain ⟨F,hF,eq⟩ := sf
  have ef : f = S F := eq
  subst f
  have FH : hmax F+1 = hmax P := (hmax_succ hF).symm.trans hh
  have delta := SE1.gap_two (y := P) (z := F) FH
  have lower := Theorem6.limit_le_pred (SE1.runlim_ns hv) hF zf
  have val : (F+g+1)/2 = P := by have := s.value; dsimp only [S] at this; linarith
  have top : P < Z v+1 := by
    have e := hi
    unfold Theorem6.edge at e
    linarith [gapOf_pos P, gapOf_pos v, div_pos (gapOf_pos v) (show (0:ℚ)<2^(n+1) by positivity)]
  have legal : |F-g| < 1 := by rw [abs_lt]; constructor <;> linarith
  have gh := (Splits.fuse_lb hF s.right legal val.symm).2.2
  have up : (g + S F + 1)/2 = S P := by linarith [s.value]
  have sfh : hmax (S F) = hmax P := (hmax_succ hF).trans FH
  exact ⟨F,g,⟨row.pred,band,cut,piv,up.symm ▸ row.window,⟨hF,s.right,legal,val⟩,s.valid,sg,
    by rw [sfh]; omega,⟨lower,zg⟩⟩,FH⟩

/-! ## 2. The band step with the weak price -/

/-- Good at `P` from smaller Good and `h(P) ≤ h(T P) + 1` (the cap supplies `≥`). -/
theorem good_of_upper {P : ℚ} (hP : IsFusible P) (P1 : 1 ≤ P) (ih : IH P)
    (up : hmax P ≤ hmax (T P) + 1) : Good P := by
  have iv := strip_spec P1
  have hr : IsFusible (T P) := membership hP iv ih
  have ⟨leg, eq⟩ := Theorem6.window_fusion (v := base P) (q := P) (n := idx P)
    (by simpa [Theorem6.edge, S, sub_self, add_sub_cancel_left] using iv.2.2.2.2.1)
    (by simpa [Theorem6.edge, S, sub_self, add_sub_cancel_left] using iv.2.2.2.2.2)
  have cap := (Splits.fuse_lb (Splits.sj_fus iv.1 (idx P+1)).1 hr leg eq.symm).2.2
  intro x y n iv'
  rw [← T_eq iv']
  exact ⟨hr, by omega⟩

/-- **Successor step** ((b)): at `q = S p ≥ 1` in a positive window, `T q = S (T p)`. -/
theorem good_succ {p : ℚ} (hp : IsFusible p) (q1 : 1 ≤ S p) (vpos : 0 < base (S p))
    (ih : IH (S p)) : Good (S p) := by
  have iv := strip_spec q1
  have hv := iv.1
  have lo : Theorem6.edge (base (S p)) (idx (S p)) ≤ S p := by
    simpa [Theorem6.edge, S, add_sub_cancel_left] using iv.2.2.2.2.1
  have hi : S p < Theorem6.edge (base (S p)) (idx (S p) + 1) := by
    simpa [Theorem6.edge, S, add_sub_cancel_left] using iv.2.2.2.2.2
  have plt : p < S p := by dsimp only [S]; linarith [gapOf_pos p]
  have piv := Theorem6.iv_of_edges hv
    (Theorem6.limit_le_pred (Theorem6.edge_limit hv vpos _) hp lo) (plt.trans hi)
  have gp := ih p hp plt _ _ _ piv
  have tp := T_eq piv
  rw [← tp] at gp
  have tq := T_eq iv
  have g2 := SE1.gap_two (y := p) (z := T p) gp.2.symm
  have eqT : T (S p) = T p + gapOf (T p) := by
    rw [tq, g2, tp]
    simp only [partner, Theorem6.S, S]
    ring
  refine good_of_upper (P := S p) (succ_eq hp).1 q1 ih ?_
  rw [eqT]
  have h3 := gp.2
  have h1 : hmax (T p + gapOf (T p)) = hmax (T p) + 1 := hmax_succ gp.1
  have h2 : hmax (S p) = hmax p + 1 := hmax_succ hp
  omega

/-- `HeightBridge.predChild` (private there), with the height of the rolled-back child. -/
theorem predChild' {p a b : ℚ} (hp : IsFusible p) (s : Split (S p) a b)
    (ha : 0 < a) (hb : 0 < b) :
    (∃ a₀, IsFusible a₀ ∧ a = S a₀ ∧ a₀ + 2 * gapOf p = a ∧ hmax a₀ + 1 = hmax p) ∨
    (∃ b₀, IsFusible b₀ ∧ b = S b₀ ∧ b₀ + 2 * gapOf p = b ∧ hmax b₀ + 1 = hmax p) := by
  have ns : IsSucc (S p) := ⟨p, hp, rfl⟩
  have sa : IsSucc a := by
    by_contra h
    exact (s.value ▸ R2.limit_fuse_ns s.left ha h s.right s.valid) ns
  have sb : IsSucc b := by
    by_contra h
    exact (s.swap.value ▸ R2.limit_fuse_ns s.right hb h s.left s.swap.valid) ns
  have lb := (Splits.fuse_lb s.left s.right s.valid s.value.symm).2
  have hh : hmax (S p) = hmax p + 1 := hmax_succ hp
  have tall : hmax a = hmax p ∨ hmax b = hmax p := by
    by_contra! small
    have apos := SE1.hmax_pos s.left ha
    have gg := gFuse (Splits.gridF s.left (m := hmax p-1) (by omega))
      (Splits.gridF s.right (m := hmax p-1) (by omega))
    rw [s.value,show hmax p-1+1=hmax p by omega] at gg
    exact RunLow32.not_succ_of_grid hh gg ns
  rcases tall with h|h
  · left
    obtain ⟨x,hx,e⟩ := sa
    have hxH : hmax (S x) = hmax x + 1 := hmax_succ hx
    have ex : hmax x + 1 = hmax p := hxH.symm.trans ((congrArg hmax e).symm.trans h)
    exact ⟨x,hx,e,by rw [e, Splits.two_gap]; unfold gapOf; rw [ex],ex⟩
  · right
    obtain ⟨x,hx,e⟩ := sb
    have hxH : hmax (S x) = hmax x + 1 := hmax_succ hx
    have ex : hmax x + 1 = hmax p := hxH.symm.trans ((congrArg hmax e).symm.trans h)
    exact ⟨x,hx,e,by rw [e, Splits.two_gap]; unfold gapOf; rw [ex],ex⟩

/-- **Non-HIGH route**: a split of `S P` with a child below `Z (base P)` rolls back to a
legal non-HIGH split of `P` whose rolled child has height `h(P) - 1`; `nonHighBounds` prices it. -/
theorem upper_of_nonHigh {P a b : ℚ} (hP : Limit P) (P3 : 3 ≤ P) (ih : IH P)
    (s : Split (S P) a b) (nh : a < Z (base P)) : hmax P ≤ hmax (T P) + 1 := by
  have gP := gapOf_pos P
  have sv : (a+b+1)/2 = P + gapOf P := s.value
  have sa := s.valid
  rw [abs_lt] at sa
  have apos : 0 < a := by linarith
  have bpos : 0 < b := by linarith
  have ns : IsSucc (S P) := ⟨P, hP.1, rfl⟩
  have succ_a : IsSucc a := by
    by_contra h
    exact (s.value ▸ R2.limit_fuse_ns s.left apos h s.right s.valid) ns
  have succ_b : IsSucc b := by
    by_contra h
    exact (s.swap.value ▸ R2.limit_fuse_ns s.right bpos h s.left s.swap.valid) ns
  -- no fusible in [P, S P) other than the limit P, and the children are successors
  have below : ∀ c, IsFusible c → IsSucc c → c < P + gapOf P → c < P := by
    intro c hc sc lt
    by_contra! ge
    rcases ge.lt_or_eq with gt | e
    · exact (succ_eq hP.1).2 c hc ⟨gt, lt⟩
    · exact hP.2.2 (by rw [e]; exact sc)
  have alt : a < P + gapOf P := by linarith
  have blt : b < P + gapOf P := by linarith
  have zP : z P = Z (base P) := rfl
  have P218 : (21/8 : ℚ) ≤ P := by linarith
  rcases predChild' hP.1 s apos bpos with ⟨a₀, ha₀, _, da, hha⟩ | ⟨b₀, hb₀, _, db, hhb⟩
  · have bP := below b s.right succ_b blt
    have val : (a₀+b+1)/2 = P := by linarith
    have sp : Split P a₀ b := ⟨ha₀, s.right, by rw [abs_lt]; constructor <;> linarith, val⟩
    have nh' : a₀ < z P := by rw [zP]; linarith
    obtain ⟨hb1, hb2⟩ := nonHighBounds hP.1 ih P218 sp nh'
    omega
  · have aP := below a s.left succ_a alt
    have val : (a+b₀+1)/2 = P := by linarith
    have sp : Split P a b₀ := ⟨s.left, hb₀, by rw [abs_lt]; constructor <;> linarith, val⟩
    have nh' : a < z P := by rw [zP]; exact nh
    obtain ⟨hb1, hb2⟩ := nonHighBounds hP.1 ih P218 sp nh'
    omega

/-- `HeightBridge.tallest` (private there). -/
theorem tallest' {q : ℚ} (hq : IsFusible q) (q0 : 0 < q) :
    ∃ a b, Split q a b ∧ a ≤ b ∧ max (hmax a) (hmax b) + 1 = hmax q := by
  obtain ⟨a,b,i,j,ha,hb,hab,he,hk⟩ := fusH_inv (fusH_hmax hq) (ne_of_gt q0)
  have s : Split q a b := ⟨ha.isFusible,hb.isFusible,hab,he.symm⟩
  have lb := (Splits.fuse_lb s.left s.right s.valid he).2
  have h : max (hmax a) (hmax b) + 1 = hmax q := by
    have h₁ := le_hmax ha
    have h₂ := le_hmax hb
    omega
  rcases le_total a b with ab|ba
  · exact ⟨a,b,s,ab,h⟩
  · exact ⟨b,a,s.swap,ba,by simpa only [max_comm] using h⟩

/-! ## 3. The row classes and the named hypotheses -/

/-- The cell point `[y,K] = S(y) + 1 - 2^-(h(y)+K)`. -/
def cellPt (y : ℚ) (K : ℕ) : ℚ := S y + 1 - 1/2^(hmax y + K)

/-- A cell of the band below `C`: base `y` fusible with `C - 1 ≤ y < C`, index `K ≥ 1`. -/
def IsCell (C : ℕ) (x : ℚ) : Prop :=
  ∃ y K, IsFusible y ∧ (C : ℚ) - 1 ≤ y ∧ y < C ∧ 1 ≤ K ∧ x = cellPt y K

/-- The operand's canonical walk visits a cell before it drops below `C`. -/
def CellHit (C : ℕ) (F : ℚ) : Prop :=
  ∃ f : ℕ, (∀ i ≤ f, (C : ℚ) ≤ T^[i] F) ∧ IsCell C (T^[f] F)

/-- GATE/RUN form : `g = S L` with `C ≤ L`, and `F + 2^-(h(L)+1)` is the cell `[G,K]` (GATE)
or `[Z G, K]` (RUN), `G = C - 1`. -/
def GateRun (C : ℕ) (F g : ℚ) : Prop := ∃ L K, IsFusible L ∧ g = S L ∧ (C : ℚ) ≤ L ∧ 1 ≤ K ∧
  (F + 1/2^(hmax L + 1) = cellPt ((C : ℚ) - 1) K ∨ F + 1/2^(hmax L + 1) = cellPt (Z ((C : ℚ) - 1)) K)

/-- **Item 1 (small operand), weak price**: on every admitted row with `F < C`, the record or the
scalar price. -/
def Item1 : Prop := ∀ (C : ℕ) P v F g n, InputN C P v F g n → IH P → F < C →
  RecordAbove (ref P v n) F ∨ WeakRace C (ref P v n) F

/-- Item 3 asks for a strict race on GATE/RUN rows with F ≥ C. -/
def Item3 : Prop := ∀ (C : ℕ) P v F g n, InputN C P v F g n → IH P → (C : ℚ) ≤ F → GateRun C F g →
  StrictRace C (ref P v n) F

/-- **Item 2 (cell operand), weak price**: rows with `F ≥ C`, not GATE/RUN, whose operand visits a cell
before the drop. -/
def Item2 : Prop := ∀ (C : ℕ) P v F g n, InputN C P v F g n → IH P → (C : ℚ) ≤ F →
  ¬ GateRun C F g → CellHit C F → WeakRace C (ref P v n) F

/-- **Item 4 (other positive-time operands), weak price**: the remaining rows. -/
def Item4 : Prop := ∀ (C : ℕ) P v F g n, InputN C P v F g n → IH P → (C : ℚ) ≤ F →
  ¬ GateRun C F g → ¬ CellHit C F → WeakRace C (ref P v n) F

/-- **IntBase** in the S-form: at an integer base `M ≥ 2`, the first
successor of every limit in a window of `M` has a non-HIGH split, under smaller Good only.
Proved by `intBase_holds` in `IntBaseProof`. -/
def IntBase : Prop := ∀ (M : ℕ) (P : ℚ) (n : ℕ), 2 ≤ M → Limit P → InIv (M : ℚ) (S M) P n → IH P →
  ∃ a b, Split (S P) a b ∧ a < Z M

/-! ## The limit step and the top theorem -/

theorem good_limit (i1 : Item1) (i2 : Item2) (i3 : Item3) (i4 : Item4) (ib : IntBase)
    {P : ℚ} (hP : Limit P) (P3 : 3 ≤ P) (ih : IH P) : Good P := by
  have P1 : (1:ℚ) ≤ P := by linarith
  apply good_of_upper hP.1 P1 ih
  have iv0 := strip_spec P1
  obtain ⟨v, hvb⟩ : ∃ v, base P = v := ⟨_, rfl⟩
  obtain ⟨n, hnb⟩ : ∃ n, idx P = n := ⟨_, rfl⟩
  have iv : InIv v (S v) P n := by rw [← hvb, ← hnb]; exact iv0
  have hT : T P = ref P v n := T_eq iv
  have v2 : 2 ≤ v := Band.base_ge_two iv P3
  have vpos : 0 < v := by linarith
  by_cases hint : ∃ M : ℕ, v = M
  · obtain ⟨M, hM⟩ := hint
    subst hM
    have M2 : 2 ≤ M := by exact_mod_cast v2
    obtain ⟨a, b, s, nh⟩ := ib M P n M2 hP iv ih
    exact upper_of_nonHigh hP P3 ih s (by rw [hvb]; exact nh)
  have ivu : InIv v (S v) (S P) n := raised_iv hP.1 vpos iv
  have SPf : IsFusible (S P) := (succ_eq hP.1).1
  obtain ⟨a, b, s, ab, _⟩ := tallest' SPf (show (0:ℚ) < P + gapOf P by linarith [gapOf_pos P])
  by_cases nh : a < Z v
  · exact upper_of_nonHigh hP P3 ih s (by rw [hvb]; exact nh)
  have row : PairedHigh P v a b n := ⟨hP, ivu, s, ab, le_of_not_gt nh⟩
  have v2' : 2 < v := lt_of_le_of_ne v2 (fun e => hint ⟨2, by rw [← e]; norm_num⟩)
  -- the cut C = ⌊v⌋ + 1
  have cut : (((⌊v⌋₊ + 1 : ℕ) : ℚ)) - 1 < v ∧ v < ((⌊v⌋₊ + 1 : ℕ) : ℚ) := by
    push_cast
    refine ⟨?_, Nat.lt_floor_add_one v⟩
    have fl := Nat.floor_le vpos.le
    have ne : (⌊v⌋₊ : ℚ) ≠ v := fun e => hint ⟨⌊v⌋₊, e.symm⟩
    have := lt_of_le_of_ne fl ne
    linarith
  obtain ⟨F, g, input, tallF⟩ := normalizeN (C := ⌊v⌋₊ + 1) row v2' cut
  have pay : hmax F ≤ hmax (ref P v n) := by
    by_cases F3 : F < ((⌊v⌋₊ + 1 : ℕ) : ℚ)
    · rcases i1 _ P v F g n input ih F3 with rec | w
      · have := record_pays input ih rec; omega
      · exact weak_pays input ih w
    have FC := le_of_not_gt F3
    by_cases gr : GateRun (⌊v⌋₊ + 1) F g
    · exact weak_pays input ih (weak_of_strict (i3 _ P v F g n input ih FC gr))
    by_cases ch : CellHit (⌊v⌋₊ + 1) F
    · exact weak_pays input ih (i2 _ P v F g n input ih FC gr ch)
    · exact weak_pays input ih (i4 _ P v F g n input ih FC gr ch)
  rw [hT]
  omega

/-- **Good at every fusible**, from the three open items, GATE/RUN and IntBase. -/
theorem good_all (i1 : Item1) (i2 : Item2) (i3 : Item3) (i4 : Item4) (ib : IntBase) :
    ∀ s : {t : ℚ // IsFusible t}, Good s.val := by
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    have ih : IH s.val := fun t ht lt => rec ⟨t, ht⟩ lt
    by_cases s3 : s.val < 3
    · exact (Band.below3_inv s s3).1
    have h3 : 3 ≤ s.val := le_of_not_gt s3
    by_cases sc : IsSucc s.val
    · obtain ⟨p, hp, e⟩ := sc
      have e' : s.val = S p := e
      rw [e'] at ih h3 ⊢
      have q1 : (1:ℚ) ≤ S p := by linarith
      have vpos : 0 < base (S p) := by
        have := (base_spec q1).2.2 1 R2.one_fus (by linarith)
        linarith
      exact good_succ hp q1 vpos ih
    · exact good_limit i1 i2 i3 i4 ib ⟨s.property, by linarith, sc⟩ h3 ih

/-- Given Item1, Item2, Item3, Item4 and IntBase, the partner is fusible and
`h(q) = h(partner) + 1`. -/
theorem conj_7_1_everyband (i1 : Item1) (i2 : Item2) (i3 : Item3) (i4 : Item4) (ib : IntBase)
    {x y q : ℚ} {n : ℕ} (iv : InIv x y q n) (hq : IsFusible q) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  good_all i1 i2 i3 i4 ib ⟨q, hq⟩ x y n iv

/-- **The S-form** : if Good holds at every fusible, the first successor `S P` of a
limit `P` in window `n` of base `v` has the non-HIGH split `c ~ S(T P)`, `c = sj v (n+1) < Z v`. -/
theorem sform_of_good (good : ∀ q, IsFusible q → Good q) {P v : ℚ} {n : ℕ} (hP : Limit P) (P1 : 1 ≤ P)
    (iv : InIv v (S v) P n) : ∃ a b, Split (S P) a b ∧ a < Z v := by
  have gP := good P hP.1 _ _ _ iv
  rw [← T_eq iv] at gP
  have g2 := SE1.gap_two (y := P) (z := T P) gP.2.symm
  have ⟨_, eq0⟩ := Theorem6.window_fusion (v := v) (q := P) (n := n)
    (by simpa [Theorem6.edge, S, sub_self, add_sub_cancel_left] using iv.2.2.2.2.1)
    (by simpa [Theorem6.edge, S, sub_self, add_sub_cancel_left] using iv.2.2.2.2.2)
  have sum0 : (Splits.sj v (n + 1) + T P + 1)/2 = P := by rw [T_eq iv]; exact eq0
  have cf := (Splits.sj_fus iv.1 (n + 1)).1
  have cZ : Splits.sj v (n + 1) = Z v - 1/2^(hmax v + (n + 1)) := Splits.sj_c _ _
  have cpos : (0:ℚ) < 1/2^(hmax v + (n + 1)) := by positivity
  have zdef : Z v = v + 2 * gapOf v := rfl
  have vP : v + 1 ≤ P := Band.base_add_one_le iv
  have tg : 2 * gapOf v = 1/2^(hmax v) := Splits.two_gap _
  have le1 : (1:ℚ)/2^(hmax v) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have Yf : IsFusible (T P + gapOf (T P)) := (succ_eq gP.1).1
  have YP : T P + gapOf (T P) ≤ P := by
    by_contra! h
    exact (succ_eq gP.1).2 P hP.1 ⟨T_lt P1, h⟩
  have gPp := gapOf_pos P
  have val : (Splits.sj v (n + 1) + (T P + gapOf (T P)) + 1)/2 = P + gapOf P := by
    linarith
  refine ⟨_, _, ⟨cf, Yf, ?_, val⟩, by linarith⟩
  rw [abs_lt]; constructor <;> linarith

/-! ## No vacuity: 7.1 implies the hypothesis package (all but the strict GATE/RUN form) -/

/-- Under Good everywhere every canonical walk drops below any cut `C ≥ 1` (heights fall by one). -/
theorem drop_exists (good : ∀ q, IsFusible q → Good q) {C : ℚ} (C1 : 1 ≤ C) :
    ∀ k x, IsFusible x → hmax x = k → ∃ d z, DropC C x d z := by
  intro k
  induction k with
  | zero =>
    intro x hx hk
    by_cases xc : x < C
    · exact ⟨0, x, .here xc⟩
    · have gx := good x hx _ _ _ (strip_spec (C1.trans (le_of_not_gt xc)))
      change IsFusible (T x) ∧ hmax x = hmax (T x) + 1 at gx
      have e := gx.2
      omega
  | succ k ih =>
    intro x hx hk
    by_cases xc : x < C
    · exact ⟨0, x, .here xc⟩
    · have gx := good x hx _ _ _ (strip_spec (C1.trans (le_of_not_gt xc)))
      change IsFusible (T x) ∧ hmax x = hmax (T x) + 1 at gx
      have e := gx.2
      obtain ⟨d, z, p⟩ := ih (T x) gx.1 (by omega)
      exact ⟨d + 1, z, .step (le_of_not_gt xc) p⟩

/-- Good everywhere gives the weak price on every admitted row (the reverse implication). -/
theorem weak_of_good (good : ∀ q, IsFusible q → Good q) {C : ℕ} {P v F g : ℚ} {n}
    (h : InputN C P v F g n) : WeakRace C (ref P v n) F := by
  have C1 : (1:ℚ) ≤ C := by linarith [h.cut.2, h.band]
  have ih : IH P := fun t ht _ => good t ht
  have hr : IsFusible (ref P v n) := membership h.lim.1 h.iv ih
  obtain ⟨dr, zr, pr⟩ := drop_exists good C1 _ _ hr rfl
  obtain ⟨dF, zF, pF⟩ := drop_exists good C1 _ _ h.split.left rfl
  have ⟨_, _, _, _, rp⟩ := descent_value h.iv
  have fP : F < P := by
    have h1 := h.split.value; have h2 := h.split.valid; rw [abs_lt] at h2; linarith
  obtain ⟨_, er⟩ := priceC C1 pr ih hr rp
  obtain ⟨_, eF⟩ := priceC C1 pF ih h.split.left fP
  have gP : IsFusible (ref P v n) ∧ hmax P = hmax (ref P v n) + 1 := good P h.lim.1 v (S v) n h.iv
  have lb := (Splits.fuse_lb h.split.left h.split.right h.split.valid h.split.value.symm).2.1
  have gP2 := gP.2
  exact ⟨dr, zr, dF, zF, pr, pF, by omega⟩

/-- Good at every fusible point implies Item1, Item2, Item4 and IntBase. -/
theorem items_of_good (good : ∀ q, IsFusible q → Good q) : Item1 ∧ Item2 ∧ Item4 ∧ IntBase := by
  refine ⟨fun C P v F g n h _ _ => Or.inr (weak_of_good good h),
    fun C P v F g n h _ _ _ _ => weak_of_good good h,
    fun C P v F g n h _ _ _ _ => weak_of_good good h, ?_⟩
  intro M P n M2 hP iv _
  have P1 : (1:ℚ) ≤ P := by
    have := Band.base_add_one_le iv
    have : (2:ℚ) ≤ M := by exact_mod_cast M2
    linarith
  exact sform_of_good good hP P1 iv

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.priceC
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.weak_pays
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.normalizeN
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_succ
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.upper_of_nonHigh
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_limit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_all
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.conj_7_1_everyband
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.sform_of_good
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.items_of_good
