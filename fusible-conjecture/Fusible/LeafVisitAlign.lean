-- `LeafVisitAlign`: the visit precision K on virtual frames, γ's alignment
-- and the larger-core halving without CellsAgree.
module

public import Fusible.LeafRunArith

@[expose] public section

/-! **Visit precision and alignment on the run walk.**

`LeafEntryWitness` left two items open in the run walk:

* **(a) γ's alignment**. The first unjustified step was "γ aligns by the visit bound
  K − s₀ ≥ h(γ)+2", because no frame carried the visit precision K. Here K is
  carried: `KFrame` is a virtual frame with a precision `K ≥ h(Y)+1`, and `seg_raise` shows that
  every precision tracked into a frame can be taken that large (a cell over Y has precision
  `h(Y)+1+n`). From (10), `visit_bound` gives `K − s ≥ h(b)+2` and `K ≥ h(a)+2`.
  `gamma_aligned` puts the smaller core on grid K − s − 2. `smaller_align`/`larger_align` show
  that each one-bit shift of a core toward its target is within the precision, by the visit bound
  or by the clock ("M ≥ m_A, M − s₀ ≥ m_B suffice"). The successor case above v
  ("γ aligns by (10)") is `gamma_grid_of_proj`/`succ_aligned`.
* **(b) CellsAgree** (`LeafRunArith`'s flag on). The argument splits a move of the larger
  core into "changed witness" (case 1: then `N(b,a') ≤ a`) and "otherwise". In the "otherwise" case the witness N is unchanged, and `Y = (a+N)/2` halves the
  shift exactly (`sameWitness_Y`), with no cell condition. `larger_witness_split` proves the
  dichotomy. `sameWitness_of_cells` shows that `LeafRunArith`'s CellsAgree at a fixed lag implies the
  witness form, so that form is the weaker hypothesis.

`AWalk` is `LeafRunArith`'s `ShiftWalk` with the precision conjunct `c ≤ p` replaced by the alignment
data, and the larger shift's CellsAgree replaced by an unchanged witness. `awalk_run` compiles it into
`LeafRunWalk`'s `RunWalk` at the raised precision. `AlignReach`/`AlignRows` are the consumers' inputs
rebuilt on it, and they give MovedReach, MovedBounds, MovedRows, HeadWalk and Integration.Walk.
`alignReach_of_shift`/`alignRows_of_shift` show they ask no more than ShiftReach/ShiftRows. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon StrictCharts
open Theorem6 (bit bit_pos)
open ColumnWalkCore CWStart Leaf_initialwalk Leaf_headwalk Leaf_movedwalk Leaf_movedrows
open Leaf_twoarmwalk (Chain)
open Leaf_runwalk Leaf_runarith
noncomputable section

/-! ## 1. The visit precision K on a virtual frame -/

/-- (10)'s first height bound, read at the frame: `h(a)+1 ≤ h(Y)`. -/
theorem frame_hA (f : VFrame) : hmax f.a + 1 ≤ hmax f.Y := f.proj.2.2.2.2.2.2.1

/-- (10)'s second height bound, read at the frame: `s+1+max(h(T^s a), h(b)) ≤ h(Y)`. -/
theorem frame_hB (f : VFrame) :
    f.s + 1 + max (hmax (T^[f.s] f.a)) (hmax f.b.val) ≤ hmax f.Y := f.proj.2.2.2.2.2.2.2

/-- **A virtual frame visited at precision K.** The cell over Y read at index n has precision
`h(Y)+1+n`, so every actual visit precision satisfies `visit`. -/
structure KFrame where
  f : VFrame
  K : ℕ
  visit : hmax f.Y + 1 ≤ K

/-- **The visit bound** (from (10)): at any precision `K ≥ h(Y)+1`,
`K − s ≥ h(b)+2`, `K − s ≥ h(T^s a)+2` and `K ≥ h(a)+2`. -/
theorem visit_bound {f : VFrame} {K : ℕ} (hK : hmax f.Y + 1 ≤ K) :
    f.s + hmax f.b.val + 2 ≤ K ∧ f.s + hmax (T^[f.s] f.a) + 2 ≤ K ∧ hmax f.a + 2 ≤ K := by
  have h1 := frame_hA f
  have h2 := frame_hB f
  have m1 := le_max_left (hmax (T^[f.s] f.a)) (hmax f.b.val)
  have m2 := le_max_right (hmax (T^[f.s] f.a)) (hmax f.b.val)
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem KFrame.bound (kf : KFrame) :
    kf.f.s + hmax kf.f.b.val + 2 ≤ kf.K ∧ hmax kf.f.a + 2 ≤ kf.K :=
  ⟨(visit_bound kf.visit).1, (visit_bound kf.visit).2.2⟩

/-- **γ aligns by the visit bound**: at a visit of precision K the smaller core
lies on grid `K − s − 2`, so its share `b/2^(s+1)` of Y in (10) lies on grid K − 1. -/
theorem gamma_aligned {f : VFrame} {K : ℕ} (hK : hmax f.Y + 1 ≤ K) :
    EnxLimit.Grid f.b.val (K - f.s - 2) :=
  Splits.gridF f.b.2.1 (by have := (visit_bound hK).1; omega)

theorem KFrame.aligned (kf : KFrame) : EnxLimit.Grid kf.f.b.val (kf.K - kf.f.s - 2) :=
  gamma_aligned kf.visit

/-- **Tracked precision can be raised to the visit bound.** A segment's target precision is a lower
bound on the precision `h(z)+1+n'` of the cell it reaches, so it may be raised to `h(z)+1`. -/
theorem seg_raise {y z : ℚ} {p q d : ℕ} (h : Seg y p z q d) : Seg y p z (max q (hmax z + 1)) d := by
  intro n hn
  obtain ⟨d', n', t, dd, qq⟩ := h n hn
  exact ⟨d', n', t, dd, max_le qq (by omega)⟩

/-- The same at the start: requiring precision `max p (h(y)+1)` at y asks nothing more than p. -/
theorem seg_start_raise {y z : ℚ} {p q d : ℕ} (h : Seg y (max p (hmax y + 1)) z q d) :
    Seg y p z q d := by
  intro n hn
  exact h n (max_le hn (by omega))

/-- **Carrying K.** Every walk segment into a frame ends at a `KFrame` with `K` at least the tracked
precision. -/
theorem kframe_of_seg {y : ℚ} {f : VFrame} {p q d : ℕ} (h : Seg y p f.Y q d) :
    ∃ kf : KFrame, kf.f = f ∧ q ≤ kf.K ∧ Seg y p f.Y kf.K d :=
  ⟨⟨f, max q (hmax f.Y + 1), le_max_right _ _⟩, rfl, le_max_left _ _, seg_raise h⟩

/-! ## 2. Alignment of the one-bit core shifts -/

/-- A number with no binary digit coarser than e, lying on grid j, has `e ≤ j`. -/
theorem depth_le {x : ℚ} {e j : ℕ} (dep : ∀ i < e, ¬ EnxLimit.Grid x i)
    (g : EnxLimit.Grid x j) : e ≤ j := by
  by_contra h
  exact dep j (by omega) g

/-- **Depth split.** Each binary digit `b_e` of `g − b` (with g fusible and b on grid m) is at a
position `e ≤ max(h(g), m)`. -/
theorem depth_split {g b : ℚ} (fg : IsFusible g) {e m : ℕ} (gb : EnxLimit.Grid b m)
    (dep : ∀ i < e, ¬ EnxLimit.Grid (g - b) i) : e ≤ hmax g ∨ e ≤ m := by
  rcases le_total (hmax g) m with h | h
  · exact Or.inr (depth_le dep (gSub (Splits.gridF fg h) gb))
  · exact Or.inl (depth_le dep (gSub (Splits.gridF fg le_rfl) (gUp gb h)))

/-- **Lowering the smaller core is aligned** ("M − s₀ ≥ m_B suffice … smaller stages
have depth below their clock, and γ aligns by the visit bound"). If the target β lies on grid
`L − s − 1` (its depth is below its clock `m_B ≤ L − s`), then each digit `b_e` of the current
core minus β is reachable by the visit bound (`e ≤ h(γ')+1`) or by the clock (`e+s+1 ≤ L`). -/
theorem smaller_align {f : VFrame} {β : ℚ} {e s L : ℕ} (sL : s + 1 ≤ L)
    (gβ : EnxLimit.Grid β (L - s - 1)) (dep : ∀ i < e, ¬ EnxLimit.Grid (f.b.val - β) i) :
    e ≤ hmax f.b.val + 1 ∨ e + s + 1 ≤ L := by
  rcases depth_split f.b.2.1 gβ dep with h | h <;> omega

/-- **Lowering the larger core is aligned** ("M ≥ m_A suffices"): with the target core on
grid `L − 1`, each digit of the current larger core minus the target is reachable by the visit
bound (`e ≤ h(α')+1`) or by the clock (`e+1 ≤ L`). -/
theorem larger_align {a a0 : ℚ} (fa : IsFusible a) {e L : ℕ} (L1 : 1 ≤ L)
    (g0 : EnxLimit.Grid a0 (L - 1)) (dep : ∀ i < e, ¬ EnxLimit.Grid (a - a0) i) :
    e ≤ hmax a + 1 ∨ e + 1 ≤ L := by
  rcases depth_split fa g0 dep with h | h <;> omega

theorem grid_one (j : ℕ) : EnxLimit.Grid (1 : ℚ) j :=
  ⟨2 ^ j, by push_cast; rw [div_self (by positivity)]⟩

theorem grid_scale {u : ℚ} {k s : ℕ} (sk : s ≤ k) (h : EnxLimit.Grid u k) :
    EnxLimit.Grid (2 ^ s * u) (k - s) := by
  obtain ⟨U, rfl⟩ := h
  refine ⟨U, ?_⟩
  have e : (2 : ℚ) ^ k = 2 ^ s * 2 ^ (k - s) := by rw [← pow_add]; congr 1; omega
  rw [e]
  field_simp

/-- **γ aligns by (10)**. With both arguments of the projection on grid k and the
lag image `T^s a` on grid `k − s`, the smaller core is on grid `k − s`:
`b = T^s a − 1 + 2^s (N − a)`. -/
theorem gamma_grid_of_proj {b : OmegaBase} {a N : ℚ} {s k : ℕ}
    (pr : S3Project.Projection b a s N) (sk : s ≤ k) (ga : EnxLimit.Grid a k)
    (gN : EnxLimit.Grid N k) (gx : EnxLimit.Grid (T^[s] a) (k - s)) :
    EnxLimit.Grid b.val (k - s) := by
  have hN : N - a = (b.val + 1 - T^[s] a) / 2 ^ s := pr.2.2.2.2.1
  have h2 : (2 : ℚ) ^ s * (N - a) = b.val + 1 - T^[s] a := by
    rw [hN]; field_simp
  have e : b.val = T^[s] a - 1 + 2 ^ s * (N - a) := by linarith
  rw [e]
  exact gAdd (gSub gx (grid_one _)) (grid_scale sk (gSub gN ga))

/-- **The successor case above v**. If Y_* is a successor, the argument has the descent
of α strict with successor image on `G_{k−s₀}` (the argument `gx`). Then each digit `b_e` of
`γ − β` (β on grid `k − s₀`) moves Y by `b_{e+s₀+1}` with `e + s₀ + 1 ≤ k + 1`. -/
theorem succ_aligned {b : OmegaBase} {a N β : ℚ} {s k e : ℕ}
    (pr : S3Project.Projection b a s N) (sk : s ≤ k) (ga : EnxLimit.Grid a k)
    (gN : EnxLimit.Grid N k) (gx : EnxLimit.Grid (T^[s] a) (k - s))
    (gβ : EnxLimit.Grid β (k - s)) (dep : ∀ i < e, ¬ EnxLimit.Grid (b.val - β) i) :
    e + s + 1 ≤ k + 1 := by
  have := depth_le dep (gSub (gamma_grid_of_proj pr sk ga gN gx) gβ)
  omega

/-! ## 3. The larger shift without CellsAgree -/

/-- **The case split for a move of the larger core** (against). Lowering
a to `a' ≤ a` at the same smaller core either keeps the first witness (`N' = N`) or gives a changed
witness with `N(b,a') ≤ a` (case 1). -/
theorem larger_witness_split {b : OmegaBase} {a a' N N' : ℚ} (aa : a' ≤ a)
    (h : S3Project.First b a N) (h' : S3Project.First b a' N') : N' = N ∨ N' ≤ a := by
  obtain ⟨aN, wN, minN⟩ := h
  obtain ⟨-, wN', minN'⟩ := h'
  have hle : N' ≤ N := minN' N (by linarith) wN
  by_cases hc : N' ≤ a
  · exact Or.inr hc
  · exact Or.inl (le_antisymm hle (minN N' (not_le.mp hc) wN'))

/-- **With the witness unchanged, a larger shift is halved in Y**, exactly, from
`Y = (a+N)/2`, with no cell condition. -/
theorem sameWitness_Y {f g : VFrame} (hN : f.N = g.N) : f.Y - g.Y = (f.a - g.a) / 2 := by
  unfold VFrame.Y
  rw [hN]
  ring

/-- **CellsAgree is the stronger hypothesis.** `LeafRunArith`'s `CellsAgree` at a fixed lag and the same
smaller core forces the witness to be unchanged, by (10). -/
theorem sameWitness_of_cells {f g : VFrame} (hb : f.b = g.b) (hs : f.s = g.s)
    (ca : CellsAgree g.s f.a g.a) : f.N = g.N := by
  have hf : f.N - f.a = (f.b.val + 1 - T^[f.s] f.a) / 2 ^ f.s := f.proj.2.2.2.2.1
  have hg : g.N - g.a = (g.b.val + 1 - T^[g.s] g.a) / 2 ^ g.s := g.proj.2.2.2.2.1
  have hx := iter_affine ca
  rw [hb, hs] at hf
  have hT : T^[g.s] f.a = T^[g.s] g.a + 2 ^ g.s * (f.a - g.a) := by linarith
  rw [hT] at hf
  have e : (g.b.val + 1 - (T^[g.s] g.a + 2 ^ g.s * (f.a - g.a))) / 2 ^ g.s =
      (g.b.val + 1 - T^[g.s] g.a) / 2 ^ g.s - (f.a - g.a) := by
    field_simp
    ring
  linarith

/-! ## 4. The aligned walk -/

/-- The Y-level side conditions of a one-bit removal other than the precision bound:
`LeafRunArith`'s `ShiftOK` without `c ≤ p`. -/
def ShiftRest (f g : VFrame) (c : ℕ) : Prop :=
  EnxLimit.Grid f.Y c ∧ (IsSucc f.Y → ∀ j < c, ¬ EnxLimit.Grid f.Y j) ∧ c ≤ hmax g.Y + 1

/-- **The aligned run walk**. This is `LeafRunArith`'s `ShiftWalk` with two
changes. Each step's precision bound `c ≤ p` is replaced by its alignment: the visit bound, the clock
L, or the old bound. A larger shift keeps the witness N instead of asking CellsAgree. The precision
index evolves exactly as in `ShiftWalk`. -/
inductive AWalk (L : ℕ) : VFrame → ℕ → VFrame → ℕ → ℕ → Prop
  | nil (f : VFrame) (p : ℕ) : AWalk L f p f p 0
  | larger {f g h : VFrame} {p r d e : ℕ} (hb : f.b = g.b) (hN : f.N = g.N)
      (ha : f.a - g.a = bit e) (al : e ≤ hmax f.a + 1 ∨ e + 1 ≤ L ∨ e + 1 ≤ p)
      (rest : ShiftRest f g (e + 1))
      (tail : AWalk L g (hmax g.Y + 1 + (p - (e + 1))) h r d) : AWalk L f p h r (d + 1)
  | smaller {f g h : VFrame} {p r d e : ℕ} (ha : f.a = g.a) (hs : f.s = g.s)
      (hb : f.b.val - g.b.val = bit e)
      (al : e ≤ hmax f.b.val + 1 ∨ e + g.s + 1 ≤ L ∨ e + g.s + 1 ≤ p)
      (rest : ShiftRest f g (e + g.s + 1))
      (tail : AWalk L g (hmax g.Y + 1 + (p - (e + g.s + 1))) h r d) : AWalk L f p h r (d + 1)

/-- **The aligned walk is a run walk** at any precision `p' ≥ p` that meets the visit bound and the
clock. Every precision bound is discharged by alignment. -/
theorem awalk_run {L : ℕ} {f g : VFrame} {p q d : ℕ} (w : AWalk L f p g q d) :
    ∀ p', p ≤ p' → L ≤ p' → hmax f.Y + 1 ≤ p' → ∃ q', q ≤ q' ∧ RunWalk f p' g q' d := by
  induction w with
  | nil f p => intro p' hp _ _; exact ⟨p', hp, .nil f p'⟩
  | @larger f g h p r d e hb hN ha al rest tail ih =>
    intro p' hp hL hK
    obtain ⟨-, -, v3⟩ := visit_bound hK
    have cp : e + 1 ≤ p' := by rcases al with h1 | h1 | h1 <;> omega
    have hY : f.Y - g.Y = bit (e + 1) := by rw [sameWitness_Y hN, ha, Theorem6.bit_succ]
    obtain ⟨gr, ch, gain⟩ := rest
    have rm := removal_bit hY ⟨gr, cp, ch, gain⟩
    obtain ⟨q', qq, tw⟩ := ih (hmax g.Y + 1 + (p' - (e + 1))) (by omega) (by omega) (by omega)
    exact ⟨q', qq, .step rm tw⟩
  | @smaller f g h p r d e ha hs hb al rest tail ih =>
    intro p' hp hL hK
    obtain ⟨v1, -, -⟩ := visit_bound hK
    have cp : e + g.s + 1 ≤ p' := by rcases al with h1 | h1 | h1 <;> omega
    have hY : f.Y - g.Y = bit (e + g.s + 1) := coreShift_Y (CoreShift.smaller ha hs hb)
    obtain ⟨gr, ch, gain⟩ := rest
    have rm := removal_bit hY ⟨gr, cp, ch, gain⟩
    obtain ⟨q', qq, tw⟩ :=
      ih (hmax g.Y + 1 + (p' - (e + g.s + 1))) (by omega) (by omega) (by omega)
    exact ⟨q', qq, .step rm tw⟩

/-- **The aligned walk is a walk segment** from its tracked start precision (raised internally to
the visit bound, `seg_start_raise`). -/
theorem awalk_seg {L : ℕ} {f g : VFrame} {p q d : ℕ} (w : AWalk L f p g q d) (hL : L ≤ p) :
    ∃ q', q ≤ q' ∧ Seg f.Y p g.Y q' d := by
  obtain ⟨q', qq, rw⟩ := awalk_run w (max p (hmax f.Y + 1)) (le_max_left _ _)
    (hL.trans (le_max_left _ _)) (le_max_right _ _)
  exact ⟨q', qq, seg_start_raise (runWalk_seg rw).1⟩

/-- **ShiftWalk is an aligned walk** (for any clock). Its precision bound is the third alignment
alternative, and its CellsAgree gives the unchanged witness. -/
theorem shiftWalk_awalk {f g : VFrame} {p q d : ℕ} (w : ShiftWalk f p g q d) (L : ℕ) :
    AWalk L f p g q d := by
  induction w with
  | nil f p => exact .nil f p
  | step sh ok _ ih =>
    obtain ⟨gr, cp, ch, gain⟩ := ok
    cases sh with
    | larger hb hs ca ha =>
      exact .larger hb (sameWitness_of_cells hb hs ca) ha (Or.inr (Or.inr cp)) ⟨gr, ch, gain⟩ ih
    | smaller ha hs hb =>
      exact .smaller ha hs hb (Or.inr (Or.inr cp)) ⟨gr, ch, gain⟩ ih

/-! ## 5. The visit and the rebuilt consumers -/

/-- Grid visit from the head cell to the entry x, then any segment to the frame: a visit at
precision at least the segment's target (`LeafRunWalk`'s `run_visit` for a segment). -/
theorem seg_visit {P v X V : ℚ} {H k : ℕ} (fv : IsFusible v) (fr : Frame P v X V H k) (n : ℕ)
    {x : ℚ} {g q dd0 : ℕ} (fx : IsFusible x) (x1 : 1 ≤ x) (xv : x ≤ v)
    (gx : EnxLimit.Grid x g) (gM : g ≤ M v n) (sg : Seg x (M v n) fr.Y q dd0) :
    ∃ K dd : ℕ, Visit v (cellR v n) fr.Y K (dd : ℤ) ∧ q ≤ K ∧ dd0 ≤ dd := by
  obtain ⟨d1, m, t1, hm⟩ := entry_visit fv fx x1 xv n gx gM
  obtain ⟨d2, n2, t2, dd2, q2⟩ := sg m hm
  exact ⟨hmax fr.Y + 1 + n2, d1 + d2,
    ⟨cellR v n, 0, d1 + d2, 0, n2, .nil _, t1.append t2, rfl, by simp, Or.inl rfl⟩,
    q2, by omega⟩

/-- **The visit along the aligned walk**. -/
theorem align_visit {P v X V : ℚ} {H k : ℕ} (fv : IsFusible v) (fr : Frame P v X V H k) (n : ℕ)
    {x : ℚ} {g : ℕ} {f : VFrame} {p0 d0 L q d : ℕ} (fx : IsFusible x) (x1 : 1 ≤ x) (xv : x ≤ v)
    (gx : EnxLimit.Grid x g) (gM : g ≤ M v n) (ch : Chain x (M v n) f.Y p0 d0) (Lp : L ≤ p0)
    (w : AWalk L f p0 (toV fr) q d) :
    ∃ K dd : ℕ, Visit v (cellR v n) fr.Y K (dd : ℤ) ∧ q ≤ K ∧ d0 + d ≤ dd := by
  obtain ⟨q', qq, sg⟩ := awalk_seg w Lp
  have s2 : Seg x (M v n) fr.Y q (d0 + d) :=
    ((seg_of_chain ch).trans sg).weaken le_rfl qq le_rfl
  exact seg_visit fv fr n fx x1 xv gx gM s2

/-- **Named input `AlignReach`**. `ShiftReach` with the run walk an `AWalk` at a
clock `L ≤ p₀`: every precision bound is discharged by alignment, and no larger shift asks
CellsAgree. -/
def AlignReach : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
  ∃ (x : ℚ) (g : ℕ) (f : VFrame) (p0 d0 L q d : ℕ),
    IsFusible x ∧ 1 ≤ x ∧ x ≤ v ∧ EnxLimit.Grid x g ∧ g ≤ M v n ∧
    Chain x (M v n) f.Y p0 d0 ∧ L ≤ p0 ∧ AWalk L f p0 (toV fr) q d

/-- **Named input `AlignRows`**: `AlignReach` with the rows at the tracked precision
and step count, as in `ShiftRows`. -/
def AlignRows : Prop :=
  ∀ {P v X V r : ℚ} {n D l H : ℕ}, Integration.Local P v X V r n D l H →
  ∀ {k : ℕ}, k = k0 v n D → ∀ (fr : Frame P v X V H k) (e : ℤ),
    (e : ℚ) = carry v X V r n H k → fr.Y ≠ v →
  ∃ (x : ℚ) (g : ℕ) (f : VFrame) (p0 d0 L q d : ℕ),
    IsFusible x ∧ 1 ≤ x ∧ x ≤ v ∧ EnxLimit.Grid x g ∧ g ≤ M v n ∧
    Chain x (M v n) f.Y p0 d0 ∧ L ≤ p0 ∧ AWalk L f p0 (toV fr) q d ∧
    Rows fr n D e q ((d0 + d : ℕ) : ℤ)

theorem alignReach_of_rows (h : AlignRows) : AlignReach := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨x, g, f, p0, d0, L, q, d, fx, x1, xv, gx, gM, ch, Lp, w, -⟩ := h data hk fr e he hY
  exact ⟨x, g, f, p0, d0, L, q, d, fx, x1, xv, gx, gM, ch, Lp, w⟩

/-- `AlignReach` asks no more than `LeafRunArith`'s `ShiftReach`. -/
theorem alignReach_of_shift (h : ShiftReach) : AlignReach := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨x, g, f, p0, d0, q, d, fx, x1, xv, gx, gM, ch, w⟩ := h data hk fr e he hY
  exact ⟨x, g, f, p0, d0, 0, q, d, fx, x1, xv, gx, gM, ch, Nat.zero_le _, shiftWalk_awalk w 0⟩

/-- `AlignRows` asks no more than `LeafRunArith`'s `ShiftRows`. -/
theorem alignRows_of_shift (h : ShiftRows) : AlignRows := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨x, g, f, p0, d0, q, d, fx, x1, xv, gx, gM, ch, w, rows⟩ := h data hk fr e he hY
  exact ⟨x, g, f, p0, d0, 0, q, d, fx, x1, xv, gx, gM, ch, Nat.zero_le _, shiftWalk_awalk w 0,
    rows⟩

/-- **MovedReach from the aligned walk**. -/
theorem movedReach_of_align (h : AlignReach) : MovedReach := by
  intro P v X V r n D l H data k hk fr e he hY
  obtain ⟨x, g, f, p0, d0, L, q, d, fx, x1, xv, gx, gM, ch, Lp, w⟩ := h data hk fr e he hY
  obtain ⟨K, dd, w, -, -⟩ := align_visit data.fv fr n fx x1 xv gx gM ch Lp w
  exact ⟨K, dd, w⟩

/-- **MovedBounds from the aligned walk**, by determinism of the visit. -/
theorem movedBounds_of_align (h : AlignRows) : MovedBounds := by
  intro P v X V r n D l H data k hk fr e he hY K dd w
  obtain ⟨x, g, f, p0, d0, L, q, d, fx, x1, xv, gx, gM, ch, Lp, aw, rows⟩ :=
    h data hk fr e he hY
  obtain ⟨K', dd', w', qK, ddd⟩ := align_visit data.fv fr n fx x1 xv gx gM ch Lp aw
  obtain ⟨hK, hd⟩ := CWSingle.visit_det (fusY fr) w w' (by positivity) (by positivity)
  have hd' : dd = dd' := by exact_mod_cast hd
  subst hK hd'
  exact (rows_state fr w e).mp (rows.mono qK (by exact_mod_cast ddd))

/-- **MovedRows from the aligned walk**. -/
theorem movedRows_of_align (h : AlignRows) : MovedRows :=
  movedRows_of_parts (movedReach_of_align (alignReach_of_rows h)) (movedBounds_of_align h)

/-- **Plug-in:** HeadWalk from HeadRow and the aligned walk. -/
theorem headWalk_of_align (hr : HeadRow) (h : AlignRows) : HeadWalk :=
  headWalk_split hr (movedReach_of_align (alignReach_of_rows h)) (movedBounds_of_align h)

/-- **Plug-in:** `ColumnWalk2`'s walk with the moved rows from the aligned walk. -/
theorem walk_of_align (hr : HeadRow) (h : AlignRows) (succ : CWSingle.SuccStage)
    (lim : CWSingle.LimitMove) (one : CWDouble.OneMove) (joint : CWDouble.JointMove)
    (hl : ColumnWalk2.HeadLimit) (hd : CWCarryTop.HeadDouble) (atL : ColumnWalk2.HeadAtL) :
    Integration.Walk :=
  walk_split hr (movedReach_of_align (alignReach_of_rows h)) (movedBounds_of_align h)
    succ lim one joint hl hd atL

end

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.frame_hA
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.frame_hB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.visit_bound
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.KFrame.bound
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.gamma_aligned
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.KFrame.aligned
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.seg_raise
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.seg_start_raise
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.kframe_of_seg
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.depth_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.depth_split
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.smaller_align
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.larger_align
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.grid_one
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.grid_scale
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.gamma_grid_of_proj
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.succ_aligned
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.larger_witness_split
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.sameWitness_Y
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.sameWitness_of_cells
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.awalk_run
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.awalk_seg
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.shiftWalk_awalk
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.seg_visit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.align_visit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.alignReach_of_rows
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.alignReach_of_shift
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.alignRows_of_shift
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.movedReach_of_align
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.movedBounds_of_align
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.movedRows_of_align
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.headWalk_of_align
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign.walk_of_align

end FusibleNumber.TheoremC.HeightBridge.EB.Leaf_visitalign
