module

public import Fusible.ParentGrid
public import Fusible.RankThreeUpper

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

abbrev endpoint : ℚ := 3073/1024
abbrev cutoff : ℚ := 1025/512

private theorem endpoint_sum {F G : ℚ} (s : Split endpoint F G) : F+G = 2561/512 := by
  linarith [s.value]

private theorem endpoint_base : base endpoint = 2049/1024 := by
  apply Theorem6.base_unique (base_spec (by norm_num [endpoint]))
  refine ⟨frontier_window.1, by norm_num [endpoint], ?_⟩
  intro w _ le
  change w ≤ (3073/1024:ℚ)-1 at le
  linarith

private theorem endpoint_cutoff : z endpoint = cutoff := by
  unfold z
  rw [endpoint_base, ← Theorem6.LemmaT.S_two]
  have height : hmax (S 2) = hmax (2:ℚ)+1 := hmax_succ Band.two_limit'.1
  rw [Theorem6.LemmaT.hmax_two] at height
  unfold gapOf
  rw [height, Theorem6.LemmaT.S_two]
  norm_num [cutoff]

private theorem endpoint_ih : IH endpoint := fun t ft lt => good_first_band ⟨t, ft⟩ lt

/-- The non-HIGH estimate applies to every split at the endpoint. -/
theorem endpoint_split_below {F G : ℚ} (s : Split endpoint F G) (low : F < cutoff) :
    max (hmax F) (hmax G) ≤ hmax reference := by
  have e : T endpoint = reference := (T_eq frontier_window).trans frontier_reference
  have price := nonHighBounds frontier_occ endpoint_ih (by norm_num [endpoint])
    s (endpoint_cutoff.symm ▸ low)
  rw [e] at price
  exact max_le price.1 price.2

private theorem endpoint_grid_sum {F G : ℚ} (s : Split endpoint F G) :
    EnxLimit.Grid (F+G) 11 := by
  rw [endpoint_sum s]
  exact ⟨10244, by norm_num⟩

private theorem endpoint_grid_height {F G : ℚ} (s : Split endpoint F G)
    (gG : EnxLimit.Grid G 11) (lo : cutoff ≤ F) (hi : F ≤ 3) (loG : cutoff ≤ G) :
    hmax F+1 ≤ hmax reference := by
  have gg : EnxLimit.Grid (G-1/1024) 11 := gSub gG ⟨2, by norm_num⟩
  change (1025/512:ℚ) ≤ F at lo
  change (1025/512:ℚ) ≤ G at loG
  have gf := coarse_above_two_succ (a := G-1/1024) (by linarith [loG])
    gg
  have leg : |F-(G-1/1024)|<1 := by
    rw [abs_lt]; constructor <;> linarith [endpoint_sum s]
  exact (Splits.fuse_lb s.left gf leg (by linarith [endpoint_sum s])).2.1

/-- A coarse operand fixes the other operand on the same grid. Inside the
HIGH range each operand can be retained in a split of the smaller reference. -/
theorem endpoint_split_grid {F G : ℚ} (s : Split endpoint F G) (gF : EnxLimit.Grid F 11) :
    max (hmax F) (hmax G) ≤ hmax reference := by
  by_cases f : F < cutoff
  · exact endpoint_split_below s f
  by_cases g : G < cutoff
  · simpa only [max_comm] using endpoint_split_below s.swap g
  have gG : EnxLimit.Grid G 11 := by
    convert gSub (endpoint_grid_sum s) gF using 1
    ring
  change ¬ F < (1025/512:ℚ) at f
  change ¬ G < (1025/512:ℚ) at g
  have hF := endpoint_grid_height s gG (le_of_not_gt f) (by linarith [endpoint_sum s]) (le_of_not_gt g)
  have hG := endpoint_grid_height s.swap gF (le_of_not_gt g) (by linarith [endpoint_sum s]) (le_of_not_gt f)
  omega

private theorem endpoint_ceil {F : ℚ} (ng : ¬ EnxLimit.Grid F 11) :
    ∃ A : ℚ, EnxLimit.Grid A 11 ∧ A-bit 11 < F ∧ F < A := by
  let A : ℚ := (⌈F*(2:ℚ)^11⌉:ℤ)/2^11
  have gA : EnxLimit.Grid A 11 := ⟨_,rfl⟩
  have pos : (0:ℚ)<2^11 := by positivity
  have lo : F ≤ A := (le_div_iff₀ pos).mpr (Int.le_ceil _)
  have hi : A < F+bit 11 := by
    apply (div_lt_iff₀ pos).mpr
    change (⌈F*(2:ℚ)^11⌉:ℚ)<(F+1/2^11)*2^11
    rw [add_mul,one_div_mul_cancel pos.ne']
    exact Int.ceil_lt_add_one _
  exact ⟨A,gA,by linarith,lt_of_le_of_ne lo fun eq => ng (eq.symm ▸ gA)⟩

/-- A successor on a grid has no occupied points strictly within one grid
step to its left. -/
theorem grid_open_left_limit {A F : ℚ} {k : ℕ} (gA : EnxLimit.Grid A k)
    (fF : IsFusible F) (lo : A-bit k < F) (hi : F < A) : Limit A := by
  refine ⟨Shape.rounded fF gA (by linarith [fF.nonneg]) lo (by
    change F < A+bit k; linarith [bit_pos k]), by linarith [fF.nonneg], ?_⟩
  intro sc
  have bound : hmax A ≤ k := by
    by_contra! big
    exact RunLow32.not_succ_of_grid (q := hmax A-1) (by omega) (gUp gA (by omega)) sc
  obtain ⟨p,fp,ep⟩ := sc
  have ht := hmax_succ fp
  change hmax (p+gapOf p) = hmax p+1 at ht
  rw [← ep] at ht
  have gap : bit k ≤ gapOf p := Theorem6.bit_le (by omega : hmax p+1 ≤ k)
  refine (succ_eq fp).2 F fF ⟨by linarith, ?_⟩
  change F < p+gapOf p
  rwa [← ep]

/-- The upper corners of an open rectangle in the 11-grid covering the
sorted splits of the first endpoint with both operands strictly above Z. -/
def EndpointRectangle (A B : ℚ) : Prop :=
  EnxLimit.Grid A 11 ∧ EnxLimit.Grid B 11 ∧
    cutoff < A ∧ A ≤ B ∧ B ≤ 3 ∧ A+B = 10245/2048 ∧ Limit A ∧ Limit B

/-- Every sorted split of the endpoint is priced or belongs to one of
the open 11-grid rectangles. -/
theorem endpoint_split_cases {F G : ℚ} (s : Split endpoint F G) (order : F ≤ G) :
    max (hmax F) (hmax G) ≤ hmax reference ∨
    ∃ A B, EndpointRectangle A B ∧ A-bit 11 < F ∧ F < A ∧ B-bit 11 < G ∧ G < B := by
  by_cases f : F < cutoff
  · exact Or.inl (endpoint_split_below s f)
  by_cases gF : EnxLimit.Grid F 11
  · exact Or.inl (endpoint_split_grid s gF)
  have gG : ¬ EnxLimit.Grid G 11 := by
    intro g
    apply gF
    convert gSub (endpoint_grid_sum s.swap) g using 1
    ring
  obtain ⟨A,gA,al,au⟩ := endpoint_ceil gF
  obtain ⟨B,gB,bl,bu⟩ := endpoint_ceil gG
  have aB : A ≤ B := by
    by_contra! ba
    have step := gStep gB gA ba
    change B+bit 11 ≤ A at step
    linarith
  have b3 : B ≤ 3 := by
    by_contra! big
    have step := gStep (u := 3) ⟨6144,by norm_num⟩ gB big
    change 3+bit 11 ≤ B at step
    change ¬ F < (1025/512:ℚ) at f
    linarith [endpoint_sum s, le_of_not_gt f]
  let L : ℚ := 2561/512
  have gl : EnxLimit.Grid L 11 := ⟨10244,by norm_num [L]⟩
  have gm := gAdd gl (gPow 11 11 le_rfl)
  have gt := gAdd gA gB
  have sum : A+B=L+bit 11 := by
    apply le_antisymm
    · by_contra! big
      have step := gStep gm gt big
      change L+bit 11+bit 11 ≤ A+B at step
      change (2561/512:ℚ)+bit 11+bit 11 ≤ A+B at step
      norm_num [bit] at step al bl
      linarith only [step, al, bl, endpoint_sum s]
    · have step := gStep gl gt (show L < A+B by dsimp [L]; linarith [endpoint_sum s])
      exact step
  have e : A+B=10245/2048 := by
    change A+B=(2561/512:ℚ)+bit 11 at sum
    norm_num [bit] at sum ⊢
    linarith
  exact Or.inr ⟨A,B,⟨gA,gB,by linarith,aB,b3,e,grid_open_left_limit gA s.left al au,
    grid_open_left_limit gB s.right bl bu⟩,al,au,bl,bu⟩

/-- The remaining checks concern the splits inside the open rectangles. -/
def EndpointInteriorChecks : Prop :=
  ∀ A B F G : ℚ, EndpointRectangle A B → Split endpoint F G → F ≤ G →
    A-bit 11 < F → F < A → B-bit 11 < G → G < B →
    max (hmax F) (hmax G) ≤ hmax reference

/-- Exact endpoint height reduces to checking the open rectangles. -/
theorem endpoint_height_iff : hmax endpoint = hmax reference+1 ↔ EndpointInteriorChecks := by
  constructor
  · intro eq A B F G _ s _ _ _ _ _
    have h := (Splits.fuse_lb s.left s.right s.valid s.value.symm).2
    omega
  · intro checks
    obtain ⟨F,G,s,order,h⟩ := tallest' frontier_occ (by norm_num [endpoint])
    have upper : max (hmax F) (hmax G) ≤ hmax reference := by
      rcases endpoint_split_cases s order with bound | ⟨A,B,r,al,au,bl,bu⟩
      · exact bound
      · exact checks A B F G r s order al au bl bu
    have fr := membership frontier_occ frontier_window endpoint_ih
    change IsFusible (ref (3073/1024) (2049/1024) 0) at fr
    rw [frontier_reference] at fr
    have fc : IsFusible (4099/2048 : ℚ) := coarse_above_two_succ (by norm_num) ⟨4099,by norm_num⟩
    have lower : hmax reference+1 ≤ hmax endpoint :=
      (Splits.fuse_lb fr fc (by norm_num) (v := endpoint) (by norm_num [endpoint])).2.1
    change max (hmax F) (hmax G)+1 = hmax endpoint at h
    omega


/-- It suffices to price the endpoint splits whose operands lie on the
grid of exponent one greater than the reference height. -/
theorem endpoint_height_iff_grid_checks :
    hmax endpoint = hmax reference+1 ↔
    ∀ A B F G : ℚ, EndpointRectangle A B → Split endpoint F G → F ≤ G →
      A-bit 11 < F → F < A → B-bit 11 < G → G < B →
      EnxLimit.Grid F (hmax reference+1) → EnxLimit.Grid G (hmax reference+1) →
      max (hmax F) (hmax G) ≤ hmax reference := by
  constructor
  · intro h A B F G r s ord al au bl bu _ _
    exact endpoint_height_iff.mp h A B F G r s ord al au bl bu
  · intro check
    have forbid : ¬ TallParentPair endpoint reference := by
      rintro ⟨F,G,s,gF,gG,hF⟩
      have sorted : ∃ U V : ℚ, Split endpoint U V ∧ U ≤ V ∧
          EnxLimit.Grid U (hmax reference+1) ∧ EnxLimit.Grid V (hmax reference+1) ∧
          hmax reference < max (hmax U) (hmax V) := by
        rcases le_total F G with fg|gf
        · exact ⟨F,G,s,fg,gF,gG,hF.trans_le (le_max_left _ _)⟩
        · exact ⟨G,F,s.swap,gf,gG,gF,hF.trans_le (le_max_right _ _)⟩
      obtain ⟨U,V,sp,ord,gU,gV,tall⟩ := sorted
      rcases endpoint_split_cases sp ord with bound|⟨A,B,r,al,au,bl,bu⟩
      · omega
      · exact (not_le_of_gt tall) (check A B U V r sp ord al au bl bu gU gV)
    have no := mt first_parent_grid_test.mpr forbid
    have upper := mt first_frontier_pair.mpr no
    apply endpoint_height_iff.mpr
    intro A B F G r s ord al au bl bu
    have bound := (Splits.fuse_lb s.left s.right s.valid s.value.symm).2
    change ¬ (hmax reference+2 ≤ hmax endpoint) at upper
    omega

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.endpoint_split_cases
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.endpoint_height_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.endpoint_height_iff_grid_checks
