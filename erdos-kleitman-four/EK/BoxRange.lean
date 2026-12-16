module

public import EK.BoxSound
public import EK.Finite

@[expose] public section


namespace EK.Finite.Box

private theorem interpolate {l u b : ℝ} (hl : l ≤ b) (hu : b ≤ u) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, l*(1-x)+u*x = b := by
  rcases (hl.trans hu).eq_or_lt with h|h
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
  have hd := sub_pos.mpr h
  refine ⟨(b-l)/(u-l), ⟨div_nonneg (sub_nonneg.mpr hl) hd.le,
    (div_le_one hd).mpr (by linarith)⟩, ?_⟩
  field_simp
  ring

private theorem cover {top low : ℚ} {b : ℝ} {vs : List Row}
    (hne : low < top) (hadj : adjacent top low vs = true)
    (hl : (low : ℝ) ≤ b) (hu : b ≤ top) :
    ∃ v ∈ vs, (v.lo : ℝ) ≤ b ∧ b ≤ v.hi := by
  induction vs generalizing low with
  | nil =>
    simp [adjacent] at hadj
    exact (hne.ne hadj).elim
  | cons v vs ih =>
    simp only [adjacent, Bool.and_eq_true, decide_eq_true_eq] at hadj
    rcases le_or_gt b (v.hi : ℝ) with h|h
    · exact ⟨v, List.mem_cons_self, hadj.1.1 ▸ hl, h⟩
    obtain ⟨w,hw,hwb⟩ := ih (Rat.cast_lt.mp (h.trans_le hu)) hadj.2 h.le
    exact ⟨w,List.mem_cons_of_mem _ hw,hwb⟩

/-- Choice of the second rank-four parameter group starts at t/b = 4/5. -/
noncomputable def start (k : ℕ) (y : ℝ) : ℚ := if k = 4 ∧ 4/5 ≤ y then 4/5 else 0

theorem certified {k : ℕ} (hk : 4 ≤ k) (hz : k ≤ 63)
    {b y a : ℝ} (hb : 0 ≤ b) (hu : b ≤ bmax k) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (ha : (A k : ℝ) + (s₀ k : ℝ)*(b-b*y) + (s₁ k : ℝ)*(b*y) ≤ a)
    (ha' : a ≤ 1/2+b*y) :
    let l := start k y
    ∃ v ∈ rows k l, (v.lo : ℝ) ≤ b ∧ b ≤ v.hi ∧ signs k (g k l) v = true ∧
      corners k (g k l) v a b (b*y) := by
  intro l
  have h := verified_rows k hk hz l
  simp only [verified, Bool.and_eq_true, List.all_eq_true] at h
  have hpos : 0 < bmax k := by unfold bmax; split_ifs <;> norm_num
  obtain ⟨v,hv,hlo,hhi⟩ := cover hpos h.1 (by simpa using hb) hu
  refine ⟨v,hv,hlo,hhi,h.2 v hv,?_⟩
  let u : ℚ := if k = 4 ∧ l = 0 then 4/5 else 1
  have testok : test k l = true := by
    unfold l start
    split
    · next hh => rw [hh.1]; exact test4high
    · exact test_all k hk hz
  have hs : square k l u (g k l) v = true := List.all_eq_true.mp testok v hv
  have yr : (l : ℝ) ≤ y ∧ y ≤ u := by
    unfold u l start
    have yl := hy.1
    have yu := hy.2
    split_ifs <;> push_cast <;> constructor <;> first | linarith | grind
  obtain ⟨X,hx,ex⟩ := interpolate hlo hhi
  obtain ⟨Y,hy',ey⟩ := interpolate yr.1 yr.2
  have lower : (A k : ℝ) + (s₀ k : ℝ)*b + ((s₁ k-s₀ k : ℚ) : ℝ)*(b*y) ≤ a := by
    rw [Rat.cast_sub]
    linarith
  obtain ⟨Z,hz',ez⟩ := interpolate lower ha'
  have r := square_sound hs hx hy' hz'
  dsimp only [ofQ] at r
  rwa [ex, ey, ez] at r

end EK.Finite.Box
