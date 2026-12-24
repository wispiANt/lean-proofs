module

public import OddHulls.C.Direct

/-! `Target.transfer`: mass moves between edges that do not interact until some gap misses exactly `h`,
or the labels form a triangle. Pattern: `EvenHulls.clone_reduce`, here with real masses and a threshold. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real Finset Classical
open Chains (ang)
open EvenHulls (det dot gapAtom gapCross gapCross_atom gapCross_disjoint clone_classify)

section
variable {m : ℕ} (M : ℕ) (a b : Fin m → ℕ)

/-- Edges that do not interact, whatever their vectors. -/
def Apart (e f : Fin m) : Prop := ∀ v w : Point, gapCross M (gapAtom (a e) (b e) v) (gapAtom (a f) (b f) w) +
  gapCross M (gapAtom (a f) (b f) w) (gapAtom (a e) (b e) v) = 0

/-- Mass missed by gap `g`. -/
def lost (w : Fin m → ℝ) (g : ℕ) : ℝ := ∑ e with ¬ Uses a b e g, w e

/-- Masses and vectors, total mass `W`, every gap misses at least `h`. -/
structure Load (k : ℕ) (κ h W : ℝ) (G : AddSubgroup ℝ) (w : Fin m → ℝ) (x : Fin m → Point) : Prop where
  mem : ∀ e, w e ∈ G ∧ 0 ≤ w e ∧ InPoly k κ (w e) (x e)
  tot : ∑ e, w e = W
  miss : ∀ g < M, h ≤ lost a b w g
end

variable {k m M : ℕ} {κ h W : ℝ} {G : AddSubgroup ℝ} {a b : Fin m → ℕ} {w : Fin m → ℝ} {x : Fin m → Point}

theorem Apart.symm {e f : Fin m} (H : Apart M a b e f) : Apart M a b f e := fun v w => by rw [add_comm]; exact H w v

theorem apart_or (hL : Labels M a b) (e f : Fin m) : Apart M a b e f ∨
    (a e ≠ b e ∧ a f ≠ b f ∧ (a e = a f ∨ a e = b f ∨ b e = a f ∨ b e = b f) ∧ ¬ (a e = a f ∧ b e = b f)) := by
  have o1 := hL.order e; have o2 := hL.order f
  by_cases h1 : a e = b e
  · left; intro v w
    have : gapAtom (a e) (b e) v = fun _ => 0 := by funext i; rw [h1, gapAtom_self]
    rw [this]; simp [gapCross, det]
  by_cases h2 : a f = b f
  · left; intro v w
    have : gapAtom (a f) (b f) w = fun _ => 0 := by funext i; rw [h2, gapAtom_self]
    rw [this]; simp [gapCross, det]
  by_cases h3 : a e = a f ∧ b e = b f
  · left; intro v w
    rw [h3.1, h3.2, gapCross_atom (o2.1.trans_lt o2.2) o2.2, gapCross_atom (o2.1.trans_lt o2.2) o2.2, det_swap w v]
    split_ifs <;> ring
  by_cases h4 : a e = a f ∨ a e = b f ∨ b e = a f ∨ b e = b f
  · exact .inr ⟨h1, h2, h4, h3⟩
  · left; intro v w
    push Not at h4
    obtain ⟨k1, k2, k3, k4⟩ := h4
    rw [gapCross_disjoint o1.1 o2.1 o2.2 k1 k2 k3 k4 (hL.cross e f k1 k2 k3 k4),
      gapCross_disjoint o2.1 o1.1 o1.2 k1.symm k3.symm k2.symm k4.symm (hL.cross f e k1.symm k3.symm k2.symm k4.symm),
      add_zero]

theorem self_apart (hL : Labels M a b) (e : Fin m) : Apart M a b e e :=
  (apart_or hL e e).resolve_right fun h => h.2.2.2 ⟨rfl, rfl⟩

theorem InPoly.smul {z : Point} {u : ℝ} (hz : InPoly k κ u z) {s : ℝ} (hs : 0 ≤ s) : InPoly k κ (s * u) (s • z) :=
  fun j => by
    have := mul_le_mul_of_nonneg_left (hz j) hs
    simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
    linarith

theorem InPoly.eq_zero (hk : 5 ≤ k) {z : Point} (hz : InPoly k κ 0 z) : z = 0 := by
  have := vertex_hull hk hz
  simpa using this

/-- Mass `y` goes from `f` to `e`. -/
def wMove (w : Fin m → ℝ) (e f : Fin m) (y : ℝ) (i : Fin m) : ℝ := w i + (if i = e then y else 0) - if i = f then y else 0
def xMove (w : Fin m → ℝ) (x : Fin m → Point) (e f : Fin m) (y : ℝ) (i : Fin m) : Point := (wMove w e f y i / w i) • x i

theorem lost_move (w : Fin m → ℝ) (e f : Fin m) (y : ℝ) (g : ℕ) : lost a b (wMove w e f y) g =
    lost a b w g + (if ¬ Uses a b e g then y else 0) - if ¬ Uses a b f g then y else 0 := by
  unfold lost wMove
  rw [sum_sub_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp

theorem Load.move (H : Load M a b k κ h W G w x) {e f : Fin m} (hef : e ≠ f) (he : 0 < w e)
    (hf : 0 < w f) (hh : h ∈ G) (ht : ∀ g < M, lost a b w g ≠ h) :
    ∃ y : ℝ, 0 < y ∧ Load M a b k κ h W G (wMove w e f y) (xMove w x e f y) ∧
      (wMove w e f y f = 0 ∨ ∃ g < M, lost a b (wMove w e f y) g = h) := by
  have hlostG : ∀ g, lost a b w g ∈ G := fun g => G.sum_mem fun e _ => (H.mem e).1
  -- the gaps that would miss too little
  let B := (range M).filter fun g => lost a b w g - w f < h ∧ Uses a b e g ∧ ¬ Uses a b f g
  obtain ⟨y, hyG, hy0, hyf, hyB, hyt⟩ : ∃ y ∈ G, 0 < y ∧ y ≤ w f ∧ (∀ g < M, Uses a b e g → ¬ Uses a b f g →
      h ≤ lost a b w g - y) ∧ (y = w f ∨ ∃ g < M, lost a b w g - y = h ∧ Uses a b e g ∧ ¬ Uses a b f g) := by
    by_cases hB : B.Nonempty
    · obtain ⟨g, hg, hmin⟩ := exists_min_image B (lost a b w) hB
      rw [mem_filter, mem_range] at hg
      have h1 := lt_of_le_of_ne (H.miss g hg.1) (ht g hg.1).symm
      refine ⟨lost a b w g - h, G.sub_mem (hlostG g) hh, by linarith, by linarith [hg.2.1], fun g' hg' h2 h3 => ?_,
        .inr ⟨g, hg.1, by ring, hg.2.2⟩⟩
      by_cases h4 : lost a b w g' - w f < h
      · have := hmin g' (mem_filter.2 ⟨mem_range.2 hg', h4, h2, h3⟩); linarith
      · linarith [hg.2.1]
    · refine ⟨w f, (H.mem f).1, hf, le_rfl, fun g hg h2 h3 => ?_, .inl rfl⟩
      by_contra h4
      exact hB ⟨g, mem_filter.2 ⟨mem_range.2 hg, by linarith, h2, h3⟩⟩
  refine ⟨y, hy0, ⟨fun i => ?_, ?_, fun g hg => ?_⟩, ?_⟩
  · have hnn : 0 ≤ wMove w e f y i := by
      unfold wMove
      have := (H.mem i).2.1
      split_ifs with h1 h2 h2
      · linarith
      · linarith
      · rw [h2]; linarith
      · linarith
    refine ⟨?_, hnn, ?_⟩
    · unfold wMove
      refine G.sub_mem (G.add_mem (H.mem i).1 ?_) ?_ <;> split_ifs <;> first | exact hyG | exact G.zero_mem
    · by_cases hw : w i = 0
      · have h1 : i ≠ e := fun h => by rw [h] at hw; linarith
        have h2 : i ≠ f := fun h => by rw [h] at hw; linarith
        have h3 : wMove w e f y i = 0 := by simp [wMove, h1, h2, hw]
        rw [xMove, h3, zero_div, zero_smul]; exact InPoly.zero κ
      · have := InPoly.smul (H.mem i).2.2 (div_nonneg hnn (H.mem i).2.1)
        rwa [div_mul_cancel₀ _ hw] at this
  · simp only [wMove, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, H.tot]; ring
  · rw [lost_move]
    have := H.miss g hg
    by_cases h1 : Uses a b e g <;> by_cases h2 : Uses a b f g <;> simp only [h1, h2, not_true, not_false_iff,
      ite_true, ite_false]
    · linarith
    · linarith [hyB g hg h1 h2]
    · linarith
    · linarith
  · rcases hyt with h1 | ⟨g, hg, h1, h2, h3⟩
    · left; simp [wMove, h1, hef.symm]
    · right; refine ⟨g, hg, ?_⟩
      rw [lost_move]; simp only [h2, h3, not_true, not_false_iff, ite_true, ite_false]; linarith

theorem phi_two (hk : 5 ≤ k) (hL : Labels M a b) {N : Point → ℝ} (hN : Gauge N) (H : ∀ e, InPoly k κ (w e) (x e)) {e f : Fin m}
    (hA : Apart M a b e f) (hef : e ≠ f) {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    phi M N (total a b x) ≤ phi M N (total a b (xMove w x e f y)) ∨
      phi M N (total a b x) ≤ phi M N (total a b (xMove w x f e y')) := by
  have hs : 0 < y + y' := by linarith
  have hx : x = fun i => (y' / (y + y')) • xMove w x e f y i + (y / (y + y')) • xMove w x f e y' i := by
    funext i
    simp only [xMove, smul_smul, ← add_smul]
    by_cases hw : w i = 0
    · have : x i = 0 := InPoly.eq_zero hk (hw ▸ H i)
      simp [this]
    · have : y' / (y + y') * (wMove w e f y i / w i) + y / (y + y') * (wMove w f e y' i / w i) = 1 := by
        unfold wMove; split_ifs <;> field_simp <;> ring
      rw [this, one_smul]
  have hD : gapCross M (total a b fun i => xMove w x e f y i - xMove w x f e y' i)
      (total a b fun i => xMove w x e f y i - xMove w x f e y' i) = 0 := by
    have h1 : ∀ i, xMove w x e f y i - xMove w x f e y' i =
        ((wMove w e f y i - wMove w f e y' i) / w i) • x i := fun i => by
      simp only [xMove, ← sub_smul, sub_div]
    have h2 : (total a b fun i => xMove w x e f y i - xMove w x f e y' i) = fun g =>
        gapAtom (a e) (b e) (((y + y') / w e) • x e) g + gapAtom (a f) (b f) ((-(y + y') / w f) • x f) g := by
      funext g
      simp only [total, h1]
      rw [← sum_subset (subset_univ {e, f}) fun i _ hi => ?_, sum_pair hef]
      · simp only [wMove, hef, hef.symm, ite_true, ite_false]; congr 3 <;> congr 1 <;> ring
      · rw [mem_insert, mem_singleton] at hi; push Not at hi
        simp [wMove, hi.1, hi.2, gapAtom_zero]
    rw [h2]
    simp only [gapCross_add_left, gapCross_add_right]
    have h3 := hA (((y + y') / w e) • x e) ((-(y + y') / w f) • x f)
    have h4 := self_apart hL e (((y + y') / w e) • x e) (((y + y') / w e) • x e)
    have h5 := self_apart hL f ((-(y + y') / w f) • x f) ((-(y + y') / w f) • x f)
    linarith
  have h1 := phi_segment hN a b (xMove w x e f y) (xMove w x f e y') (div_nonneg hy'.le hs.le) (div_nonneg hy.le hs.le)
    (by field_simp; ring) hD
  rw [← hx] at h1
  by_contra h2
  push Not at h2
  have h3 := mul_lt_mul_of_pos_left h2.1 (div_pos hy' hs)
  have h4 := mul_lt_mul_of_pos_left h2.2 (div_pos hy hs)
  have h5 : y' / (y + y') + y / (y + y') = 1 := by field_simp; ring
  have h6 : phi M N (total a b x) = y' / (y + y') * phi M N (total a b x) + y / (y + y') * phi M N (total a b x) := by
    rw [← add_mul, h5, one_mul]
  linarith

/-- Move mass until a gap is tight or all positive edges interact. -/
theorem reduce (hk : 5 ≤ k) (hL : Labels M a b) {N : Point → ℝ} (hN : Gauge N) (hh : h ∈ G) :
    ∀ (n : ℕ) (w : Fin m → ℝ) (x : Fin m → Point), (univ.filter fun e => w e ≠ 0).card ≤ n → Load M a b k κ h W G w x →
    ∃ w' x', Load M a b k κ h W G w' x' ∧ phi M N (total a b x) ≤ phi M N (total a b x') ∧
      ((∃ g < M, lost a b w' g = h) ∨ ∀ e f, e ≠ f → 0 < w' e → 0 < w' f → ¬ Apart M a b e f) := by
  intro n
  induction n with
  | zero =>
    intro w x hn H
    refine ⟨w, x, H, le_rfl, .inr fun e f _ he _ => ?_⟩
    have := filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.le_zero.1 hn)) (mem_univ e)
    exact absurd he.ne' this
  | succ n ih =>
    intro w x hn H
    by_cases ht : ∃ g < M, lost a b w g = h
    · exact ⟨w, x, H, le_rfl, .inl ht⟩
    by_cases hA : ∀ e f, e ≠ f → 0 < w e → 0 < w f → ¬ Apart M a b e f
    · exact ⟨w, x, H, le_rfl, .inr hA⟩
    push Not at ht hA
    obtain ⟨e, f, hef, he, hf, hA⟩ := hA
    obtain ⟨y, hy, H1, h1⟩ := H.move hef he hf hh ht
    obtain ⟨y', hy', H2, h2⟩ := H.move hef.symm hf he hh ht
    have step : ∀ (e f : Fin m) (y : ℝ), e ≠ f → 0 < w e → 0 < w f → Load M a b k κ h W G (wMove w e f y) (xMove w x e f y) →
        (wMove w e f y f = 0 ∨ ∃ g < M, lost a b (wMove w e f y) g = h) →
        phi M N (total a b x) ≤ phi M N (total a b (xMove w x e f y)) →
        ∃ w' x', Load M a b k κ h W G w' x' ∧ phi M N (total a b x) ≤ phi M N (total a b x') ∧
          ((∃ g < M, lost a b w' g = h) ∨ ∀ e f, e ≠ f → 0 < w' e → 0 < w' f → ¬ Apart M a b e f) := by
      intro e f y hef he hf H1 h1 h3
      rcases h1 with h1 | h1
      · have hss : (univ.filter fun i => wMove w e f y i ≠ 0) ⊂ univ.filter fun i => w i ≠ 0 := by
          refine (ssubset_iff_of_subset fun i hi => ?_).2 ⟨f, by simp [hf.ne'], by simp [h1]⟩
          rw [mem_filter] at hi ⊢
          refine ⟨mem_univ i, fun h4 => hi.2 ?_⟩
          have h5 : i ≠ e := fun h => by rw [h] at h4; linarith
          have h6 : i ≠ f := fun h => by rw [h] at h4; linarith
          simp [wMove, h5, h6, h4]
        obtain ⟨w', x', a1, a2, a3⟩ := ih _ _ (Nat.lt_succ_iff.1 (lt_of_lt_of_le (card_lt_card hss) hn)) H1
        exact ⟨w', x', a1, h3.trans a2, a3⟩
      · exact ⟨_, _, H1, h3, .inl h1⟩
    rcases phi_two hk hL hN (fun e => (H.mem e).2.2) hA hef hy hy' with h3 | h3
    · exact step e f y hef he hf H1 h1 h3
    · exact step f e y' hef.symm hf he H2 h2 h3

/-! ### The two ends -/

/-- Vectors off the hub among themselves. -/
theorem off_le (hk : 5 ≤ k) (ho : Odd k) (hw : ∀ e, 0 ≤ w e ∧ InPoly k κ (w e) (x e)) :
    (∑ e, ∑ f, |det (x e) (x f)|) / 2 ≤ alpha k * (∑ e, w e) ^ 2 := by
  obtain ⟨l, hl⟩ := vertices hk (B := fun P : Fin m → Point => (∑ p, ∑ q, |det (P p) (P q)|) / 2) pairs_cvx
    fun e => (hw e).2
  refine hl.trans ?_
  choose i ε hε hi using fun p => ray_line hk κ (l p)
  have hεa : ∀ p, |ε p| = 1 := fun p => by rcases hε p with h | h <;> simp [h]
  have e1 : ∀ p p', |det (w p • ray k κ (l p)) (w p' • ray k κ (l p'))| =
      w p * w p' * |sin ((((i p).val : ℝ) - (i p').val) * ang k)| := fun p p' => by
    have h1 := abs_det_ray k κ (i p).val (i p').val
    push_cast at h1
    rw [hi p, hi p', smul_smul, smul_smul, det_smul, abs_mul, abs_mul, abs_mul, abs_mul, hεa, hεa, abs_of_nonneg (hw p).1,
      abs_of_nonneg (hw p').1, h1, mul_one, mul_one]
  simp only [e1]
  rw [sum_lines i w fun l l' : Fin k => |sin (((l.val : ℝ) - l'.val) * ang k)|]
  have := sine k (fun l => ∑ p with i p = l, w p) (fun _ => 0) hk ho
  simp only [zero_mul, sum_const_zero, add_zero, zero_div, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sum_fiberwise] at this
  exact this

theorem star_tight (hk : 5 ≤ k) (ho : Odd k) (hL : Labels M a b) {N : Point → ℝ} (hN : Gauge N) (h0 : 0 < h)
    (hh : h ∈ G) (hW : W ∈ G) {extra : ℝ} (hx : extra = alpha k * h ^ 2 ∨ extra = 0 ∧ ∀ g ∈ G, 0 < g → h ≤ g)
    (H : Load M a b k κ h W G w x) {g₀ : ℕ} (hg : g₀ < M) (ht : lost a b w g₀ = h) :
    ∃ l : ℤ, Star k κ N G (W - h) extra (h • ray k κ l) (Bipartite a b) (phi M N (total a b x)) := by
  set O := univ.filter fun e => ¬ Uses a b e g₀ with hO
  have hsO : ∑ e ∈ O, w e = h := ht
  have hx0 : ∀ e, w e = 0 → x e = 0 := fun e he => InPoly.eq_zero hk (he ▸ (H.mem e).2.2)
  have hb := hub_bound hL hN hg (univ.filter fun e => Uses a b e g₀) O (by simp) (by ext e; simp [hO]) x
    (fun f => (h / w f) • x f) (fun f => w f / h) (fun f _ => div_nonneg (H.mem f).2.1 h0.le)
    (by rw [← sum_div, hsO, div_self h0.ne']) (fun f _ => by
      by_cases hf : w f = 0
      · simp [hx0 f hf]
      · rw [smul_smul, div_mul_div_cancel₀ h0.ne', div_self hf, one_smul])
  -- the edges off the hub among themselves
  have hoff : (∑ f ∈ O, ∑ f' ∈ O, |det (x f) (x f')|) / 2 ≤ extra := by
    rcases hx with hx | ⟨hx, hmin⟩
    · have := off_le (k := k) (κ := κ) hk ho (w := fun e => if e ∈ O then w e else 0)
        (x := fun e => if e ∈ O then x e else 0) fun e => by
          split_ifs
          · exact ⟨(H.mem e).2.1, (H.mem e).2.2⟩
          · exact ⟨le_rfl, InPoly.zero κ⟩
      rw [sum_ite_mem, univ_inter, hsO, ← hx] at this
      refine le_trans (le_of_eq ?_) this
      congr 1
      rw [← sum_subset (subset_univ O) fun e _ he => by simp [he, det]]
      refine sum_congr rfl fun e he => ?_
      rw [← sum_subset (subset_univ O) fun f _ hf => by simp [hf, det]]
      exact sum_congr rfl fun f hf => by simp [he, hf]
    · rw [hx]
      refine (div_nonpos_of_nonpos_of_nonneg (le_of_eq ?_) two_pos.le)
      refine sum_eq_zero fun f hf => sum_eq_zero fun f' hf' => ?_
      by_cases hff : f = f'
      · rw [hff, det_self, abs_zero]
      by_cases h1 : w f = 0
      · simp [hx0 f h1, det]
      by_cases h2 : w f' = 0
      · simp [hx0 f' h2, det]
      exfalso
      have h3 := hmin _ (H.mem f).1 (lt_of_le_of_ne (H.mem f).2.1 (Ne.symm h1))
      have h4 := lt_of_le_of_ne (H.mem f').2.1 (Ne.symm h2)
      have h5 := sum_le_sum_of_subset_of_nonneg (s := {f, f'}) (t := O) (f := w) (by
        intro i hi; rw [mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl <;> assumption)
        fun i _ _ => (H.mem i).2.1
      rw [sum_pair hff, hsO] at h5
      linarith
  -- the best edge off the hub
  have hne : O.Nonempty := by
    by_contra h1; rw [not_nonempty_iff_eq_empty] at h1; rw [h1, sum_empty] at hsO; linarith
  obtain ⟨f, hf, hmax⟩ := exists_max_image O (fun f => hubVal N (a f) (b f) ((h / w f) • x f)
    fun p : Fin M => group a b g₀ (univ.filter fun e => Uses a b e g₀) x p.val) hne
  have hy : InPoly k κ h ((h / w f) • x f) := by
    by_cases h1 : w f = 0
    · rw [hx0 f h1, smul_zero]
      intro j; simp only [dot, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]
      have := co_pos hk; positivity
    · have := InPoly.smul (H.mem f).2.2 (div_nonneg h0.le (H.mem f).2.1)
      rwa [div_mul_cancel₀ _ h1] at this
  obtain ⟨l, hl⟩ := (hubVal_cvx' hN (a f) (b f) _).vertex hk hy
  refine ⟨l, star_of_hub hk hN hL (H := univ.filter fun e => Uses a b e g₀) (fun e he => (mem_filter.1 he).2)
    (fun e _ => H.mem e) (G.sub_mem hW hh) (le_of_eq ?_) f (y := h • ray k κ l) ?_⟩
  · have := sum_filter_add_sum_filter_not univ (fun e => Uses a b e g₀) w
    rw [H.tot] at this; rw [← hO, hsO] at this; linarith
  · refine hb.trans ?_
    rw [add_comm]
    refine add_le_add hoff (le_trans ?_ hl)
    refine (sum_le_sum fun f' hf' => mul_le_mul_of_nonneg_left (hmax f' hf') (div_nonneg (H.mem f').2.1 h0.le)).trans ?_
    rw [← sum_mul, ← sum_div, hsO, div_self h0.ne', one_mul]

/-- If nothing is left on labelled edges, any star will do. -/
theorem star_nonpos (hk : 5 ≤ k) {N : Point → ℝ} (hN : Gauge N) {q extra X : ℝ} (hq : q ∈ G) (hq0 : 0 ≤ q) (he : 0 ≤ extra)
    (y : Point) (one : Prop) (hX : X ≤ 0) : Star k κ N G q extra y one X := by
  let o : Fin k := ⟨0, by omega⟩
  have h0 : ∀ l : Fin k, (0 : ℝ) ≤ if l = o then q else 0 := fun l => by split_ifs <;> linarith
  refine ⟨fun l => if l = o then q else 0, fun _ => 0, o, o, 0, 0, fun l => ?_, G.zero_mem, G.zero_mem,
    fun l => by simpa using h0 l, by simp, le_rfl, le_rfl, fun _ => rfl, h0 _, h0 _, fun _ => by simpa using h0 o, ?_⟩
  · dsimp only; split_ifs <;> first | exact hq | exact G.zero_mem
  · rw [corr_zero hN]
    have h1 := Gauge.nonneg hN y
    have h2 : 0 ≤ ∑ l : Fin k, ∑ l' : Fin k, (if l = o then q else 0) * (if l' = o then q else 0) *
        |sin (((l.val : ℝ) - l'.val) * ang k)| :=
      sum_nonneg fun l _ => sum_nonneg fun l' _ => mul_nonneg (mul_nonneg (h0 l) (h0 l')) (abs_nonneg _)
    have h3 : 0 ≤ ∑ l : Fin k, (if l = o then q else 0) * N (ray k κ l.val) :=
      sum_nonneg fun l _ => mul_nonneg (h0 l) (Gauge.nonneg hN _)
    have h4 := Gauge.nonneg hN (∑ l : Fin k, (0 : ℝ) • ray k κ l.val)
    linarith

theorem tri_le (hk : 5 ≤ k) (hL : Labels M a b) {N : Point → ℝ} (hN : Gauge N)
    (H : Load M a b k κ h W G w x) {i j l : Fin m} (hi : a i < b i) (h1 : a i = a j) (h2 : b i = a l) (h3 : b j = b l)
    (hl : a l < b l) (hall : ∀ e, 0 < w e → e = i ∨ e = j ∨ e = l) :
    ¬ Bipartite a b ∧ Triangle k κ N G W (phi M N (total a b x)) := by
  have hij : i ≠ j := fun h => by rw [← h] at h3; omega
  have hil : i ≠ l := fun h => by rw [← h] at h2; omega
  have hjl : j ≠ l := fun h => by rw [← h] at h2; omega
  have hr := (hL.order l).2
  constructor
  · rintro ⟨up, hup⟩
    have u1 := hup i hi.ne; have u2 := hup j (by omega); have u3 := hup l hl.ne
    rw [← h1, h3] at u2; rw [← h2] at u3
    tauto
  have hD : ∀ (P : Fin m → Point) (e : Fin m), Cvx fun z => phi M N (total a b (Function.update P e z)) := by
    intro P e z z' s r hs hr hsr
    have h1 : Function.update P e (s • z + r • z') =
        fun f => s • Function.update P e z f + r • Function.update P e z' f := by
      funext f
      by_cases hf : f = e
      · subst hf; simp
      · simp only [Function.update_of_ne hf, ← add_smul, hsr, one_smul]
    dsimp only
    rw [h1]
    refine phi_segment hN a b (Function.update P e z) (Function.update P e z') hs hr hsr ?_
    have : (total a b fun f => Function.update P e z f - Function.update P e z' f) = gapAtom (a e) (b e) (z - z') := by
      funext g
      rw [total, sum_eq_single e]
      · simp
      · intro f _ hf; simp [Function.update_of_ne hf, gapAtom_zero]
      · simp
    rw [this]
    have := self_apart hL e (z - z') (z - z'); linarith
  obtain ⟨d, hd⟩ := vertices hk (B := fun P : Fin m → Point => phi M N (total a b P)) hD fun e => (H.mem e).2.2
  have hw0 : ∀ e, e ≠ i → e ≠ j → e ≠ l → w e = 0 := fun e k1 k2 k3 => by
    by_contra h
    rcases hall e (lt_of_le_of_ne (H.mem e).2.1 (Ne.symm h)) with h | h | h <;> contradiction
  have h3' : ∀ {E : Type} [AddCommMonoid E] (F : Fin m → E), (∀ e, w e = 0 → F e = 0) → ∑ e, F e = F j + (F i + F l) := by
    intro E _ F hF
    rw [← sum_subset (subset_univ {j, i, l}) fun e _ he => ?_, sum_insert (by simp [hij.symm, hjl]), sum_pair hil]
    simp only [mem_insert, mem_singleton, not_or] at he
    exact hF e (hw0 e he.2.1 he.1 he.2.2)
  have hW : w j + w i + w l = W := by rw [← H.tot, h3' w fun _ h => h]; ring
  refine ⟨w j, w i, w l, d j, d i + k, d l + k, (H.mem j).1, (H.mem i).1, (H.mem l).1, (H.mem j).2.1, (H.mem i).2.1,
    (H.mem l).2.1, hW, ?_⟩
  refine hd.trans ?_
  rw [ray_add k hk, ray_add k hk, smul_neg, smul_neg]
  set X := w j • ray k κ (d j)
  set Y := w i • ray k κ (d i)
  set Z := w l • ray k κ (d l)
  set p := a i with hp
  set q := b i with hq
  set r := b l with hrr
  have ht : (total a b fun e => w e • ray k κ (d e)) = fun g =>
      gapAtom p r X g + (gapAtom p q Y g + gapAtom q r Z g) := by
    funext g
    rw [total, h3' _ fun e he => by rw [he, zero_smul, gapAtom_zero], ← h1, h3, ← h2]
  have hpq : p < q := hi
  have hqr : q < r := by omega
  have hrM : r < M := hr
  have hpr := hpq.trans hqr
  let F : ℕ → Point := fun g => gapAtom p r X g + (gapAtom p q Y g + gapAtom q r Z g)
  have f1 : F p = X - -Y := by
    simp only [F, gapAtom, hpq.ne, hpr.ne, ite_true, ite_false]; abel
  have f2 : F q = -Y - -Z := by
    simp only [F, gapAtom, hpq.ne', hqr.ne, ite_true, ite_false]; abel
  have f3 : F r = -Z - X := by
    simp only [F, gapAtom, hpr.ne', hqr.ne', ite_true, ite_false]; abel
  have f4 : ∀ g, g ≠ p → g ≠ q → g ≠ r → F g = 0 := fun g k1 k2 k3 => by
    simp only [F, gapAtom, k1, k2, k3, ite_false]; abel
  have hsum : ∑ g ∈ range M, N (F g) = N (X - -Y) + N (-Y - -Z) + N (-Z - X) := by
    rw [← sum_subset (s₁ := {p, q, r}) (by
        intro g hg; simp only [mem_insert, mem_singleton] at hg; rw [mem_range]; omega) fun g _ hg => ?_,
      sum_insert (by simp only [mem_insert, mem_singleton]; omega), sum_pair hqr.ne, f1, f2, f3, add_assoc]
    simp only [mem_insert, mem_singleton, not_or] at hg
    rw [f4 g hg.1 hg.2.1 hg.2.2, Gauge.zero hN]
  have hq : q < M := by omega
  have hp : p < M := by omega
  have hcr : gapCross M F F = det (X - -Y) (-Y - -Z) := by
    simp only [F, gapCross_add_left, gapCross_add_right, gapCross_atom hp hrM, gapCross_atom hp hq, gapCross_atom hq hrM,
      hpq, hqr, hpq.trans hqr, lt_irrefl, hpq.not_gt, hqr.not_gt, (hpq.trans hqr).not_gt, ite_true, ite_false]
    simp only [det, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring
  rw [ht]
  change (∑ g ∈ range M, N (F g)) + gapCross M F F ≤ _
  rw [hsum, hcr]
  have := le_abs_self (det (X - -Y) (-Y - -Z))
  linarith

theorem transfer_exact (hk : 5 ≤ k) (ho : Odd k) (hL : Labels M a b) (hM : 1 ≤ M) {N : Point → ℝ} (hN : Gauge N)
    (h0 : 0 < h) (hh : h ∈ G) (hW : W ∈ G) {extra : ℝ}
    (hx : extra = alpha k * h ^ 2 ∨ extra = 0 ∧ ∀ g ∈ G, 0 < g → h ≤ g) (H : Load M a b k κ h W G w x) :
    (∃ l : ℤ, Star k κ N G (W - h) extra (h • ray k κ l) (Bipartite a b) (phi M N (total a b x))) ∨
      (¬ Bipartite a b ∧ Triangle k κ N G W (phi M N (total a b x))) := by
  obtain ⟨w', x', H', hle, hend⟩ := reduce hk hL hN hh _ w x le_rfl H
  have mono : ∀ {q e : ℝ} {f : Point} {one : Prop}, Star k κ N G q e f one (phi M N (total a b x')) →
      Star k κ N G q e f one (phi M N (total a b x)) := by
    rintro q e f one ⟨W, z, i, j, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨W, z, i, j, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hle.trans h12⟩
  rcases hend with ⟨g, hg, ht⟩ | hA
  · obtain ⟨l, hl⟩ := star_tight hk ho hL hN h0 hh hW hx H' hg ht
    exact .inl ⟨l, mono hl⟩
  have hx0 : ∀ e, w' e = 0 → x' e = 0 := fun e he => InPoly.eq_zero hk (he ▸ (H'.mem e).2.2)
  by_cases hun : ∃ e, 0 < w' e ∧ a e = b e
  · -- only one edge is left, and it has no label
    obtain ⟨e, he, hab⟩ := hun
    have h1 : total a b x' = fun _ => 0 := by
      funext g
      refine sum_eq_zero fun f _ => ?_
      by_cases hf : f = e
      · rw [hf, hab, gapAtom_self]
      · have : w' f = 0 := by
          by_contra h2
          refine hA e f (Ne.symm hf) he (lt_of_le_of_ne (H'.mem f).2.1 (Ne.symm h2)) ?_
          rcases apart_or hL e f with h3 | h3
          · exact h3
          · exact absurd hab h3.1
        rw [hx0 f this, gapAtom_zero]
    refine .inl ⟨0, mono (star_nonpos hk hN (G.sub_mem hW hh) ?_ ?_ _ _ ?_)⟩
    · have h2 : lost a b w' 0 ≤ W := by
        rw [← H'.tot]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun f _ _ => (H'.mem f).2.1
      have := H'.miss 0 hM; linarith
    · rcases hx with hx | hx
      · rw [hx, alpha]; have := si_pos hk; have := co_pos hk; positivity
      · rw [hx.1]
    · rw [h1]; simp [phi, Gauge.zero hN, gapCross, det]
  push Not at hun
  set S := univ.filter fun e => 0 < w' e with hS
  have hlt : ∀ e ∈ S, a e < b e := fun e he =>
    lt_of_le_of_ne (hL.order e).1 (hun e (mem_filter.1 he).2)
  have hmeet : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → (a e = a f ∨ a e = b f ∨ b e = a f ∨ b e = b f) ∧ ¬ (a e = a f ∧ b e = b f) :=
    fun e he f hf hef => by
      rcases apart_or hL e f with h1 | h1
      · exact absurd h1 (hA e f hef (mem_filter.1 he).2 (mem_filter.1 hf).2)
      · exact h1.2.2
  rcases clone_classify S a b hlt (fun e he f hf h1 h2 => by
      by_contra h3; exact (hmeet e he f hf h3).2 ⟨h1, h2⟩) (fun e he f hf => by
      by_cases h3 : e = f
      · exact .inl (by rw [h3])
      · exact (hmeet e he f hf h3).1) with ⟨g, hg⟩ | ⟨i, hi, j, hj, l, hl, h1, h2, h3, h4⟩
  · -- a common gap misses nothing
    exfalso
    have key : ∀ g < M, (∀ e ∈ S, g = a e ∨ g = b e) → False := fun g hgM hg => by
      have h1 := H'.miss g hgM
      have h2 : lost a b w' g = 0 := sum_eq_zero fun e he => by
        by_contra h3
        have h4 : e ∈ S := mem_filter.2 ⟨mem_univ e, lt_of_le_of_ne (H'.mem e).2.1 (Ne.symm h3)⟩
        exact (mem_filter.1 he).2 ⟨(hlt e h4).ne, hg e h4⟩
      linarith
    by_cases hne : S.Nonempty
    · obtain ⟨e, he⟩ := hne
      have := hL.order e
      exact key g (by rcases hg e he with h | h <;> omega) hg
    · rw [not_nonempty_iff_eq_empty] at hne
      exact key 0 hM (by simp [hne])
  · obtain ⟨t1, t2⟩ := tri_le hk hL hN H' (hlt i hi) h1 h2 h3 (hlt l hl)
      fun e he => h4 e (mem_filter.2 ⟨mem_univ e, he⟩)
    obtain ⟨a', b', c', i, j, l, s1, s2, s3, s4, s5, s6, s7, s8⟩ := t2
    exact .inr ⟨t1, a', b', c', i, j, l, s1, s2, s3, s4, s5, s6, s7, hle.trans s8⟩

theorem transfer : Target.transfer := by
  intro k m M κ h W extra N G a b w x hk ho hN hL hM h0 hh hW hx hw hs hmiss
  -- the spare mass is an edge without label
  let a' : Fin (m + 1) → ℕ := Fin.snoc a 0
  let b' : Fin (m + 1) → ℕ := Fin.snoc b 0
  let w' : Fin (m + 1) → ℝ := Fin.snoc w (W - ∑ e, w e)
  let x' : Fin (m + 1) → Point := Fin.snoc x 0
  have ea : ∀ e : Fin m, a' e.castSucc = a e := fun e => Fin.snoc_castSucc (α := fun _ => ℕ) 0 a e
  have eb : ∀ e : Fin m, b' e.castSucc = b e := fun e => Fin.snoc_castSucc (α := fun _ => ℕ) 0 b e
  have ew : ∀ e : Fin m, w' e.castSucc = w e := fun e => Fin.snoc_castSucc (α := fun _ => ℝ) _ w e
  have ex : ∀ e : Fin m, x' e.castSucc = x e := fun e => Fin.snoc_castSucc (α := fun _ => Point) 0 x e
  have la : a' (Fin.last m) = 0 := Fin.snoc_last (α := fun _ => ℕ) 0 a
  have lb : b' (Fin.last m) = 0 := Fin.snoc_last (α := fun _ => ℕ) 0 b
  have lw : w' (Fin.last m) = W - ∑ e, w e := Fin.snoc_last (α := fun _ => ℝ) _ w
  have lx : x' (Fin.last m) = 0 := Fin.snoc_last (α := fun _ => Point) 0 x
  have hL' : Labels M a' b' := by
    constructor
    · intro e
      induction e using Fin.lastCases with
      | last => rw [la, lb]; omega
      | cast e => rw [ea, eb]; exact hL.order e
    · intro e f
      induction e using Fin.lastCases with
      | last =>
        rw [la, lb]
        induction f using Fin.lastCases with
        | last => rw [la, lb]; omega
        | cast f => rw [ea, eb]; omega
      | cast e =>
        rw [ea, eb]
        induction f using Fin.lastCases with
        | last => rw [la, lb]; omega
        | cast f => rw [ea, eb]; exact hL.cross e f
  have hB : Bipartite a' b' ↔ Bipartite a b := by
    refine exists_congr fun up => ⟨fun h e => ?_, fun h e => ?_⟩
    · have := h e.castSucc; rwa [ea, eb] at this
    · induction e using Fin.lastCases with
      | last => rw [la, lb]; exact fun h => absurd rfl h
      | cast e => rw [ea, eb]; exact h e
  have ht : total a' b' x' = total a b x := by
    funext g
    rw [total, Fin.sum_univ_castSucc, la, lb, gapAtom_self, add_zero]
    exact sum_congr rfl fun e _ => by rw [ea, eb, ex]
  have H : Load M a' b' k κ h W G w' x' := by
    refine ⟨fun e => ?_, ?_, fun g hg => ?_⟩
    · induction e using Fin.lastCases with
      | last =>
        rw [lw, lx]
        refine ⟨G.sub_mem hW (G.sum_mem fun e _ => (hw e).1), sub_nonneg.2 hs, fun j => ?_⟩
        simp only [dot, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]
        exact mul_nonneg (co_pos hk).le (sub_nonneg.2 hs)
      | cast e => rw [ew, ex]; exact hw e
    · rw [Fin.sum_univ_castSucc, lw]; simp only [ew]; ring
    · obtain ⟨S, hS, hS'⟩ := hmiss g hg
      have h1 : lost a' b' w' g = lost a b w g + (W - ∑ e, w e) := by
        have h2 : ¬ Uses a' b' (Fin.last m) g := fun h => h.1 (by rw [la, lb])
        have h3 : ∀ e : Fin m, Uses a' b' e.castSucc g ↔ Uses a b e g := fun e => by unfold Uses; rw [ea, eb]
        simp only [lost, sum_filter]
        rw [Fin.sum_univ_castSucc, ite_eq_left h2, lw]
        simp only [h3, ew]
      have h4 : (∑ e with Uses a b e g, w e) ≤ ∑ e ∈ S, w e :=
        sum_le_sum_of_subset_of_nonneg (fun e he => hS e (mem_filter.1 he).2) fun e _ _ => (hw e).2.1
      have h5 : (∑ e with Uses a b e g, w e) + lost a b w g = ∑ e, w e := sum_filter_add_sum_filter_not _ _ _
      rw [h1]; linarith
  have := transfer_exact hk ho hL' hM hN h0 hh hW hx H
  rwa [ht, hB] at this

end OddHulls.C
