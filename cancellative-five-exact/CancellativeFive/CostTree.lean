module

public import CancellativeFive.CostReal

@[expose] public section

/-! Descent through `Light.tree` and `Light.enumerate` and the real
light-vertex cost inequality. -/
namespace CancellativeFive.Light

open Set

noncomputable section

theorem bR_nonneg {y : ℝ} (_hy : 0 ≤ y) : 0 ≤ bR y := by
  unfold bR; split_ifs <;> linarith

theorem cR_nonneg {y : ℝ} (_hy : 0 ≤ y) : 0 ≤ cR y := by
  unfold cR; split_ifs <;> linarith

theorem bR_anti {a y : ℝ} (_ha : 0 ≤ a) (hy : a ≤ y) : bR y ≤ bR a := by
  unfold bR; split_ifs <;> linarith

theorem φ₃_mono {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) : φ₃ a ≤ φ₃ b :=
  mul_le_mul hb (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _) (ha.trans hb)

theorem φ₃_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 64/25) : φ₃ z ≤ 8/5*z := by
  have : Real.sqrt z ≤ 8/5 := Replay.rootBound (by norm_num) (by norm_num; linarith)
  unfold φ₃; nlinarith

/-- The real light-vertex term at vertex weight `y`, with `W = w - (1-y)²`. -/
def lightTerm (w y : ℝ) : ℝ :=
  84*cR y*(w - (1-y)^2) + bR y*(15/100 + 28*(1-y) + 6*(1-y)^2 - 3*w
    + 784/100*φ₃ (w - (1-y)^2) + 17/10*(w - (1-y)^2)^2)

def SE (ys : List ℝ) : ℝ := (ys.map fun y => (1-y)^2).sum
def PE (ys : List ℝ) : ℝ := (ys.map fun y => (1-y)^3).sum

/-- The light-vertex cost inequality for the light weights `ys`. -/
def Claim (ys : List ℝ) : Prop :=
  ∀ w q : ℝ, 78/100 ≤ w → w ≤ 5/2 → SE ys ≤ w → q ≤ φ₃ (w - SE ys) - PE ys →
    7*w - q ≤ 27/2 →
    46/100 + q/2 + 3/10*φ₅ w + (ys.map (lightTerm w)).sum < 7*w

/-- Light boxes end at or before `2/5`. -/
def Lt (x : Box) : Prop := x.2.y ≤ 400*2^24

theorem Lt.ry_le {x : Box} (h : Lt x) : ry x.2 ≤ 2/5 := by
  unfold ry; rw [div_le_iff₀ D_pos]; unfold D
  have : (x.2.y:ℝ) ≤ 400*2^24 := by exact_mod_cast h
  linarith

theorem Lt.lite {x : Box} (h : Lt x) (g : Good 0 x) : Lite x := by
  obtain ⟨s,_,_,_,hle,_,_⟩ := g
  exact ⟨hle, h.trans (by unfold D; norm_num)⟩

/-- Pointwise domination of a light vertex by its box. -/
theorem point_dom {x : Box} (g : Good 0 x) (hl : Lt x) {y w : ℝ} (hy : y ∈ rbox x)
    (hw : (1-y)^2 ≤ w) (hw2 : w ≤ 5/2) :
    sR x ≤ (1-y)^2 ∧ pR x ≤ (1-y)^3 ∧ lightTerm w y ≤ tE x w - 3*w*bA x := by
  obtain ⟨mb,kb,mc,kc,L,E,hle⟩ := g.real
  obtain ⟨ha,hd⟩ := hy
  have a0 := ry_nonneg x.1
  have d4 := hl.ry_le
  have y0 : 0 ≤ y := a0.trans ha
  have u0 : 0 ≤ 1 - ry x.2 := by linarith
  have u1 : 1 - ry x.2 ≤ 1 - y := by linarith
  have s1 : sR x ≤ (1-y)^2 := by unfold sR; exact pow_le_pow_left₀ u0 u1 2
  have p1 : pR x ≤ (1-y)^3 := by unfold pR; exact pow_le_pow_left₀ u0 u1 3
  refine ⟨s1, p1, ?_⟩
  -- weights
  obtain ⟨eb1,ec1⟩ := E x.1 (by simp [ends])
  obtain ⟨-,ec2⟩ := E x.2 (by simp [ends])
  have bb : bR y ≤ bA x := by unfold bA; rw [← eb1]; exact bR_anti a0 ha
  have b0 := bR_nonneg y0
  have c0 := cR_nonneg y0
  have cc : cR y ≤ cM x := by
    obtain ⟨-,ey⟩ := L y ⟨ha,hd⟩
    obtain ⟨-,ea⟩ := L (ry x.1) ⟨le_rfl, ha.trans hd⟩
    obtain ⟨-,ed⟩ := L (ry x.2) ⟨ha.trans hd, le_rfl⟩
    have : cM x = max (cR (ry x.1)) (cR (ry x.2)) := by
      unfold cM; rw [ec1, ec2, max_div_div_right D_pos.le]
    rw [this, ey, ea, ed]
    rcases le_total 0 mc with m | m
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)
  have W0 : 0 ≤ w - (1-y)^2 := by linarith
  have Wv : w - (1-y)^2 ≤ w - sR x := by linarith
  have dd : 1 - y ≤ dl x := by unfold dl; linarith
  have f1 := φ₃_mono W0 Wv
  have f0 : 0 ≤ φ₃ (w - (1-y)^2) := mul_nonneg W0 (Real.sqrt_nonneg _)
  have br0 : 0 ≤ 15/100 + 28*(1-y) + 6*(1-y)^2 - 3*w
      + 784/100*φ₃ (w - (1-y)^2) + 17/10*(w - (1-y)^2)^2 := by nlinarith
  have brl : 15/100 + 28*(1-y) + 6*(1-y)^2 - 3*w
      + 784/100*φ₃ (w - (1-y)^2) + 17/10*(w - (1-y)^2)^2 ≤
      15/100 + 28*dl x + 6*dl x^2 - 3*w + 784/100*φ₃ (w - sR x) + 17/10*(w - sR x)^2 := by
    nlinarith [mul_le_mul dd dd (by linarith) (by linarith), mul_le_mul Wv Wv W0 (by linarith)]
  have k1 : cR y*(w - (1-y)^2) ≤ cM x*(w - sR x) :=
    mul_le_mul cc Wv W0 (cM_nonneg x)
  have k2 := mul_le_mul bb brl br0 (bA_nonneg x)
  have k3 := mul_le_mul_of_nonneg_left br0 (sub_nonneg.mpr bb)
  unfold lightTerm tE
  nlinarith

/-- Summed domination along a fitted list. -/
theorem fits_dom {xs : List Box} {ys : List ℝ} (h : Fits (fun x y => y ∈ rbox x) xs ys)
    (g : ∀ x ∈ xs, Good 0 x ∧ Lt x) {w : ℝ} (hw : ∀ y ∈ ys, (1-y)^2 ≤ w) (hw2 : w ≤ 5/2) :
    SB xs ≤ SE ys ∧ PB xs ≤ PE ys ∧
      (ys.map (lightTerm w)).sum ≤ (xs.map fun x => tE x w - 3*w*bA x).sum := by
  induction h with
  | nil => simp [SB, PB, SE, PE]
  | @cons x y xs ys hxy _ ih =>
    obtain ⟨a,b,c⟩ := point_dom (g x (by simp)).1 (g x (by simp)).2 hxy (hw y (by simp)) hw2
    obtain ⟨a',b',c'⟩ := ih (fun z hz => g z (by simp [hz])) (fun z hz => hw z (by simp [hz]))
    simp only [SB, PB, SE, PE, List.map_cons, List.sum_cons] at a' b' c' ⊢
    exact ⟨by linarith, by linarith, by linarith⟩

theorem mem_le_SE {ys : List ℝ} {y : ℝ} (hy : y ∈ ys) : (1-y)^2 ≤ SE ys :=
  List.single_le_sum (fun z hz => by obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz; positivity) _
    (List.mem_map_of_mem (f := fun y => (1-y)^2) hy)

/-- A certified box list proves the claim for every fitted light tuple. -/
theorem leaf_sound {xs : List Box} {ys : List ℝ} (h : Fits (fun x y => y ∈ rbox x) xs ys)
    (g : ∀ x ∈ xs, Good 0 x ∧ Lt x) (hc : cost xs = true) : Claim ys := by
  intro w q h1 h2 h3 h4 h5
  obtain ⟨a,b,c⟩ := fits_dom h g (fun y hy => (mem_le_SE hy).trans h3) h2
  have z0 : 0 ≤ w - SE ys := by linarith
  have z1 := φ₃_le z0 (by
    have : 0 ≤ SE ys := List.sum_nonneg fun z hz => by
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz; positivity
    linarith)
  have hx : ∀ x ∈ xs, Lite x := fun x hx => (g x hx).2.lite (g x hx).1
  have sb0 := SB_nonneg xs
  have F0 := cost_real hx hc (w := w) h1 (a.trans h3) h2 (by nlinarith)
  have m := φ₃_mono z0 (show w - SE ys ≤ w - SB xs by linarith)
  unfold F at F0
  nlinarith

theorem Lt.half {x : Box} (hl : Lt x) (hle : x.1.y ≤ x.2.y) : ∀ a ∈ Light.halves x, Lt a := by
  intro a ha
  simp only [Light.halves, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · show (mid x).y ≤ _
    unfold Lt at hl; simp only [mid]; omega
  · exact hl

theorem split_mem {n : ℕ} : ∀ {xs : List Box}, (∀ x ∈ xs, Good (n+1) x ∧ Lt x) →
    ∀ zs ∈ split xs, ∀ z ∈ zs, Good n z ∧ Lt z := by
  intro xs
  induction xs with
  | nil => intro _ zs hz; simp [split] at hz
  | cons x xs ih =>
    intro g zs hz
    have gx := g x (by simp)
    have gt : ∀ y ∈ xs, Good (n+1) y ∧ Lt y := fun y hy => g y (by simp [hy])
    rw [split] at hz
    split at hz
    · obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hz
      intro z hz'
      simp only [List.mem_cons] at hz'
      rcases hz' with rfl | hz'
      · obtain ⟨s,_,_,_,hle,_,_⟩ := gx.1
        exact ⟨gx.1.halves.2 _ hh, gx.2.half hle _ hh⟩
      · exact ⟨(gt z hz').1.mono, (gt z hz').2⟩
    · obtain ⟨zs',hz',rfl⟩ := List.mem_map.mp hz
      intro z hz''
      simp only [List.mem_cons] at hz''
      rcases hz'' with rfl | hz''
      · exact ⟨gx.1.mono, gx.2⟩
      · exact ih gt zs' hz' z hz''

/-- Soundness of the dyadic descent `tree`. -/
theorem tree_sound (n : ℕ) : ∀ {xs : List Box} {ys : List ℝ},
    (∀ x ∈ xs, Good n x ∧ Lt x) → Fits (fun x y => y ∈ rbox x) xs ys →
    tree n xs = true → Claim ys := by
  induction n with
  | zero => intro xs ys g h t; exact leaf_sound h g t
  | succ n ih =>
    intro xs ys g h t
    simp only [tree, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true] at t
    rcases t with t | ⟨hne, hall⟩
    · exact leaf_sound h (fun x hx => ⟨(g x hx).1.zero, (g x hx).2⟩) t
    obtain ⟨zs,hz,hf⟩ := splitCover (fun x y => y ∈ rbox x)
      (fun x y hy => rbox_halves hy) xs ys h hne
    exact ih (split_mem g zs hz) hf (hall zs hz)

/-! ### Enumeration of light tuples up to permutation -/

theorem exists_min {α : Type} (key : α → ℕ) : ∀ (L : List α), L ≠ [] →
    ∃ e L', L.Perm (e :: L') ∧ ∀ f ∈ L', key e ≤ key f
  | [], h => absurd rfl h
  | [a], _ => ⟨a, [], List.Perm.refl _, by simp⟩
  | a :: b :: t, _ => by
    obtain ⟨e,L',hp,hm⟩ := exists_min key (b :: t) (by simp)
    by_cases hk : key a ≤ key e
    · refine ⟨a, b :: t, List.Perm.refl _, fun f hf => hk.trans ?_⟩
      rcases List.mem_cons.mp (hp.subset hf) with rfl | hf'
      · exact le_rfl
      · exact hm f hf'
    · refine ⟨e, a :: L', (hp.cons a).trans (List.Perm.swap e a L'), ?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf'
      · omega
      · exact hm f hf'

theorem enum_sound : ∀ (n : ℕ) (g acc : List Box), enumerate n g acc = true →
    ∀ L : List (Box × ℝ), L.length = n → (∀ e ∈ L, e.1 ∈ g) →
    ∃ L' : List (Box × ℝ), L'.Perm L ∧ tree 24 (L'.map Prod.fst ++ acc) = true
  | 0, g, acc, h, L, hl, _ => ⟨[], by rw [List.length_eq_zero_iff.mp hl], h⟩
  | n+1, g, acc, h, L, hl, hg => by
    have hne : L ≠ [] := by rintro rfl; simp at hl
    obtain ⟨e,L₀,hp,hm⟩ := exists_min (fun e : Box × ℝ => e.1.1.y) L hne
    simp only [enumerate, List.all_eq_true] at h
    have he : e.1 ∈ g := hg e (hp.symm.subset (List.mem_cons.mpr (Or.inl rfl)))
    have hl₀ : L₀.length = n := by have := hp.length_eq; simp at this; omega
    obtain ⟨L₁,hp₁,ht⟩ := enum_sound n _ _ (h e.1 he) L₀ hl₀ (fun f hf => by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨hg f (hp.symm.subset (List.mem_cons.mpr (Or.inr hf))), hm f hf⟩)
    refine ⟨L₁ ++ [e], ?_, ?_⟩
    · exact (List.perm_append_singleton e L₁).trans ((hp₁.cons e).trans hp.symm)
    · simpa using ht

theorem take6_sub {s : Box} (h : s ∈ pieces.take 6) : s ∈ pieces := List.mem_of_mem_take h

theorem take6_lt : ∀ s ∈ pieces.take 6, s.2.y ≤ 400*2^24 := by decide +kernel

/-- The first six pieces cover `[0, 2/5]`. -/
theorem cover6 {p : ℝ} (hp : p ∈ Icc 0 (2/5)) : ∃ s ∈ pieces.take 6, p ∈ rbox s := by
  obtain ⟨l,u⟩ := hp
  have m : ∀ (a b c a' b' c' : ℕ), (knot a b c, knot a' b' c') ∈ pieces.take 6 →
      (a:ℝ)/1000 ≤ p → p ≤ (a':ℝ)/1000 → ∃ s ∈ pieces.take 6, p ∈ rbox s :=
    fun a b c a' b' c' h h1 h2 => ⟨_, h, by simp only [rbox, ry_knot, mem_Icc]; exact ⟨h1,h2⟩⟩
  have mem : ∀ {s : Box}, s ∈ [(knot 0 160 40, knot 50 120 34), (knot 50 120 34, knot 100 80 22),
      (knot 100 80 22, knot 150 50 15), (knot 150 50 15, knot 200 20 10),
      (knot 200 20 10, knot 250 0 11), (knot 250 0 11, knot 400 0 0)] → s ∈ pieces.take 6 := by
    intro s hs; simpa [pieces, knots] using hs
  by_cases h1 : p ≤ 1/20
  · exact m 0 160 40 50 120 34 (mem (by simp)) (by norm_num; linarith) (by norm_num; linarith)
  by_cases h2 : p ≤ 1/10
  · exact m 50 120 34 100 80 22 (mem (by simp)) (by norm_num; linarith) (by norm_num; linarith)
  by_cases h3 : p ≤ 3/20
  · exact m 100 80 22 150 50 15 (mem (by simp)) (by norm_num; linarith) (by norm_num; linarith)
  by_cases h4 : p ≤ 1/5
  · exact m 150 50 15 200 20 10 (mem (by simp)) (by norm_num; linarith) (by norm_num; linarith)
  by_cases h5 : p ≤ 1/4
  · exact m 200 20 10 250 0 11 (mem (by simp)) (by norm_num; linarith) (by norm_num; linarith)
  · exact m 250 0 11 400 0 0 (mem (by simp)) (by norm_num; linarith) (by norm_num; linarith)

theorem Claim.perm {ys zs : List ℝ} (p : ys.Perm zs) (h : Claim ys) : Claim zs := by
  have e1 : SE ys = SE zs := (p.map _).sum_eq
  have e2 : PE ys = PE zs := (p.map _).sum_eq
  intro w q h1 h2 h3 h4 h5
  have e3 : (ys.map (lightTerm w)).sum = (zs.map (lightTerm w)).sum := (p.map _).sum_eq
  rw [← e3]
  exact h w q h1 h2 (e1 ▸ h3) (e1 ▸ e2 ▸ h4) h5

theorem fits_of_pairs : ∀ L : List (Box × ℝ), (∀ e ∈ L, e.2 ∈ rbox e.1) →
    Fits (fun x y => y ∈ rbox x) (L.map Prod.fst) (L.map Prod.snd)
  | [], _ => .nil
  | e :: L, h => .cons (h e (by simp)) (fits_of_pairs L fun f hf => h f (by simp [hf]))

theorem pairs_of : ∀ ys : List ℝ, (∀ y ∈ ys, y ∈ Icc 0 (2/5)) →
    ∃ L : List (Box × ℝ), L.map Prod.snd = ys ∧ ∀ e ∈ L, e.1 ∈ pieces.take 6 ∧ e.2 ∈ rbox e.1
  | [], _ => ⟨[], rfl, by simp⟩
  | y :: ys, h => by
    obtain ⟨s,hs,hy⟩ := cover6 (h y (by simp))
    obtain ⟨L,hL,hm⟩ := pairs_of ys fun z hz => h z (by simp [hz])
    refine ⟨(s,y) :: L, by simp [hL], ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact ⟨hs, hy⟩
    · exact hm e he'

/-- **Light-vertex cost inequality** (the light-vertex cost check) over the reals.
For at most five light weights `yᵢ ∈ [0, 2/5]`, every `w ∈ [0.78, 2.5]` with
`∑(1-yᵢ)² ≤ w`, and every `q ≤ (w-S)^(3/2) - P` with `7w - q ≤ 27/2`,
`0.46 + q/2 + 0.3 w^(5/2) + ∑ᵢ lightTerm w yᵢ < 7w`. -/
theorem lightCost (ys : List ℝ) (hn : ys.length ≤ 5) (hy : ∀ y ∈ ys, y ∈ Icc 0 (2/5)) :
    Claim ys := by
  obtain ⟨L,hL,hm⟩ := pairs_of ys hy
  have hv : verifyCost ys.length = true := by
    have : ys.length = 0 ∨ ys.length = 1 ∨ ys.length = 2 ∨ ys.length = 3 ∨
      ys.length = 4 ∨ ys.length = 5 := by omega
    rcases this with h|h|h|h|h|h <;> rw [h]
    · exact cost0
    · exact cost1
    · exact cost2
    · exact cost3
    · exact cost4
    · exact cost5
  have hlen : L.length = ys.length := by rw [← hL, List.length_map]
  obtain ⟨L',hp,ht⟩ := enum_sound _ _ [] hv L hlen fun e he => (hm e he).1
  rw [List.append_nil] at ht
  have hm' : ∀ e ∈ L', e.1 ∈ pieces.take 6 ∧ e.2 ∈ rbox e.1 := fun e he => hm e (hp.subset he)
  have hc := tree_sound 24 (fun x hx => by
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      exact ⟨pieces_good _ (take6_sub (hm' e he).1), take6_lt _ (hm' e he).1⟩)
    (fits_of_pairs L' fun e he => (hm' e he).2) ht
  rw [← hL]
  exact hc.perm (hp.map _)

end

end CancellativeFive.Light
