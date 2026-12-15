module

public import Fusible.LargeFirstHeight
public import Fusible.GridPrice
public import Fusible.OrderedOmegaDerivative
public import Fusible.FirstCellGrid
public import Fusible.Counts
public import Fusible.MinimalFailure

@[expose] public section

/-!
# `Big`: rows seed bound, individual walk, joint walk

The gain rows enter as the named
hypothesis structure `GainInput`. No `axiom`, no `sorry`.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.BigRows
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos Digits Ordered Point Word endBit value)
noncomputable section

/-! ## Stage vocabulary -/

/-- Low stage `(i,j)`: exact ordered stage at the base `3/2 − b_(i+2) − b_(i+j+2)`. -/
def LowStage (x : ℚ) (i j : ℕ) : Prop :=
  ∃ b : OmegaBase, b.val = 3/2 - bit (i+2) - bit (i+j+2) ∧ ExactOrderedOmegaDerivative b x

/-- Big: ordered membership at the stage `3/2`. -/
def Big (x : ℚ) : Prop :=
  ∃ b : OmegaBase, b.val = 3/2 ∧ OrderedOmegaDerivative b x

/-! ## Seed bound: three marked intervals of the pure descent -/

private theorem mw_point_height {k : ℕ} {r : Word} (digits : Digits (k::r))
    (short : (k::r).length≤k+1) :
    IsFusible (Point 1 (k::r)) ∧ ¬IsSucc (Point 1 (k::r)) ∧
      hmax (Point 1 (k::r)) =
        if (k::r).length=1 then 2*endBit (k::r)+2
        else endBit (k::r)+k+2-(k::r).length := by
  have laws := Theorem6.level_one_height digits
  have f := laws.1.mpr (by omega)
  exact ⟨f,(laws.2.1.mpr short).2.2,laws.2.2 f⟩

private def mwTail (s : Finset ℕ) : Word := s.toList.mergeSort

private theorem mwTail_ordered (s : Finset ℕ) : Ordered (mwTail s) := by
  have p : List.Pairwise (· ≤ ·) (mwTail s) :=
    List.pairwise_mergeSort' (· ≤ ·) s.toList
  have n : List.Pairwise (· ≠ ·) (mwTail s) :=
    (List.mergeSort_perm _ _).nodup_iff.mpr s.nodup_toList
  exact (p.and n).imp (fun h => lt_of_le_of_ne h.1 h.2)

private theorem mem_mwTail (s : Finset ℕ) (j : ℕ) : j∈mwTail s ↔ j∈s := by
  simp [mwTail]

private theorem mwTail_length (s : Finset ℕ) : (mwTail s).length=s.card := by
  simp [mwTail]

private theorem mwTail_toFinset (s : Finset ℕ) : (mwTail s).toFinset=s := by
  ext j
  simpa using mem_mwTail s j

/-- The marked level-one words of LargeFirstHeight (there private), with the
extra lower bound `2 − b_(a−1) < x`: the marks lie in the open interval. -/
theorem marked_words {a M : ℕ} (a1 : 0<a) (aM : a≤M)
    {y : ℚ} (top : (2:ℚ)-bit a≤y) :
    ∃ marks : Finset ℚ, marks.card=(M-a).choose a ∧
      ∀ x∈marks, IsFusible x ∧ ¬IsSucc x ∧ 1<x ∧ x≤y ∧ EnxLimit.Grid x M ∧
        (2:ℚ)-bit (a-1)<x := by
  classical
  let choices := (Finset.Ioc a M).powersetCard a
  let encode := fun s : Finset ℕ => Point 1 (a::(mwTail s))
  have bounds : ∀ s∈choices, ∀ j∈(mwTail s), a<j ∧ j≤M := by
    intro s hs j hj
    exact Finset.mem_Ioc.mp ((Finset.mem_powersetCard.mp hs).1 ((mem_mwTail s j).mp hj))
  have digits : ∀ s∈choices, Digits (a::(mwTail s)) := by
    intro s hs
    refine ⟨List.pairwise_cons.mpr ⟨fun j hj => (bounds s hs j hj).1,mwTail_ordered s⟩,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · exact a1
    · exact a1.trans (bounds s hs j mem).1
  have injective : Set.InjOn encode choices := by
    intro s hs t ht eq
    have values : value (a::(mwTail s))=value (a::(mwTail t)) := by
      dsimp only [encode,Point] at eq
      linarith
    have same := Theorem6.value_injective (digits s hs).1 (digits t ht).1 values
    have tails : (mwTail s)=(mwTail t) := (List.cons.inj same).2
    simpa only [mwTail_toFinset] using congrArg List.toFinset tails
  refine ⟨choices.image encode,?_,?_⟩
  · rw [Finset.card_image_iff.mpr injective,Finset.card_powersetCard,Nat.card_Ioc]
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
    have wd := digits s hs
    have length : (a::(mwTail s)).length≤a+1 := by
      rw [List.length_cons,mwTail_length,(Finset.mem_powersetCard.mp hs).2]
    have height := mw_point_height wd length
    have low : 1<encode s := by
      have h := Theorem6.value_lt wd.1 wd.2
      norm_num [bit] at h
      dsimp only [encode,Point]
      norm_num
      linarith
    have high : encode s≤y := by
      have h := Theorem6.value_nonneg (mwTail s)
      dsimp only [encode,Point]
      rw [Theorem6.value_cons]
      rw [show ((1:ℕ):ℚ)+1=2 by norm_num]
      linarith
    have above : (2:ℚ)-bit (a-1)<encode s := by
      have h := Theorem6.value_lt wd.1 (k:=a-1) (by
        intro i hi
        rcases List.mem_cons.mp hi with rfl|mem
        · omega
        · have := (bounds s hs i mem).1
          omega)
      dsimp only [encode,Point]
      rw [show ((1:ℕ):ℚ)+1=2 by norm_num]
      linarith
    have gd : EnxLimit.Grid (value (a::(mwTail s))) M := Theorem6.value_grid (by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|mem
      · exact aM
      · exact (bounds s hs j mem).2)
    have gTwo : EnxLimit.Grid (2:ℚ) M :=
      gUp (n:=0) ⟨2,by norm_num⟩ (Nat.zero_le M)
    refine ⟨height.1,height.2.1,low,high,?_,above⟩
    convert gSub gTwo gd using 1
    unfold encode Point
    norm_num

/-- A walk never departs from more limits than its duration. -/
theorem itin_lim_le {C : ℕ} {y : ℚ} {n d j l : ℕ}
    (w : CellItinerary C y n d j l) : l ≤ d := by
  induction w <;> omega

/-- The walk visits every occupied limit `z` above the gate that lies on its
initial grid. Precision at the visit exceeds the initial precision by at least
the number of marked limits strictly between `z` and the start; the remaining
duration is at most the original one. This is the "marked points cannot be
skipped" step with precision tracked. -/
theorem walk_visit {C : ℕ} (hC : 1 ≤ C) {y : ℚ} {n d j l : ℕ}
    (walk : CellItinerary C y n d j l) {z : ℚ} (fz : IsFusible z) (nz : ¬ IsSucc z)
    (zlo : (C:ℚ)-1 < z) :
    z ≤ y → EnxLimit.Grid z (hmax y+n+1) → ∀ marks : Finset ℚ,
      (∀ a ∈ marks, IsFusible a ∧ ¬ IsSucc a ∧ z < a ∧ a ≤ y ∧
        EnxLimit.Grid a (hmax y+n+1)) →
      ∃ n' d' l', CellItinerary C z n' d' j l' ∧ d' ≤ d ∧
        hmax y+n+1+marks.card ≤ hmax z+n'+1 := by
  classical
  induction walk with
  | gate m =>
    intro zy _ _ _
    exfalso
    linarith
  | @succ b m d j l fb lo tail rec =>
    intro zy gz marks ok
    have ne : z ≠ S b := fun e => nz ⟨b, fb, e⟩
    have zb : z ≤ b := by
      by_contra! bad
      exact (succ_eq fb).2 z fz ⟨bad, lt_of_le_of_ne zy ne⟩
    have h : hmax (S b) = hmax b+1 := hmax_succ fb
    have e : hmax (S b)+m+1 = hmax b+(m+1)+1 := by omega
    rw [e] at gz ok ⊢
    obtain ⟨n',d',l',w,dd,pp⟩ := rec zb gz marks (by
      intro a ha
      obtain ⟨fa,ns,lo',hi,grid⟩ := ok a ha
      have ne' : a ≠ S b := fun e => ns ⟨b, fb, e⟩
      have ab : a ≤ b := by
        by_contra! bad
        exact (succ_eq fb).2 a fa ⟨bad,lt_of_le_of_ne hi ne'⟩
      exact ⟨fa,ns,lo',ab,grid⟩)
    exact ⟨n',d',l',w,by omega,pp⟩
  | @lim y m d j l fy ns lo tail rec =>
    intro zy gz marks ok
    rcases zy.eq_or_lt with ezy | zlt
    · subst ezy
      have empty : marks.card = 0 := Finset.card_eq_zero.mpr
        (Finset.eq_empty_iff_forall_notMem.mpr fun a ha => by
          obtain ⟨_,_,h1,h2,_⟩ := ok a ha
          linarith)
      exact ⟨m,d+1,l+1,.lim fy ns lo tail,le_rfl,by omega⟩
    · have gy : EnxLimit.Grid y (hmax y+m+1) := Splits.gridF fy (by omega)
      have c1 : (1:ℚ) ≤ C := by exact_mod_cast hC
      have pos : 0 < y := by
        have := Theorem6.bit_pos (hmax y+m+1)
        change (C:ℚ)-1 ≤ y-bit (hmax y+m+1) at lo
        linarith
      have fb := limit_sub_grid fy pos ns gy
      have hm := sub_grid_unit_height fy m fb
      change hmax y+m+1 ≤ hmax (y-bit (hmax y+m+1)) at hm
      have space := gStep gz gy zlt
      change z+bit (hmax y+m+1) ≤ y at space
      obtain ⟨n',d',l',w,dd,pp⟩ := rec (by linarith) (gUp gz (by omega)) (marks.erase y) (by
        intro a ha
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ha
        obtain ⟨fa,non,lo',le,ga⟩ := ok a mem
        have sp := gStep ga gy (lt_of_le_of_ne le ne)
        change a+bit (hmax y+m+1) ≤ y at sp
        exact ⟨fa,non,lo',by linarith,gUp ga (by omega)⟩)
      have card := Finset.pred_card_le_card_erase (s := marks) (a := y)
      exact ⟨n',d',l',w,by omega,by omega⟩

/-- `c^k ≤ C(n,k)` whenever `c·k ≤ n` (the product formula bound `(n/k)^k`). -/
theorem pow_le_choose_of_mul_le (c : ℕ) : ∀ (k n : ℕ), c*k ≤ n → c^k ≤ n.choose k := by
  intro k
  induction k with
  | zero => intro n _; simp
  | succ k rec =>
    intro n hn
    rcases Nat.eq_zero_or_pos c with c0 | cpos
    · subst c0; simp
    obtain ⟨n', rfl⟩ : ∃ n', n = n'+1 := Nat.exists_eq_succ_of_ne_zero (by
      intro h0; subst h0; have : 0 < c*(k+1) := by positivity
      omega)
    have ih := rec n' (by nlinarith)
    have key := Nat.add_one_mul_choose_eq n' k
    -- (n'+1) * C(n',k) = C(n'+1,k+1) * (k+1)
    have lhs : c^(k+1)*(k+1) ≤ (n'+1)*n'.choose k := by
      rw [pow_succ, mul_assoc]
      rw [mul_comm]
      exact Nat.mul_le_mul (by linarith) ih
    rw [key] at lhs
    exact Nat.le_of_mul_le_mul_right lhs (Nat.succ_pos k)

private theorem dp2_eq (k : ℕ) : Dp 2 k = 2 - bit k := by
  unfold Dp bit; norm_num

private theorem dp2_grid (k : ℕ) : EnxLimit.Grid (Dp 2 k) k :=
  gSub (gUp (n:=0) ⟨2,by norm_num⟩ (Nat.zero_le _)) (gPow _ _ le_rfl)

private theorem dp2_height (k : ℕ) : hmax (Dp 2 k) = 2*k+2 := by
  rw [dp2_eq]; exact lemmaH_pow k

/-- One marked interval: from a walk position at or above `2 − b_k`, the walk
reaches `2 − b_(k−1)` with precision raised by `C(L−k, k)`. -/
theorem interval_step {y : ℚ} {n d j l k : ℕ} (walk : CellItinerary 2 y n d j l)
    (k2 : 2 ≤ k) (kL : k ≤ hmax y+n+1) (top : 2 - bit k ≤ y) :
    ∃ n' d' l', CellItinerary 2 (Dp 2 (k-1)) n' d' j l' ∧ d' ≤ d ∧
      hmax y+n+1+(hmax y+n+1-k).choose k ≤ hmax (Dp 2 (k-1))+n'+1 := by
  obtain ⟨marks,card,ok⟩ := marked_words (a:=k) (M:=hmax y+n+1) (by omega) kL top
  have fz : IsFusible (Dp 2 (k-1)) := dp_fusible (by decide) _
  have hz := dp2_height (k-1)
  have nz : ¬ IsSucc (Dp 2 (k-1)) :=
    RunLow32.not_succ_of_grid (q:=hmax (Dp 2 (k-1))-1) (by omega)
      (gUp (dp2_grid (k-1)) (by omega))
  have z1 : (1:ℚ) < Dp 2 (k-1) := by
    have h := Theorem6.bit_lt (show 0<k-1 by omega)
    rw [show bit 0=(1:ℚ) by norm_num [bit]] at h
    rw [dp2_eq]
    linarith
  have zy : Dp 2 (k-1) ≤ y := by
    have h := Theorem6.bit_lt (show k-1<k by omega)
    rw [dp2_eq]
    linarith
  have r := walk_visit (C:=2) (by decide) walk fz nz (by push_cast; linarith) zy
    (gUp (dp2_grid (k-1)) (by omega)) marks (by
      intro a ha
      obtain ⟨fa,na,_,ay,ga,za⟩ := ok a ha
      exact ⟨fa,na,by rw [dp2_eq]; exact za,ay,ga⟩)
  rw [card] at r
  exact r

/-- **Seed bound, pure part.** `h(3 − b_M) ≥ 2^(15(M−2))` for `M ≥ 6` under IH. -/
theorem seed_pure_height {P : ℚ} (ih : IH P) {M : ℕ} (hM : 6 ≤ M) (below : Dp 3 M < P) :
    2^(15*(M-2)) ≤ hmax (Dp 3 M) := by
  have fy : IsFusible (Dp 2 M) := dp_fusible (by decide) M
  have hy := dp2_height M
  have y1 : ((2:ℕ):ℚ)-1 ≤ Dp 2 M := by
    have h := Theorem6.bit_lt (show 0<M by omega)
    rw [show bit 0=(1:ℚ) by norm_num [bit]] at h
    rw [dp2_eq]
    push_cast
    linarith
  obtain ⟨d,j,l,walk⟩ := counted_itinerary (C:=2) (by decide) fy y1 0
  -- first interval, k = M, initial precision 2M+3
  obtain ⟨n1,d1,l1,w₁,dd1,p1⟩ := interval_step walk (k:=M) (by omega)
    (by rw [hy]; omega) (by rw [dp2_eq])
  rw [hy, show 2*M+2+0+1-M = M+3 by omega, show M+3 = M+3 from rfl,
    Nat.choose_symm_add] at p1
  have num := CountRows.big_numerics (l:=2) hM le_rfl (by omega)
  -- second interval, k = M-1
  obtain ⟨n2,d2,l2,w₂,dd2,p2⟩ := interval_step w₁ (k:=M-1) (by omega)
    (by omega) (by rw [dp2_eq])
  have c2 : 13^(M-1) ≤ (hmax (Dp 2 (M-1))+n1+1-(M-1)).choose (M-1) :=
    pow_le_choose_of_mul_le 13 _ _ (by omega)
  -- third interval, k = M-2: count its marks on the remaining walk
  obtain ⟨marks,card,ok⟩ := marked_words (a:=M-1-1)
    (M:=hmax (Dp 2 (M-1-1))+n2+1) (by omega) (by omega) (y:=Dp 2 (M-1-1)) (by rw [dp2_eq])
  have visits := marked_limit_count (by decide : 1≤2) w₂ marks (by
    intro a ha
    obtain ⟨fa,na,a1,ay,ga,_⟩ := ok a ha
    exact ⟨fa,na,by push_cast; linarith,ay,ga⟩)
  have c3 : (2^15)^(M-1-1) ≤
      (hmax (Dp 2 (M-1-1))+n2+1-(M-1-1)).choose (M-1-1) :=
    pow_le_choose_of_mul_le (2^15) _ _ (by
      have := num.2.1
      omega)
  have e3 : (2:ℕ)^(15*(M-2)) = (2^15)^(M-1-1) := by
    rw [← pow_mul]; congr 1
  have dur := itin_lim_le w₂
  -- duration prices the pure cell 3 − b_M
  have path := walk.to_drop (by decide : 1≤2)
  have ceq : cellR (Dp 2 M) 0 = Dp 3 M := by unfold cellR Dp; push_cast; ring
  rw [ceq] at path
  have price := (priceC (by norm_num : (1:ℚ)≤2) path ih (dp_fusible (by decide) _) below).2
  rw [e3]
  omega

/-- **Seed bound**. With `M = h(v)+1+n ≥ 6`, the bottom
reference `R₀ = v+1−b_M` is a pure cell of precision at least M, and for every
occupied `R` with `R₀ ≤ R < v+1` below P:
`h(R) ≥ h(R₀) ≥ 2^(15(M−2)) ≥ 2^(6M+1)`. -/
theorem seed {P v R : ℚ} {n : ℕ} (ih : IH P) (fv : IsFusible v) (v2 : 2 < v)
    (hM : 6 ≤ hmax v+n+1) (r0P : v+1-bit (hmax v+n+1) < P)
    (fR : IsFusible R) (lo : v+1-bit (hmax v+n+1) ≤ R) (hi : R < v+1) (RP : R < P) :
    hmax (v+1-bit (hmax v+n+1)) ≤ hmax R ∧
      2^(15*(hmax v+n+1-2)) ≤ hmax (v+1-bit (hmax v+n+1)) ∧
      2^(6*(hmax v+n+1)+1) ≤ 2^(15*(hmax v+n+1-2)) := by
  have head := bottom_ref_head fv (by linarith) n
  simp only at head
  obtain ⟨eq, _, qle⟩ := head
  set M := hmax v+n+1 with hMdef
  have bM : bit M ≤ 1 := by
    have := Theorem6.bit_lt (show 0<M by omega)
    rw [show bit 0=(1:ℚ) by norm_num [bit]] at this
    linarith
  set R0 := v+1-bit M with hR0
  have R01 : (1:ℚ) ≤ R0 := by rw [hR0]; linarith
  have fb : IsFusible (base R0) := (base_spec R01).1
  have gW : EnxLimit.Grid (Dp 3 M) M :=
    gSub (gUp (n:=0) ⟨3,by norm_num⟩ (Nat.zero_le _)) (gPow _ _ le_rfl)
  have eW : Dp 3 M = 3 - bit M := by unfold Dp bit; norm_num
  have WR : Dp 3 M ≤ R0 := by rw [eW, hR0]; linarith
  have pure := (pure_grid_price ih fb (idx R0) (dp_fusible (by decide) M)
    (by rw [eW]; linarith) (by rw [← eq]; exact WR) (by rw [← eq]; exact r0P)
    (gUp gW qle)).1
  rw [← eq] at pure
  have big := seed_pure_height ih hM (WR.trans_lt r0P)
  have gR0 : EnxLimit.Grid R0 M :=
    gSub (gAdd (Splits.gridF fv (by omega)) (gOne M)) (gPow _ _ le_rfl)
  have lift : hmax R0 ≤ hmax R := by
    rcases lo.eq_or_lt with e | lt
    · rw [e]
    · exact (right_grid_gain ih R01 gR0 fR lt (by rw [hR0]; linarith) RP).le
  have num := CountRows.big_numerics (l:=2) hM le_rfl (by omega)
  exact ⟨lift, pure.trans' big, num.2.2.2.2⟩

/-! ## Gain hypotheses assembled by `gain_input` in `Gain2` -/

/-- The stage arithmetic of the gain rows, below a fixed parent P.
* `variable_gain`: Variable gain.
* `low_price`, `stage_step`: Low price.
* `finite_height`: Finite height.
* `derivative_height`: Derivative height, for the
  finite stages `(0,j)` (exact finite derivative j). -/
structure GainInput (P : ℚ) : Prop where
  variable_gain : ∀ (x : ℚ) (k B : ℕ), 1 ≤ x → IsFusible x → EnxLimit.Grid x k →
    IsFusible (x + bit (k+1)) → x + bit (k+1) < P → 1 ≤ B → B*k + B^3 ≤ hmax x →
    hmax x + B ≤ hmax (x + bit (k+1))
  low_price : ∀ (x : ℚ) (i j k : ℕ), LowStage x i j → 2 < x → x < P → LeastGrid x k →
    i+j+1 ≤ k ∧ hmax x ≤ (i+3)*(k+4)
  stage_step : ∀ (x : ℚ) (i j k m : ℕ), LowStage x i j → 2 < x → x < P →
    LeastGrid x k → k < m → IsFusible (x - bit m) → 2 < x - bit m →
    (0 < j → LowStage (x - bit m) i (j-1)) ∧
    (j = 0 → 0 < i → ∃ j', j' ≤ m ∧ LowStage (x - bit m) (i-1) j') ∧
    (i = 0 → j = 0 → ¬ InfiniteLeftRank (x - bit m))
  finite_height : ∀ (x : ℚ) (k : ℕ), 2 ≤ x → x < P → IsFusible x →
    ¬ InfiniteLeftRank x → LeastGrid x k → hmax x ≤ 2*k+2
  derivative_height : ∀ (x : ℚ) (j k : ℕ), 2 < x → x < P → LowStage x 0 j →
    LeastGrid x k → hmax x ≤ 2*k+j+5

/-! ## Individual walk: inequality (6) -/

theorem two_pow_ge (i : ℕ) : i+2 ≤ 2^(i+1) := by
  induction i with
  | zero => norm_num
  | succ i ih => rw [pow_succ]; omega

theorem two_pow_ge' {i : ℕ} (hi : 1 ≤ i) : i+3 ≤ 2^(i+1) := by
  induction i, hi using Nat.le_induction with
  | base => norm_num
  | succ i _ ih => rw [pow_succ]; omega

/-- Reading one `1` of θ: the threshold gains one column. -/
private theorem inv_one {B K h h' : ℕ} (inv : B*K + B^3 ≤ h) (g : h + B ≤ h') :
    B*(K+1) + B^3 ≤ h' := by
  rw [mul_add, mul_one]; omega

/-- A reset `(i,0) → (i−1,j')` with `j' ≤ c+1` is paid by halving B. -/
private theorem inv_reset {b c j' h : ℕ} (hj : j' ≤ c+1)
    (inv : (b*2)*(c+0+4) + (b*2)^3 ≤ h) : b*(c+1+j'+4) + b^3 ≤ h := by
  have h1 : b*(c+1+j'+4) ≤ b*(2*(c+4)) := Nat.mul_le_mul_left _ (by omega)
  have h2 : (b*2)^3 = 8*b^3 := by ring
  have h3 : (b*2)*(c+0+4) = b*(2*(c+4)) := by ring
  omega

/-- The θ-reading walk on the actual points. Columns run from H to
N; `ref c` is r truncated at column c, `roof c` the upper endpoint of F on the
current grid. -/
structure IndividualWalk (P R r F V : ℚ) (H N : ℕ) (ref roof : ℕ → ℚ)
    (one : ℕ → Prop) : Prop where
  HN : H ≤ N
  ref_H : ref H = R
  ref_N : ref N = r
  roof_H : roof H = V
  roof_N : roof N = F + bit N
  /-- "The reference prefixes are occupied by rounding r". -/
  ref_occ : ∀ c, H ≤ c → c ≤ N → IsFusible (ref c) ∧ 1 ≤ ref c ∧ EnxLimit.Grid (ref c) c
  ref_lt : ∀ c, H ≤ c → c < N → ref c + bit (c+1) < P
  /-- "For a one the upper endpoint stays fixed". -/
  bit_one : ∀ c, H ≤ c → c < N → one c →
    ref (c+1) = ref c + bit (c+1) ∧ roof (c+1) = roof c
  /-- "A zero lowers the F roof by a half tick". -/
  bit_zero : ∀ c, H ≤ c → c < N → ¬ one c →
    ref (c+1) = ref c ∧ roof (c+1) = roof c - bit (c+1)
  /-- "The roofs stay infinite by rounding F+ε upwards". -/
  roof_inf : ∀ c, H ≤ c → c ≤ N → InfiniteLeftRank (roof c)
  roof_range : ∀ c, H ≤ c → c ≤ N → 2 < roof c ∧ roof c < P
  roof_grid : ∀ c, H ≤ c → c ≤ N → ∃ k, k ≤ c ∧ LeastGrid (roof c) k
  /-- "The last roof is aligned at N−1 and F is one finer tick below it". -/
  roof_N_grid : ∃ k, k < N ∧ LeastGrid (roof N) k
  F_fus : IsFusible F
  F_range : 2 < F ∧ F < P
  F_grid : LeastGrid F N

/-- The reverse of (6) persists while reading θ. -/
theorem individual_walk {P R r F V : ℚ} {H N : ℕ} {ref roof : ℕ → ℚ} {one : ℕ → Prop}
    (gain : GainInput P) (w : IndividualWalk P R r F V H N ref roof one) {i j : ℕ}
    (stage : LowStage V i j) (rev : 2^(i+1)*(H+j+4) + (2^(i+1))^3 ≤ hmax R) :
    ∀ c, H ≤ c → c ≤ N → ∃ i j, LowStage (roof c) i j ∧
      2^(i+1)*(c+j+4) + (2^(i+1))^3 ≤ hmax (ref c) := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => intro _; exact ⟨i, j, w.roof_H ▸ stage, w.ref_H ▸ rev⟩
  | succ c hc rec =>
    intro cN
    obtain ⟨i, j, st, inv⟩ := rec (by omega)
    by_cases b : one c
    · obtain ⟨er, eu⟩ := w.bit_one c hc (by omega) b
      obtain ⟨fr, r1, gr⟩ := w.ref_occ c hc (by omega)
      have fr' := (w.ref_occ (c+1) (by omega) cN).1
      rw [er] at fr'
      have g := gain.variable_gain (ref c) c (2^(i+1)) r1 fr gr fr' (w.ref_lt c hc (by omega))
        Nat.one_le_two_pow (by
          have := Nat.mul_le_mul_left (2^(i+1)) (show c ≤ c+j+4 by omega)
          omega)
      rw [← er] at g
      refine ⟨i, j, eu ▸ st, ?_⟩
      have := inv_one inv g
      rwa [show c+j+4+1 = c+1+j+4 by omega] at this
    · obtain ⟨er, eu⟩ := w.bit_zero c hc (by omega) b
      obtain ⟨k, kc, lg⟩ := w.roof_grid c hc (by omega)
      have rr := w.roof_range c hc (by omega)
      have rr' := w.roof_range (c+1) (by omega) cN
      have inf' := w.roof_inf (c+1) (by omega) cN
      rw [eu] at rr' inf'
      have step := gain.stage_step (roof c) i j k (c+1) st rr.1 rr.2 lg (by omega)
        (inf' 0) rr'.1
      rw [← eu] at step
      rw [er]
      rcases Nat.eq_zero_or_pos j with j0 | jpos
      · rcases Nat.eq_zero_or_pos i with i0 | ipos
        · exact absurd (eu ▸ inf') (step.2.2 i0 j0)
        · obtain ⟨j', hj', st'⟩ := step.2.1 j0 ipos
          refine ⟨i-1, j', st', ?_⟩
          rw [show i-1+1 = i by omega]
          apply inv_reset hj'
          rw [← pow_succ, show i+1 = i+1 from rfl]
          rwa [j0] at inv
      · refine ⟨i, j-1, step.1 jpos, ?_⟩
        rwa [show c+1+(j-1)+4 = c+j+4 by omega]

/-- **Individual walk, inequality (6)**. Under strict
failure `h(r) < h(F)`, if V is of low stage `(i,j)` then
`h(R) < B_i(H+j+4) + B_i³` with `B_i = 2^(i+1)`. -/
theorem individual {P R r F V : ℚ} {H N : ℕ} {ref roof : ℕ → ℚ} {one : ℕ → Prop}
    (gain : GainInput P) (w : IndividualWalk P R r F V H N ref roof one) {i j : ℕ}
    (stage : LowStage V i j) (loss : hmax r < hmax F) :
    hmax R < 2^(i+1)*(H+j+4) + (2^(i+1))^3 := by
  by_contra! rev
  obtain ⟨i, j, st, inv⟩ := individual_walk gain w stage rev N w.HN le_rfl
  rw [w.ref_N] at inv
  obtain ⟨k, kN, lg⟩ := w.roof_N_grid
  have rr := w.roof_range N w.HN le_rfl
  have eF : roof N - bit N = F := by rw [w.roof_N]; ring
  have step := gain.stage_step (roof N) i j k N st rr.1 rr.2 lg kN
    (by rw [eF]; exact w.F_fus) (by rw [eF]; exact w.F_range.1)
  rw [eF] at step
  have Bpos : 0 < 2^(i+1) := Nat.two_pow_pos _
  have cube : 0 ≤ (2^(i+1))^3 := Nat.zero_le _
  have bound : hmax F ≤ 2^(i+1)*(N+j+4) := by
    rcases Nat.eq_zero_or_pos j with j0 | jpos
    · rcases Nat.eq_zero_or_pos i with i0 | ipos
      · have := gain.finite_height F N w.F_range.1.le w.F_range.2 w.F_fus
          (step.2.2 i0 j0) w.F_grid
        subst i0; subst j0; norm_num; omega
      · obtain ⟨j', _, st'⟩ := step.2.1 j0 ipos
        have h := (gain.low_price F (i-1) j' N st' w.F_range.1 w.F_range.2 w.F_grid).2
        have := two_pow_ge i
        have m := Nat.mul_le_mul this (show N+4 ≤ N+j+4 by omega)
        rw [show i-1+3 = i+2 by omega] at h
        omega
    · have st' := step.1 jpos
      rcases Nat.eq_zero_or_pos i with i0 | ipos
      · subst i0
        have := gain.derivative_height F (j-1) N w.F_range.1 w.F_range.2 st' w.F_grid
        norm_num; omega
      · have h := (gain.low_price F i (j-1) N st' w.F_range.1 w.F_range.2 w.F_grid).2
        have m := Nat.mul_le_mul (two_pow_ge' ipos) (show N+4 ≤ N+j+4 by omega)
        omega
  omega

/-- The numeric guard: with initial indices `i+j+1 ≤ l`,
`H ≤ 2l+2`, `l ≤ 5M−12` and the seed bound, (6) is impossible. -/
theorem individual_guard {R : ℚ} {H M l i j : ℕ} (hM : 6 ≤ M) (l2 : 2 ≤ l)
    (guard : l ≤ 5*M-12) (ij : i+j+1 ≤ l) (Hl : H ≤ 2*l+2)
    (seedR : 2^(15*(M-2)) ≤ hmax R) (six : hmax R < 2^(i+1)*(H+j+4) + (2^(i+1))^3) :
    False := by
  have num := CountRows.big_numerics hM l2 guard
  have b : 2^(i+1) ≤ 2^l := Nat.pow_le_pow_right (by norm_num) (by omega)
  have m1 := Nat.mul_le_mul b (show H+j+4 ≤ 3*l+5 by omega)
  have m2 : (2^(i+1))^3 ≤ 2^(3*l) := by
    rw [mul_comm 3 l, pow_mul]; exact Nat.pow_le_pow_left b 3
  omega

/-- Facts used to turn "not low" into "Big".
* `split`: an infinite point above 2 below P is Big or of some low stage
  (the small-stage bases below 3/2 are exactly `3/2 − b_(i+2) − b_(i+j+2)`).
* `transfer`: Big V gives Big R by fusion through the strict window at `P₀`
  or the pure bottom `R₀`. -/
structure StageFacts (P V R : ℚ) : Prop where
  split : ∀ x : ℚ, InfiniteLeftRank x → 2 < x → x < P → Big x ∨ ∃ i j, LowStage x i j
  transfer : Big V → Big R

/-- **Individual walk**: Low V and loss give (6); hence under
`l ≤ 5M−12` both V and R are Big. The low-stage price at V's own
grid `l` supplies `i+j+1 ≤ l`. -/
theorem individual_big {P R r F V : ℚ} {H N M l : ℕ} {ref roof : ℕ → ℚ}
    {one : ℕ → Prop} (gain : GainInput P) (w : IndividualWalk P R r F V H N ref roof one)
    (facts : StageFacts P V R) (loss : hmax r < hmax F)
    (hM : 6 ≤ M) (l2 : 2 ≤ l) (guard : l ≤ 5*M-12) (Hl : H ≤ 2*l+2)
    (Vgrid : ∃ k, k ≤ l ∧ LeastGrid V k)
    (seedR : 2^(15*(M-2)) ≤ hmax R) : Big V ∧ Big R := by
  have rr := w.roof_range H le_rfl w.HN
  have inf := w.roof_inf H le_rfl w.HN
  rw [w.roof_H] at rr inf
  have bigV : Big V := by
    rcases facts.split V inf rr.1 rr.2 with big | ⟨i, j, st⟩
    · exact big
    · exfalso
      obtain ⟨k, kl, lg⟩ := Vgrid
      have ij := (gain.low_price V i j k st rr.1 rr.2 lg).1
      exact individual_guard hM l2 guard (by omega) Hl seedR (individual gain w st loss)
  exact ⟨bigV, facts.transfer bigV⟩

/-! ### On the actual failed pair -/

/-- (6) on a `Failed` tuple: the loss is the pair's own `loss` at
`r = ref P v n`, IH its own `ih`. -/
theorem individual_of_failed {C : ℕ} {P v F g : ℚ} {n : ℕ}
    (h : MinimalFailure.Failed C P v F g n) {R V : ℚ} {H N : ℕ} {ref' roof : ℕ → ℚ}
    {one : ℕ → Prop} (gain : GainInput P)
    (w : IndividualWalk P R (ref P v n) F V H N ref' roof one) {i j : ℕ}
    (stage : LowStage V i j) : hmax R < 2^(i+1)*(H+j+4) + (2^(i+1))^3 :=
  individual gain w stage h.loss

/-- Seed bound on a `Failed` tuple, with its own IH. -/
theorem seed_of_failed {C : ℕ} {P v F g : ℚ} {n : ℕ}
    (h : MinimalFailure.Failed C P v F g n) {R : ℚ} (fv : IsFusible v) (v2 : 2 < v)
    (hM : 6 ≤ hmax v+n+1) (r0P : v+1-bit (hmax v+n+1) < P)
    (fR : IsFusible R) (lo : v+1-bit (hmax v+n+1) ≤ R) (hi : R < v+1) (RP : R < P) :
    2^(15*(hmax v+n+1-2)) ≤ hmax R ∧ 2^(6*(hmax v+n+1)+1) ≤ hmax R := by
  obtain ⟨a, b, c⟩ := seed h.ih fv v2 hM r0P fR lo hi RP
  exact ⟨b.trans a, c.trans (b.trans a)⟩

/-! ## Joint walk -/

/-- **Invariant core of the joint test**. `hp` is the prefix
height, `β` the exponent `i_g+i_F+1+φ`, `K = k+j_g+j_F+5+e_k`, `z` the sum bit
and `a` the number of resets at the step. -/
theorem joint_core {k0 Hm : ℕ} (hk : k0 ≤ Hm) (hp K β z : ℕ → ℕ)
    (step : ∀ k, k0 ≤ k → k < Hm →
      (∀ B, 1 ≤ B → B*k + B^3 ≤ hp k → hp k + B*z k ≤ hp (k+1)) ∧ k+5 ≤ K k ∧
      ∃ a, a ≤ 2 ∧ β (k+1) + a ≤ β k ∧ K (k+1) ≤ K k + z k + a*(k+2))
    (start : 2^(β k0)*K k0 + (2^(β k0))^3 ≤ hp k0) :
    2^(β Hm)*K Hm + (2^(β Hm))^3 ≤ hp Hm := by
  suffices ∀ k, k0 ≤ k → k ≤ Hm → 2^(β k)*K k + (2^(β k))^3 ≤ hp k from this Hm hk le_rfl
  intro k hk0
  induction k, hk0 using Nat.le_induction with
  | base => intro _; exact start
  | succ k hk0 rec =>
    intro kH
    have inv := rec (by omega)
    obtain ⟨gain, K5, a, a2, hβ, hK⟩ := step k hk0 (by omega)
    set B := 2^(β k)
    set B' := 2^(β (k+1))
    have hB' : B' * 2^a ≤ B := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) hβ
    have hKa : K (k+1) ≤ 2^a*(K k + z k) := by
      interval_cases a <;> simp at hK ⊢ <;> omega
    have e1 : B'*K (k+1) ≤ B'*(2^a*(K k + z k)) := Nat.mul_le_mul_left _ hKa
    have e2 : B'*(2^a*(K k + z k)) ≤ B*(K k + z k) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hB'
    have B'B : B' ≤ B := le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)) hB'
    have e3 : B'^3 ≤ B^3 := Nat.pow_le_pow_left B'B 3
    have g := gain B Nat.one_le_two_pow (by
      have := Nat.mul_le_mul_left B (show k ≤ K k by omega)
      omega)
    have e4 : B*(K k + z k) = B*K k + B*z k := mul_add _ _ _
    omega

/-- How one operand side moves at a column:
a one keeps the stage; a zero decrements j, or resets (`i` drops, the new
`j' ≤ k+1`). The g side carries the flag φ inside its `i`, so its
infinite-to-finite transition (`φ,i_g → 0`, `j_g = l+1`) is a reset. -/
def SideStep (x i j i' j' k : ℕ) : Prop :=
  (x = 1 ∧ i' = i ∧ j' = j) ∨ (x = 0 ∧ 0 < j ∧ i' = i ∧ j'+1 = j) ∨
    (x = 0 ∧ i' < i ∧ j' ≤ k+1)

/-- The bookkeeping of one column: with the carry identity
`x+y+e_(k+1) = z+2e_k`, ordinary decrements give `ΔK = z+e_k−1 ≤ z`; each
reset adds at most `k+2` and lowers β. -/
theorem joint_column {x y z e e' iF jF iF' jF' iG jG iG' jG' k : ℕ}
    (carry : x+y+e' = z+2*e) (e1 : e ≤ 1)
    (sF : SideStep x iF jF iF' jF' k) (sG : SideStep y iG jG iG' jG' k) :
    ∃ a, a ≤ 2 ∧ (iG'+iF'+1) + a ≤ iG+iF+1 ∧
      k+1+jG'+jF'+5+e' ≤ (k+jG+jF+5+e) + z + a*(k+2) := by
  unfold SideStep at sF sG
  rcases sF with ⟨h1,h2,h3⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3⟩ <;>
  rcases sG with ⟨g1,g2,g3⟩|⟨g1,g2,g3,g4⟩|⟨g1,g2,g3⟩
  all_goals first
    | exact ⟨0, by omega, by omega, by omega⟩
    | exact ⟨1, by omega, by omega, by omega⟩
    | exact ⟨2, by omega, by omega, by omega⟩

/-- The joint walk on the actual points. Columns `k0..Hm` with
`Hm = H−1`. `pre k` is the reference prefix (frozen at `R₀` before M),
`roofF0, roofG0` the two initial roofs at `k0`. The g index `iG` includes the
flag φ (initially 1). -/
structure JointWalk (P R V roofF0 roofG0 : ℚ) (k0 Hm : ℕ) (pre : ℕ → ℚ)
    (x y z e iF jF iG jG : ℕ → ℕ) : Prop where
  hk : k0 ≤ Hm
  pre_end : pre Hm = R
  /-- "Rounding r supplies all required occupants". -/
  pre_occ : ∀ k, k0 ≤ k → k ≤ Hm →
    IsFusible (pre k) ∧ 1 ≤ pre k ∧ EnxLimit.Grid (pre k) k
  pre_lt : ∀ k, k0 ≤ k → k < Hm → pre k + bit (k+1) < P
  /-- The sum bit is the reference bit from M on, and zero earlier. -/
  pre_step : ∀ k, k0 ≤ k → k < Hm → (z k = 1 ∧ pre (k+1) = pre k + bit (k+1)) ∨
    (z k = 0 ∧ pre (k+1) = pre k)
  /-- Binary addition of the two operand remainders. -/
  carry : ∀ k, k0 ≤ k → k < Hm → x k + y k + e (k+1) = z k + 2*e k ∧ e k ≤ 1
  sideF : ∀ k, k0 ≤ k → k < Hm → SideStep (x k) (iF k) (jF k) (iF (k+1)) (jF (k+1)) k
  sideG : ∀ k, k0 ≤ k → k < Hm → SideStep (y k) (iG k) (jG k) (iG (k+1)) (jG (k+1)) k
  /-- Initial stages at `k0` with least depth at most `k0`; flag φ = 1. -/
  initF : LowStage roofF0 (iF k0) (jF k0) ∧ 2 < roofF0 ∧ roofF0 < P ∧
    ∃ k, k ≤ k0 ∧ LeastGrid roofF0 k
  initG : 1 ≤ iG k0 ∧ LowStage roofG0 (iG k0 - 1) (jG k0) ∧ 2 < roofG0 ∧ roofG0 < P ∧
    ∃ k, k ≤ k0 ∧ LeastGrid roofG0 k
  e0 : e k0 ≤ 1
  /-- "At H−1 … the F roof is V": its stage at Hm is V's. -/
  endF : LowStage V (iF Hm) (jF Hm)

private theorem start_aux : ∀ k, 1 ≤ k → 3*k+4 ≤ 2^(4*k) := by
  intro k k1
  induction k, k1 using Nat.le_induction with
  | base => norm_num
  | succ k _ ih => rw [show 4*(k+1) = 4*k+4 by ring, pow_add]; omega

/-- The starting cost: `B ≤ 2^(2k0)`, `K ≤ 3k0+4` and
`2^(2k0)(3k0+4) + 2^(6k0) ≤ 2^(6k0+1)`. -/
theorem joint_start {k0 β K h : ℕ} (k1 : 1 ≤ k0) (hβ : β ≤ 2*k0) (hK : K ≤ 3*k0+4)
    (hh : 2^(6*k0+1) ≤ h) : 2^β*K + (2^β)^3 ≤ h := by
  have c : 3*k0+4 ≤ 2^(4*k0) := start_aux k0 k1
  have b : 2^β ≤ 2^(2*k0) := Nat.pow_le_pow_right (by norm_num) hβ
  have m1 : 2^β*K ≤ 2^(2*k0)*2^(4*k0) := Nat.mul_le_mul b (hK.trans c)
  have m2 : (2^β)^3 ≤ 2^(6*k0) := by
    rw [show 6*k0 = 2*k0*3 by ring, pow_mul]; exact Nat.pow_le_pow_left b 3
  rw [← pow_add, show 2*k0+4*k0 = 6*k0 by ring] at m1
  rw [pow_succ] at hh
  omega

/-- **Joint walk**. If both initial roofs at
`k0` are of low stage, the invariant (7) propagates to `H−1` and contradicts (6)
at V. Inputs: the walk, the gain rows, (6) at V (from `individual`), and the
starting price `h(pre k0) ≥ 2^(6k0+1)` (from `seed`, see `joint_start_of_seed`). -/
theorem joint {P R V roofF0 roofG0 : ℚ} {k0 Hm : ℕ} {pre : ℕ → ℚ}
    {x y z e iF jF iG jG : ℕ → ℕ} (gain : GainInput P)
    (w : JointWalk P R V roofF0 roofG0 k0 Hm pre x y z e iF jF iG jG)
    (six : hmax R < 2^(iF Hm+1)*(Hm+1+jF Hm+4) + (2^(iF Hm+1))^3)
    (startH : 2^(6*k0+1) ≤ hmax (pre k0)) : False := by
  obtain ⟨stF, F2, FP, kF, kFle, lgF⟩ := w.initF
  obtain ⟨iG1, stG, G2, GP, kG, kGle, lgG⟩ := w.initG
  have pF := (gain.low_price _ _ _ _ stF F2 FP lgF).1
  have pG := (gain.low_price _ _ _ _ stG G2 GP lgG).1
  have core := joint_core w.hk (fun k => hmax (pre k)) (fun k => k+jG k+jF k+5+e k)
    (fun k => iG k+iF k+1) z (by
      intro k hk hkH
      obtain ⟨cy, ek⟩ := w.carry k hk hkH
      refine ⟨?_, by omega, joint_column cy ek (w.sideF k hk hkH) (w.sideG k hk hkH)⟩
      intro B B1 hB
      obtain ⟨fp, p1, gp⟩ := w.pre_occ k hk (by omega)
      rcases w.pre_step k hk hkH with ⟨z1, ep⟩ | ⟨z0, ep⟩
      · have fp' := (w.pre_occ (k+1) (by omega) (by omega)).1
        rw [ep] at fp' ⊢
        have := gain.variable_gain (pre k) k B p1 fp gp fp' (w.pre_lt k hk hkH) B1 hB
        rw [z1, mul_one]; exact this
      · rw [z0, ep]; simp)
    (joint_start (k0 := k0) (by omega) (by omega) (by have := w.e0; omega) startH)
  rw [w.pre_end] at core
  have b : 2^(iF Hm+1) ≤ 2^(iG Hm+iF Hm+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have m1 := Nat.mul_le_mul b (show Hm+1+jF Hm+4 ≤ Hm+jG Hm+jF Hm+5+e Hm by omega)
  have m2 := Nat.pow_le_pow_left b 3
  omega

/-- The starting price of the joint walk from seed bound: the prefix at `k0 ≤ M`
lies in `[R₀, v+1)`, so `h(pre k0) ≥ 2^(6M+1) ≥ 2^(6k0+1)`. -/
theorem joint_start_of_seed {P v X : ℚ} {n k0 : ℕ} (ih : IH P) (fv : IsFusible v)
    (v2 : 2 < v) (hM : 6 ≤ hmax v+n+1) (r0P : v+1-bit (hmax v+n+1) < P)
    (fX : IsFusible X) (lo : v+1-bit (hmax v+n+1) ≤ X) (hi : X < v+1) (XP : X < P)
    (kM : k0 ≤ hmax v+n+1) : 2^(6*k0+1) ≤ hmax X := by
  obtain ⟨a, b, c⟩ := seed ih fv v2 hM r0P fX lo hi XP
  have : 2^(6*k0+1) ≤ 2^(6*(hmax v+n+1)+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **Joint walk, Big form**: at least one of the two initial roofs at
`max(W,d)` is Big. Uses `StageFacts.split` on both roofs. -/
theorem joint_big {P R V roofF0 roofG0 : ℚ} {k0 Hm : ℕ}
    (gain : GainInput P)
    (split : ∀ x : ℚ, InfiniteLeftRank x → 2 < x → x < P → Big x ∨ ∃ i j, LowStage x i j)
    (infF : InfiniteLeftRank roofF0) (infG : InfiniteLeftRank roofG0)
    (walk : ∀ (iF jF iG jG : ℕ → ℕ), LowStage roofF0 (iF k0) (jF k0) →
      LowStage roofG0 (iG k0 - 1) (jG k0) → 1 ≤ iG k0 →
      ∃ (pre : ℕ → ℚ) (x y z e : ℕ → ℕ) (iF' jF' iG' jG' : ℕ → ℕ),
        JointWalk P R V roofF0 roofG0 k0 Hm pre x y z e iF' jF' iG' jG' ∧
        hmax R < 2^(iF' Hm+1)*(Hm+1+jF' Hm+4) + (2^(iF' Hm+1))^3 ∧
        2^(6*k0+1) ≤ hmax (pre k0))
    (F2 : 2 < roofF0) (FP : roofF0 < P) (G2 : 2 < roofG0) (GP : roofG0 < P) :
    Big roofF0 ∨ Big roofG0 := by
  rcases split roofF0 infF F2 FP with bF | ⟨i, j, sF⟩
  · exact .inl bF
  rcases split roofG0 infG G2 GP with bG | ⟨i', j', sG⟩
  · exact .inr bG
  exfalso
  obtain ⟨pre, x, y, z, e, iF', jF', iG', jG', w, six, st⟩ :=
    walk (fun _ => i) (fun _ => j) (fun _ => i'+1) (fun _ => j') sF (by simpa using sG)
      (by simp)
  exact joint gain w six st

end

#print axioms walk_visit
#print axioms pow_le_choose_of_mul_le
#print axioms seed_pure_height
#print axioms seed
#print axioms individual_walk
#print axioms individual
#print axioms individual_guard
#print axioms individual_big
#print axioms joint_core
#print axioms joint_column
#print axioms joint_start
#print axioms joint
#print axioms joint_start_of_seed
#print axioms joint_big
#print axioms individual_of_failed
#print axioms seed_of_failed

end FusibleNumber.TheoremC.HeightBridge.EB.BigRows
