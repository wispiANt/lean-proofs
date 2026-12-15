module

public import Fusible.GridPrice
public import Fusible.WDL

@[expose] public section

namespace FusibleNumber.Theorem6
namespace GridCredit
open EnxLimit
open GapA2 (gapOf)
open Cell (gapOf_pos)
noncomputable section

/- Finite truncation identities from RightWordCredit, used at arbitrary integer ceilings. -/
private theorem deficit_grid {x : ℚ} {k : ℕ} (n : ℕ) (hx : Grid x k) : Grid ((n : ℚ) - x) k :=
  gSub (gUp ⟨(n : ℤ), by simp⟩ (Nat.zero_le k)) hx

private theorem tail_count {E : ℚ} {K : ℕ} (pos : 0 < E) (grid : Grid E K) (s : ℕ) :
    GapA2.cnt E (-((K+s : ℕ) : ℤ)) = GapA2.cnt E (-(K : ℤ)) + s := by
  obtain ⟨Z, hZ⟩ := grid
  have hZpos : (0 : ℤ) < Z := by
    have hp : (0 : ℚ) < 2^K := by positivity
    rw [hZ, lt_div_iff₀ hp, zero_mul] at pos
    exact_mod_cast pos
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hZpos.le
  have hN1 : 1 ≤ N := by omega
  have e₁ : -((K+s : ℕ) : ℤ) + K = -(s : ℤ) := by omega
  have e₂ : -(K : ℤ) + K = 0 := by omega
  have hzero : GapA2.cnt (N : ℚ) 0 = GapA2.pc (N-1) := by
    simpa using GapA2.cnt_nat_neg N hN1 0
  simp only [hZ, hN, Int.cast_natCast, GapA2.cnt_scale, e₁, e₂,
    GapA2.cnt_nat_neg N hN1 s, hzero]

private theorem cap_exists {E : ℚ} {K : ℕ} (hK : Grid E K) (lo : bit K < E) (hi : E ≤ 1) :
    ∃ w : Word, Valid w ∧ value w = E - bit K ∧ ∀ i ∈ w, i ≤ K := by
  have hgrid := gSub hK (gPow K K le_rfl)
  have hpos := bit_pos K
  have hup : E - bit K < 1 := (sub_lt_self _ hpos).trans_le hi
  obtain ⟨w, hw, hv, hiw⟩ := digits_of_grid K 0 (E - bit K) (by simpa using hgrid)
    (sub_nonneg.mpr lo.le) (by simpa [bit] using hup)
  refine ⟨w, ⟨⟨hw, fun i hi => (hiw i hi).1⟩, ?_⟩, hv, fun i hi => by simpa using (hiw i hi).2⟩
  intro h
  rw [h, value_nil] at hv
  linarith

private theorem cap_count {E : ℚ} {K k : ℕ} {w : Word} (g : Grid E K) (hw : Ordered w)
    (hval : value w = E - bit K) (hk : k ≤ K) :
    Theorem6.cnt w k = GapA2.cnt E (-(k : ℤ)) := by
  let a : ℚ := (num w k : ℚ) / 2^k
  have hnum : a + value (fine w k) = E - bit K := (num_eq_numerator w k).trans hval
  have hav : 0 ≤ value (fine w k) := value_nonneg _
  have ha : a < E := by linarith [bit_pos K]
  have haf : value (fine w k) < bit k :=
    value_lt (fine_ordered hw k).1 (fun i hi => ((fine_ordered hw k).2 i hi).1)
  have hg : Grid (a + bit k) K := gUp ⟨(num w k : ℤ) + 1, by dsimp [a, bit]; push_cast; ring⟩ hk
  have hg' : Grid (E - bit K) K := gSub g (gPow K K le_rfl)
  have hup : E ≤ a + bit k := by
    have := gStep hg' hg (by linarith : E - bit K < a + bit k)
    change E - bit K + bit K ≤ a + bit k at this
    linarith
  have hp : (0 : ℚ) < 2^k := by positivity
  have hm1 : (num w k : ℚ) < E * 2^k := (div_lt_iff₀ hp).mp ha
  have hm2 : E * 2^k ≤ (num w k : ℚ) + 1 := by
    apply (le_div_iff₀ hp).mp
    simpa only [add_div] using hup
  have he : ⌈E * 2^k⌉ = (num w k : ℤ) + 1 := by
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  rw [Cell.cnt_neg, he, add_sub_cancel_right, Int.toNat_natCast, pc_num hw]

private theorem pre_eq_count (w : Word) (k : ℕ) : pre k w = Theorem6.cnt w k := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases h : a ≤ k <;> simp [pre_cons, cnt_cons, h, ih, Nat.add_comm]

/-- Compare the nonterminating deficit words on a finite common grid.
The excess count at the final column measures additional height. -/
def PrefixCredit (N : ℕ) (x y : ℚ) (a credit : ℕ) : Prop :=
  let X := (N:ℚ)+1-x
  let Y := (N:ℚ)+1-y
  Grid X a ∧ Grid Y a ∧
    (∀ k ≤ a, GapA2.cnt Y (-(k:ℤ)) ≤ GapA2.cnt X (-(k:ℤ))) ∧
    GapA2.cnt Y (-(a:ℤ)) + credit ≤ GapA2.cnt X (-(a:ℤ))

private theorem count_extend {X : ℚ} {a b : ℕ} (pos : 0 < X) (grid : Grid X a) (le : a ≤ b) :
    GapA2.cnt X (-(b:ℤ)) = GapA2.cnt X (-(a:ℤ))+(b-a) := by
  simpa [Nat.add_sub_of_le le] using tail_count pos grid (b-a)

private theorem point_room {N : ℕ} {x : ℚ} (fx : IsFusible x) (lt : x < (N:ℚ)+1) {k : ℕ}
    (hk : hmax x < k) : bit k < (N:ℚ)+1-x := by
  have g : Grid ((N:ℚ)+1-x) (hmax x) := by simpa using deficit_grid (N+1) (Splits.gridF fx le_rfl)
  have lo := gStep (u := 0) ⟨0,by simp⟩ g (by linarith)
  exact (bit_lt hk).trans_le (by simpa [bit] using lo)

/-- Quantitative height comparison at all integer levels N ≥ 1 from
finite prefix counts. The induction hypothesis is used at the successor
of the source, never at the target. -/
theorem prefix_height_credit {P : ℚ} (ih : GapA2.IH P) {N a c : ℕ} (hN : 1 ≤ N)
    {x y : ℚ} (fx : IsFusible x) (fy : IsFusible y) (nx : (N:ℚ) ≤ x) (ny : (N:ℚ) ≤ y)
    (xt : x < (N:ℚ)+1) (yt : y < (N:ℚ)+1) (sp : x+gapOf x < P)
    (cmp : PrefixCredit N x y a c) : hmax x+c ≤ hmax y := by
  by_contra! bad
  let X := (N:ℚ)+1-x
  let Y := (N:ℚ)+1-y
  let e := hmax x+1
  let t := e+c
  have ex : Grid X e := by simpa [X,e] using deficit_grid (N+1) (Splits.gridF fx (Nat.le_succ _))
  have ty : Grid Y t := by simpa [Y] using deficit_grid (N+1) (Splits.gridF fy (by dsimp [t,e]; omega : hmax y ≤ t))
  have xp : 0 < X := by dsimp [X]; linarith
  have yp : 0 < Y := by dsimp [Y]; linarith
  obtain ⟨gx,gy,ord,gain⟩ := cmp
  change Grid X a at gx
  change Grid Y a at gy
  change ∀ k ≤ a, GapA2.cnt Y (-(k:ℤ)) ≤ GapA2.cnt X (-(k:ℤ)) at ord
  change GapA2.cnt Y (-(a:ℤ))+c ≤ GapA2.cnt X (-(a:ℤ)) at gain
  have order (k : ℕ) : GapA2.cnt Y (-(k:ℤ)) ≤ GapA2.cnt X (-(k:ℤ)) := by
    rcases le_or_gt k a with ka | ka
    · exact ord k ka
    · rw [count_extend xp gx ka.le,count_extend yp gy ka.le]; omega
  obtain ⟨U,vu,eu,iu⟩ := cap_exists ex (point_room fx xt (Nat.lt_succ_self _)) (by dsimp [X]; linarith)
  obtain ⟨V,vv,ev,iv⟩ := cap_exists ty (point_room fy yt (by dsimp [t,e]; omega)) (by dsimp [Y]; linarith)
  let K := max a t
  have ak : a ≤ K := le_max_left _ _
  have tk : t ≤ K := le_max_right _ _
  have et : e ≤ t := by dsimp [t]; omega
  have ek := et.trans tk
  have length_le : V.length ≤ U.length := by
    have hx := count_extend xp ex ek
    have hy := count_extend yp ty tk
    have ha := count_extend xp gx ak
    have hb := count_extend yp gy ak
    have cu := cap_count ex vu.1.1 eu le_rfl
    have cv := cap_count ty vv.1.1 ev le_rfl
    rw [cnt_all iu] at cu
    rw [cnt_all iv] at cv
    dsimp only [t] at *
    omega
  have flat : Flat U V := by
    apply WDL.dom_iff_flat.mp
    apply dom_of_pre vv.1.1 vu.1.1
    intro k
    rw [pre_eq_count,pre_eq_count]
    rcases le_or_gt k e with ke | ke
    · rw [cap_count ty vv.1.1 ev (ke.trans et),cap_count ex vu.1.1 eu ke]
      exact order k
    · rw [cnt_all (fun i hi => (iu i hi).trans ke.le)]
      exact (cnt_le_length V k).trans length_le
  have source : Point N U = x+gapOf x := by unfold Point; rw [eu]; dsimp [X,e,bit,gapOf]; ring
  have target : Point N V = y+bit t := by unfold Point; rw [ev]; dsimp [Y]; ring
  have fs : IsFusible (Point N U) := source.symm ▸ (succ_eq fx).1
  have occupied : IsFusible (Point N V) := by
    by_cases n1 : N = 1
    · subst N
      cases U with
      | nil => exact (vu.2 rfl).elim
      | cons u us =>
        cases V with
        | nil => exact (vv.2 rfl).elim
        | cons v vs => exact (level_one_dominance vu.1 vv.1 flat).1 fs
    · have nf := (repaired_theorem6.2.2 P N (by omega) (by linarith [gapOf_pos x]) ih).2.2.1
      exact (nf.1 U V vu vv (source.symm ▸ sp) fs).1 flat
  rw [target] at occupied
  have short : bit t < gapOf y := bit_lt (by dsimp [t,e]; omega : hmax y+1 < t)
  exact (succ_eq fy).2 _ occupied ⟨by linarith [bit_pos t],by change y+bit t < y+gapOf y; linarith⟩

private theorem inside_ceil {E : ℚ} {k a : ℕ} (grid : Grid E k) (le : a ≤ k) :
    ⌈(E-bit (k+1))*2^a⌉ = ⌈E*2^a⌉ := by
  let z := ⌈(E-bit (k+1))*2^a⌉
  have pow : (0:ℚ) < 2^a := by positivity
  have above : E-bit (k+1) ≤ (z:ℚ)/2^a := (le_div_iff₀ pow).mpr (Int.le_ceil _)
  have g : Grid ((z:ℚ)/2^a) k := gUp ⟨z,rfl⟩ le
  have edge : E ≤ (z:ℚ)/2^a := by
    by_contra! bad
    have step := gStep g grid bad
    change _+bit k ≤ E at step
    have small : bit (k+1) < bit k := bit_lt (Nat.lt_succ_self k)
    linarith only [above,step,small]
  apply le_antisymm
  · apply Int.ceil_le_ceil
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (bit_pos _).le) pow.le
  · exact Int.ceil_le.mpr ((le_div_iff₀ pow).mp edge)

/-- Inserting the next bit above a grid point gives exactly one unit
of terminal prefix credit, while preserving all earlier counts. -/
theorem aligned_prefix_credit {N k : ℕ} {x : ℚ} (gx : Grid x k) (xt : x < (N:ℚ)+1) :
    PrefixCredit N x (x+bit (k+1)) (k+1) 1 := by
  let E := (N:ℚ)+1-x
  have g : Grid E k := by simpa [E] using deficit_grid (N+1) gx
  have ep : 0 < E := by dsimp [E]; linarith
  have g' : Grid (E-bit (k+1)) (k+1) := gSub (gUp g (Nat.le_succ _)) (gPow _ _ le_rfl)
  have halfCount : GapA2.cnt (E-bit (k+1)) (-((k+1:ℕ):ℤ)) = GapA2.cnt E (-(k:ℤ)) := by
    obtain ⟨z,hz⟩ := g
    have a : E*2^k = z := (eq_div_iff (by positivity : (2:ℚ)^k ≠ 0)).mp hz
    have b : (E-bit (k+1))*2^(k+1) = ((2*z-1:ℤ):ℚ) := by
      push_cast
      unfold bit
      rw [sub_mul,one_div_mul_cancel (by positivity),pow_succ,mul_left_comm E,mul_comm E]
      linarith
    rw [Cell.cnt_neg,Cell.cnt_neg,a,b,Int.ceil_intCast,Int.ceil_intCast]
    have zpos : 0 < z := by exact_mod_cast (show (0:ℚ) < z by rw [← a]; positivity)
    rw [show (2*z-1-1).toNat = 2*(z-1).toNat by omega]
    simpa [GapA2.pc_zero] using GapA2.pc_split 1 (z-1).toNat 0 (by decide)
  have last := tail_count ep g 1
  have val : (N:ℚ)+1-(x+bit (k+1)) = E-bit (k+1) := by dsimp [E]; ring
  unfold PrefixCredit
  rw [val]
  refine ⟨gUp g (Nat.le_succ _),g',?_,by change _+1 ≤ GapA2.cnt E _; rw [halfCount,last]⟩
  intro j hj
  change GapA2.cnt (E-bit (k+1)) _ ≤ GapA2.cnt E _
  rcases hj.eq_or_lt with rfl | lt
  · rw [halfCount,last]; omega
  · rw [Cell.cnt_neg,Cell.cnt_neg,inside_ceil g (by omega : j ≤ k)]

/-- Across one aligned dyadic half-step the height grows by at least one.
The comparison stays in the same integer band automatically. -/
theorem aligned_height_gain {P x : ℚ} (ih : GapA2.IH P) (fx : IsFusible x) (x1 : 1 ≤ x)
    (k : ℕ) (gx : Grid x k) (fy : IsFusible (x+bit (k+1))) (yp : x+bit (k+1) < P) :
    hmax x+1 ≤ hmax (x+bit (k+1)) := by
  let N := ⌊x⌋₊
  have n1 : 1 ≤ N := Nat.le_floor x1
  have nx : (N:ℚ) ≤ x := Nat.floor_le (by linarith)
  have next : x < (N:ℚ)+1 := Nat.lt_floor_add_one x
  have gN : Grid ((N:ℚ)+1) k := gAdd (gUp (n := 0) ⟨(N:ℤ),by simp⟩ (Nat.zero_le k)) (gOne _)
  have up := gStep gx gN next
  change x+bit k ≤ (N:ℚ)+1 at up
  have half : bit (k+1) < bit k := bit_lt (Nat.lt_succ_self k)
  have sx : x+gapOf x ≤ x+bit (k+1) := by
    by_contra! bad
    exact (succ_eq fx).2 _ fy ⟨by linarith [bit_pos (k+1)],bad⟩
  exact prefix_height_credit ih n1 fx fy nx (by linarith [bit_pos (k+1)]) next (by linarith)
    (sx.trans_lt yp) (aligned_prefix_credit gx next)

end
end GridCredit
end FusibleNumber.Theorem6
#print axioms FusibleNumber.Theorem6.GridCredit.prefix_height_credit

#print axioms FusibleNumber.Theorem6.GridCredit.aligned_prefix_credit

#print axioms FusibleNumber.Theorem6.GridCredit.aligned_height_gain
