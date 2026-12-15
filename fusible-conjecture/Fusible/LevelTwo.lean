module

public import Fusible.Strict

@[expose] public section

namespace FusibleNumber.Theorem6
open TheoremC GapA2 Cell EnxLimit Splits
noncomputable section

/-- `none` means an endpoint was hit. `some w` is the residual level-one word. -/
def finiteLeaf : ℕ → Word → Option Word
  | 0, w => some w
  | _+1, [] => none
  | i+1, p::r =>
    let u := survivor (p-(i+2)) r
    if u.isEmpty then none else finiteLeaf i u

def halfLeaf (w : Word) : Option Word :=
  match w with
  | [] => none
  | p::r => if r.isEmpty then none else finiteLeaf (p-1) r

def upperLeaf (w : Word) : Option Word :=
  match w with
  | [] => none
  | p::r =>
    let u := survivor (p-4) r
    if u.isEmpty then none else halfLeaf u

def leafPass (bonus : ℕ) (out : Option Word) : Prop :=
  match out with
  | none => True
  | some w => w.length ≤ startBit w + bonus

def C (i : ℕ) : ℚ := 5/2 - bit (i+1)

private theorem ihLow : IH (21/8) := fun _ hf lt _ _ _ iv =>
  UpperBands.conj_below_21_8 iv hf lt

private theorem step_limit_forward {q r : ℚ} (step : Interior q r) (hq : q < 21/8)
    (h : Limit q) : Limit r := by
  have rf := (step.forward ihLow hq h.1).1
  cases step with
  | @step v q n hv vp hlo hhi =>
    have re := partner_eq v q n
    refine ⟨rf,lim_of_leftLim rf ?_⟩
    intro ε hε
    obtain ⟨t,tf,tl,th⟩ := leftLim_of_lim h.1 h.2.1 h.2.2
      (min (ε/2) ((q : ℝ) - (edge v n : ℝ))) (lt_min (by positivity) (by exact_mod_cast sub_pos.mpr hlo))
    have tl' : (edge v n : ℝ) < t := by linarith [min_le_right (ε/2) ((q:ℝ)-(edge v n:ℝ))]
    have lt : t < q := by exact_mod_cast th
    have iv := iv_of_edges hv (by exact_mod_cast tl'.le) (lt.trans hhi)
    have eq : (partner v (S v) t n : ℝ) = 2*(t:ℝ)-1-((Z v - bit (hmax v + 1 + n) : ℚ):ℝ) := by
      exact_mod_cast (show partner v (S v) t n = _ by rw [partner_eq])
    have eq' : (partner v (S v) q n : ℝ) = 2*(q:ℝ)-1-((Z v - bit (hmax v + 1 + n) : ℚ):ℝ) := by
      exact_mod_cast (show partner v (S v) q n = _ by rw [partner_eq])
    exact ⟨_,(ihLow t tf (lt.trans hq) _ _ _ iv).1,by linarith [min_le_left (ε/2) ((q:ℝ)-(edge v n:ℝ))],by linarith⟩

private theorem walk_limit_forward {q r : ℚ} {k : ℕ} (w : Walk k q r) (qhi : q < 21/8)
    (h : Limit q) : Limit r := by
  induction w with
  | refl => exact h
  | snoc w st ih => exact step_limit_forward st (w.forward ihLow qhi h.1).2.2 (ih qhi h)

private theorem walk_iff {q u : ℚ} {k : ℕ} (w : Walk k q u) (hi : q < 21/8) :
    (IsFusible q ↔ IsFusible u) ∧ (Limit q ↔ Limit u) :=
  ⟨⟨fun h => (w.forward ihLow hi h).1,w.inverse⟩,⟨walk_limit_forward w hi,w.inverse_limit⟩⟩

private theorem transport {W : ℚ} (hW : Limit W) (lo : 1 ≤ W) (hi : Z W+1 < 21/8)
    {p : ℕ} {r : Word} (ord : Ordered (p::r)) (fine : hmax W < p) :
    let q := Z W+1-value (p::r)
    let s := p-hmax W
    let u := survivor s r
    (u = [] → Limit q) ∧ (u ≠ [] → Valid u ∧ value u < bit (hmax W) ∧ Walk s q (W+1-value u)) := by
  let D := hmax W
  let s := p-D
  let q := Z W+1-value (p::r)
  have ZD : Z W = W+bit D := by unfold Z; rw [Cell.two_gapOf]
  have gZ : Grid (Z W) D := by
    rw [ZD]
    exact gAdd (Splits.gridF hW.1 (le_refl _)) (gPow _ _ le_rfl)
  have zg : Grid (2-Z W) D := by convert gSub (gAdd (gOne D) (gOne D)) gZ using 1 <;> ring
  have zz : 1 < Z W := by rw [ZD]; linarith [bit_pos D]
  obtain ⟨pr,opr,prv,prange⟩ := digits_of_grid D 0 (2-Z W) (by simpa using zg) (by linarith)
    (by rw [show bit 0=(1:ℚ) by norm_num]; linarith)
  have last : endBit pr = D := by
    have prne : pr ≠ [] := by intro hn; subst pr; simp at prv; linarith
    have lle := (prange _ (endBit_mem prne)).2
    by_contra! hn
    have f : Grid (value pr) (D-1) := value_grid (fun i hi => by have := endBit_bound opr i hi; omega)
    obtain ⟨k,hk,hg⟩ := limit_grid W hW.1 (leftLim_of_lim hW.1 hW.2.1 hW.2.2)
    have near : Grid (bit D) (D-1) := by
      convert gSub (gSub (gAdd (gOne _) (gOne _)) f) (gUp hg (show k ≤ D-1 by dsimp [D]; omega)) using 1
      linarith
    have lb := gStep (u := (0:ℚ)) ⟨0,by simp⟩ near (bit_pos D)
    have lt : bit D < bit (D-1) := bit_lt (by omega)
    linarith
  have comb : Digits (pr ++ p::r) := by
    refine ⟨List.pairwise_append.mpr ⟨opr,ord,?_⟩,?_⟩
    · intro i hi j hj
      have ile := (prange i hi).2
      rcases List.mem_cons.mp hj with rfl | hj
      · omega
      · have := (List.pairwise_cons.mp ord).1 j hj; omega
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact (prange i hi).1
      · rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · have := (List.pairwise_cons.mp ord).1 i hi; omega
  let cut : Cut 2 (pr ++ p::r) := {
    W, pre := pr, tail := p::r, runStart := hW, lower := by norm_num; exact lo,
    upper := by norm_num; linarith, split := rfl, prefixValue := by norm_num; exact prv,
    prefixGrid := fun i hi => by simpa using (prange i hi).2,
    last := last,
    tailFine := by
      intro i hi; rcases List.mem_cons.mp hi with rfl | hi
      · exact fine
      · exact fine.trans ((List.pairwise_cons.mp ord).1 _ hi),
    tailNonempty := by simp }
  have ep : Point 2 (pr ++ p::r) = q := by unfold Point q; rw [value_append,prv]; push_cast; ring
  change (survivor s r = [] → Limit q) ∧ (_ → _)
  constructor
  · intro hu
    have hs : r.length ≤ s := by have := congrArg List.length hu; simp [survivor] at this; omega
    by_cases er : r = []
    · have f := (one_bit_on_run hW.1 (show hmax W ≤ p by omega)).1
      have l := add_one_limit f
      simpa [q,er,add_sub_right_comm] using l
    · obtain ⟨y,walk,_,lim⟩ := block_stops cut rfl ord er hs
      exact ep ▸ walk.inverse_limit lim
  · intro hu
    have hs : s < r.length := by have := List.length_pos_iff.mpr hu; simp [survivor] at this; omega
    have walk := block_exits cut rfl ord hs
    change Walk s (Point 2 (pr ++ p::r)) (W+1-value (survivor s r)) at walk
    have os := ordered_survivor ord (show s ≤ p by dsimp [s]; omega)
    have fi : ∀ i ∈ survivor s r, D < i := by
      intro i hi
      have h := os.2 i hi
      have e : p-s=D := by dsimp [s,D]; omega
      rwa [e] at h
    have oo := (List.pairwise_cons.mp os.1).2
    rw [ep] at walk
    exact ⟨⟨⟨oo,fun i hi => by have := fi i hi; omega⟩,hu⟩,value_lt oo fi,walk⟩

private theorem b1 : bit 1 = (1:ℚ)/2 := by norm_num [bit]
private theorem threeHalf : Limit (3/2) ∧ hmax (3/2:ℚ)=4 := by
  have t := level_one_height (a := 1) (r := []) (by simp [Digits, Ordered])
  have e : Point 1 [1] = (3:ℚ)/2 := by norm_num [Point,value,bit]
  rw [e] at t
  have l := t.2.1.mpr (by decide)
  exact ⟨l,by simpa using t.2.2 l.1⟩

private theorem runStart (i : ℕ) : Limit (C i-1) ∧ hmax (C i-1)=i+2 := by
  cases i with
  | zero =>
    have e : C 0-1=1 := by norm_num [C,bit]
    rw [e]
    exact ⟨by simpa using add_one_limit IsFusible.zero,R2.hmax_one_eq⟩
  | succ i =>
    have hd : Digits [1,i+2] := by simp [Digits,Ordered]
    have t := level_one_height hd
    have e : Point 1 [1,i+2]=C (i+1)-1 := by norm_num [Point,C,value]; ring
    rw [e] at t
    have l := t.2.1.mpr (by simp)
    exact ⟨l,by simpa using t.2.2 l.1⟩

private theorem Cnext (i : ℕ) : Z (C i-1)+1 = C (i+1) := by
  unfold Z
  rw [Cell.two_gapOf,(runStart i).2]
  unfold C
  rw [bit_succ (i+1)]
  ring

private theorem transport_table {W : ℚ} (hW : Limit W) (lo : 1 ≤ W) (hi : Z W+1 < 21/8)
    {p : ℕ} {r : Word} (ord : Ordered (p::r)) (fine : hmax W < p) (next : Word → Option Word)
    (test : ∀ u, Valid u → value u < bit (hmax W) →
      (IsFusible (W+1-value u) ↔ leafPass 2 (next u)) ∧
      (Limit (W+1-value u) ↔ leafPass 1 (next u))) :
    let u := survivor (p-hmax W) r
    let q := Z W+1-value (p::r)
    let out := if u.isEmpty then none else next u
    (IsFusible q ↔ leafPass 2 out) ∧ (Limit q ↔ leafPass 1 out) := by
  let u := survivor (p-hmax W) r
  let q := Z W+1-value (p::r)
  have h := transport hW lo hi ord fine
  change (u = [] → Limit q) ∧ (u ≠ [] → _) at h
  change (IsFusible q ↔ leafPass 2 (if u.isEmpty then none else next u)) ∧
    (Limit q ↔ leafPass 1 (if u.isEmpty then none else next u))
  by_cases hu : u = []
  · have hl := h.1 hu
    rw [show u.isEmpty=true by simp [hu],if_pos rfl]
    exact ⟨⟨fun _ => trivial,fun _ => hl.1⟩,⟨fun _ => trivial,fun _ => hl⟩⟩
  · have ⟨vu,uv,walk⟩ := h.2 hu
    have iff := walk_iff walk (by change q < _; unfold q; linarith [value_nonneg (p::r)])
    have tbl := test u vu uv
    rw [show u.isEmpty=false by simpa using hu]
    exact ⟨iff.1.trans tbl.1,iff.2.trans tbl.2⟩

/-- The finite endpoint tables, including their left endpoint and all power deficits.
Each block takes the surviving ranks in order and shifts them back by its run length. -/
theorem level_two_finite (i : ℕ) (w : Word) (hw : Valid w) (bound : value w ≤ bit (i+1)) :
    (IsFusible (C i-value w) ↔ leafPass 2 (finiteLeaf i w)) ∧
    (Limit (C i-value w) ↔ leafPass 1 (finiteLeaf i w)) := by
  induction i generalizing w with
  | zero =>
    have e : C 0-value w = Point 1 w := by norm_num [C,Point,bit]
    simpa [e,finiteLeaf,leafPass] using level_one_all w hw
  | succ i ih =>
    cases w with
    | nil => exact (hw.2 rfl).elim
    | cons p r =>
      have ord := hw.1.1
      have pl : i+2 ≤ p := by
        by_contra! h
        exact (not_lt_of_ge ((head_bounds ord).1.trans bound)) (bit_lt h)
      rcases pl.eq_or_lt with hp | hp
      · subst p
        have er : r = [] := by
          by_contra h
          have hr := value_pos h
          rw [value_cons] at bound
          change bit (i+2)+value r ≤ bit (i+2) at bound
          linarith
        subst r
        have e : C (i+1)-value [i+2]=C i := by
          change 5/2-bit (i+1+1)-(bit (i+1+1)+value [])=5/2-bit (i+1)
          rw [bit_succ (i+1),value_nil]; ring
        have l := (runStart i).1
        have l' : Limit (C i) := by convert add_one_limit l.1 using 1 <;> ring
        rw [e, show finiteLeaf (i+1) [i+2] = none by simp [finiteLeaf,survivor]]
        exact ⟨⟨fun _ => trivial,fun _ => l'.1⟩,⟨fun _ => trivial,fun _ => l'⟩⟩
      · have hb : Z (C i-1)+1 < 21/8 := by rw [Cnext]; unfold C; linarith [bit_pos (i+1+1)]
        have h1 : 1 ≤ C i-1 := by
          have h := bit_le (show 1 ≤ i+1 by omega); rw [b1] at h; dsimp [C]; linarith
        have f := transport_table (runStart i).1 h1 hb ord
          (by rw [(runStart i).2]; omega : hmax (C i-1) < p) (finiteLeaf i)
          (fun u vu uv => by
            rw [(runStart i).2] at uv
            have h := ih u vu (uv.le.trans (bit_le (show i+1 ≤ i+2 by omega)))
            simpa only [sub_add_cancel] using h)
        simpa [Cnext,(runStart i).2,finiteLeaf] using f

/-- The accumulation endpoint `5/2`: drop its first bit to enter the finite table. -/
theorem level_two_half (w : Word) (hw : Valid w) (bound : value w ≤ 1/2) :
    (IsFusible (5/2-value w) ↔ leafPass 2 (halfLeaf w)) ∧
    (Limit (5/2-value w) ↔ leafPass 1 (halfLeaf w)) := by
  cases w with
  | nil => exact (hw.2 rfl).elim
  | cons p r =>
    have p1 := hw.1.2 p (by simp)
    have ⟨hf,ord⟩ := List.pairwise_cons.mp hw.1.1
    have e : (5:ℚ)/2-value (p::r) = C (p-1)-value r := by
      rw [value_cons,C,Nat.sub_add_cancel p1]; ring
    rw [e]
    by_cases hr : r=[]
    · subst r
      have l : Limit (C (p-1)) := by convert add_one_limit (runStart (p-1)).1.1 using 1 <;> ring
      rw [value_nil,sub_zero]
      exact ⟨⟨fun _ => trivial,fun _ => l.1⟩,⟨fun _ => trivial,fun _ => l⟩⟩
    · have uv := value_lt ord hf
      have tbl := level_two_finite (p-1) r ⟨⟨ord,fun i hi => by have := hf i hi; omega⟩,hr⟩
        (by simpa only [Nat.sub_add_cancel p1] using uv.le)
      simpa [halfLeaf,show r.isEmpty = false by simpa using hr] using tbl

/-- The `41/16` endpoint, including the complete run of `3/2`. -/
theorem level_two_upper (w : Word) (hw : Valid w) (bound : value w ≤ 1/16) :
    (IsFusible (41/16-value w) ↔ leafPass 2 (upperLeaf w)) ∧
    (Limit (41/16-value w) ↔ leafPass 1 (upperLeaf w)) := by
  cases w with
  | nil => exact (hw.2 rfl).elim
  | cons p r =>
    have ord := hw.1.1
    have bb : bit 4 = (1:ℚ)/16 := by norm_num [bit]
    have pl : 4 ≤ p := by
      by_contra! h
      have t := bit_lt h
      rw [bb] at t
      linarith [(head_bounds ord).1]
    rcases pl.eq_or_lt with hp | hp
    · subst p
      have er : r = [] := by
        by_contra h
        have := value_pos h
        rw [value_cons,bb] at bound
        linarith
      subst r
      have l : Limit (5/2) := by convert add_one_limit threeHalf.1.1 using 1 <;> ring
      rw [show (41:ℚ)/16-value [4]=5/2 by norm_num [value,bit]]
      exact ⟨⟨fun _ => trivial,fun _ => l.1⟩,⟨fun _ => trivial,fun _ => l⟩⟩
    · have ze : Z (3/2)+1 = (41:ℚ)/16 := by unfold Z; rw [Cell.two_gapOf,threeHalf.2]; norm_num [bit]
      have f := transport_table threeHalf.1 (by norm_num) (by rw [ze]; norm_num) ord
        (by rw [threeHalf.2]; omega : hmax (3/2:ℚ) < p) halfLeaf
        (fun u vu uv => by
          rw [threeHalf.2,bb] at uv
          simpa [show (3:ℚ)/2+1=5/2 by norm_num] using level_two_half u vu (by linarith))
      simpa [upperLeaf,threeHalf.2,ze] using f

/-! ## Word comparison for the level-two tables

`Dom Y X`: Y has at least as many bits, and its k-th bit is weakly before the k-th bit of X.
`Def w` is weight minus lead; a leaf passes with bonus `c` iff `Def leaf ≤ c`.
Every table step only moves bits later and lowers `Def` by at least two, so a dominating word
keeps its `Def` lead through any table (same level or a deeper one). -/

def Dom (Y X : Word) : Prop :=
  X.length ≤ Y.length ∧ ∀ k (hx : k < X.length) (hy : k < Y.length), Y[k] ≤ X[k]

def Def (w : Word) : ℤ := (w.length : ℤ) - (startBit w : ℤ)

theorem dom_refl (w : Word) : Dom w w := ⟨le_rfl, fun _ _ _ => le_rfl⟩

theorem dom_trans {Z Y X : Word} (h1 : Dom Z Y) (h2 : Dom Y X) : Dom Z X :=
  ⟨h2.1.trans h1.1, fun k hx hz => by
    have a := h1.1; have b := h2.1
    exact (h1.2 k (by omega) hz).trans (h2.2 k hx (by omega))⟩

theorem ordered_gap {r : Word} (o : Ordered r) : ∀ (d i j : ℕ) (hi : i < r.length) (hj : j < r.length),
    i + d = j → r[i] + d ≤ r[j]
  | 0, i, j, hi, hj, e => by subst e; simp
  | d+1, i, j, hi, hj, e => by
    have h1 : i + d < r.length := by omega
    have a := ordered_gap o d i (i+d) hi h1 rfl
    have b : r[i+d] < r[j] := List.pairwise_iff_getElem.mp o (i+d) j h1 hj (by omega)
    omega

theorem startBit_eq {w : Word} (h : 0 < w.length) : startBit w = w[0] := by
  cases w with
  | nil => simp at h
  | cons a t => rfl

theorem survivor_length (s : ℕ) (r : Word) : (survivor s r).length = r.length - s := by
  simp [survivor]

theorem survivor_get (s : ℕ) (r : Word) (k : ℕ) (h : k < (survivor s r).length) :
    (survivor s r)[k] = r[s+k]'(by rw [survivor_length] at h; omega) - s := by
  simp [survivor]

theorem surv_dom {rX rY : Word} {sX sY : ℕ} (oX : Ordered rX) (d : Dom rY rX) (le : sY ≤ sX) :
    Dom (survivor sY rY) (survivor sX rX) := by
  refine ⟨by rw [survivor_length, survivor_length]; have := d.1; omega, fun k hx hy => ?_⟩
  rw [survivor_get, survivor_get]
  rw [survivor_length] at hx hy
  have g := ordered_gap oX (sX-sY) (sY+k) (sX+k) (by omega) (by omega) (by omega)
  have dd := d.2 (sY+k) (by omega) (by omega)
  omega

theorem surv_later {r : Word} (o : Ordered r) (s : ℕ) : Dom r (survivor s r) := by
  refine ⟨by rw [survivor_length]; omega, fun k hx hy => ?_⟩
  rw [survivor_get]
  rw [survivor_length] at hx
  have g := ordered_gap o s k (s+k) hy (by omega) (by omega)
  omega

theorem dom_tail {p : ℕ} {r : Word} (o : Ordered (p::r)) : Dom (p::r) r := by
  refine ⟨by simp, fun k hx hy => ?_⟩
  have g := ordered_gap o 1 k (k+1) hy (by simp; omega) rfl
  simp only [List.getElem_cons_succ] at g
  omega

theorem dom_cons {pX pY : ℕ} {rX rY : Word} (d : Dom (pY::rY) (pX::rX)) : pY ≤ pX ∧ Dom rY rX := by
  refine ⟨?_, by simpa using d.1, fun k hx hy => ?_⟩
  · have h := d.2 0 (by simp) (by simp)
    rwa [List.getElem_cons_zero, List.getElem_cons_zero] at h
  · have h := d.2 (k+1) (by simp; omega) (by simp; omega)
    rwa [List.getElem_cons_succ, List.getElem_cons_succ] at h

/-- One table step at level `L` (`s+L+1 = p`): `Def` moves by `L` minus the new lead, and the new
lead is after the old one. -/
theorem def_step {p s L : ℕ} {r : Word} (o : Ordered (p::r)) (hs : s + (L+1) = p)
    (ne : 0 < (survivor s r).length) :
    Def (survivor s r) = Def (p::r) + L - startBit (survivor s r) ∧ p + 1 ≤ startBit (survivor s r) := by
  have or' := (List.pairwise_cons.mp o).2
  have hl := survivor_length s r
  have rl : s < r.length := by omega
  rw [startBit_eq ne, survivor_get]
  have g := ordered_gap or' s 0 (s+0) (by omega) (by simpa using rl) (by omega)
  have h0 : p < r[0] := (List.pairwise_cons.mp o).1 _ (List.getElem_mem _)
  have hb : startBit (survivor s r) = r[s+0] - s := by rw [startBit_eq ne, survivor_get]
  have hd : Def (survivor s r) = ((survivor s r).length : ℤ) - startBit (survivor s r) := rfl
  have hdp : Def (p::r) = (r.length:ℤ) + 1 - p := by simp [Def]
  constructor
  · rw [hd, hdp, hb]; omega
  · omega

theorem finite_dom : ∀ (i : ℕ) {X Y xl : Word}, Ordered X → Ordered Y → Dom Y X →
    (∀ y ∈ Y, i+1 ≤ y) → finiteLeaf i X = some xl →
    ∃ yl, finiteLeaf i Y = some yl ∧ Def xl + (Def Y - Def X) ≤ Def yl
  | 0, X, Y, xl, _, _, _, _, h => by
    simp only [finiteLeaf, Option.some.injEq] at h; subst h
    exact ⟨Y, rfl, by linarith⟩
  | i+1, [], Y, xl, _, _, _, _, h => by simp [finiteLeaf] at h
  | i+1, pX::rX, [], xl, _, _, d, _, h => by simp [Dom] at d
  | i+1, pX::rX, pY::rY, xl, oX, oY, d, hY, h => by
    obtain ⟨le, dt⟩ := dom_cons d
    have pY2 : i+2 ≤ pY := hY pY (by simp)
    simp only [finiteLeaf] at h
    split_ifs at h with hx
    have nx : 0 < (survivor (pX-(i+2)) rX).length := by
      simpa [List.length_pos_iff] using hx
    have dS := surv_dom (sX := pX-(i+2)) (sY := pY-(i+2)) (List.pairwise_cons.mp oX).2 dt (by omega)
    have ny : 0 < (survivor (pY-(i+2)) rY).length := by have := dS.1; omega
    have sX := ordered_survivor oX (show pX-(i+2) ≤ pX by omega)
    have sY := ordered_survivor oY (show pY-(i+2) ≤ pY by omega)
    obtain ⟨yl, hyl, ineq⟩ := finite_dom i (List.pairwise_cons.mp sX.1).2 (List.pairwise_cons.mp sY.1).2 dS
      (fun y hy => by have := sY.2 y hy; omega) h
    have eX := def_step (L := i+1) oX (show pX-(i+2) + (i+1+1) = pX by omega) nx
    have eY := def_step (L := i+1) oY (show pY-(i+2) + (i+1+1) = pY by omega) ny
    have hd : startBit (survivor (pY-(i+2)) rY) ≤ startBit (survivor (pX-(i+2)) rX) := by
      rw [startBit_eq nx, startBit_eq ny]; exact dS.2 0 nx ny
    refine ⟨yl, ?_, ?_⟩
    · simp only [finiteLeaf]
      rw [if_neg (by simpa [List.length_pos_iff] using ny)]
      exact hyl
    · have hd' : (startBit (survivor (pY-(i+2)) rY) : ℤ) ≤ startBit (survivor (pX-(i+2)) rX) := by
        exact_mod_cast hd
      linarith [eX.1, eY.1]

/-- `d` table steps from level `i+d` down to level `i`: the word only moves later and loses `2d` of `Def`. -/
theorem finite_steps : ∀ (d i : ℕ) {w xl : Word}, Ordered w → (∀ x ∈ w, i+d+1 ≤ x) →
    finiteLeaf (i+d) w = some xl →
    ∃ w', Ordered w' ∧ (∀ x ∈ w', i+1 ≤ x) ∧ Dom w w' ∧ Def w' + 2*d ≤ Def w ∧ finiteLeaf i w' = some xl
  | 0, i, w, xl, o, hw, h => ⟨w, o, by simpa using hw, dom_refl w, by simp, by simpa using h⟩
  | d+1, i, [], xl, _, _, h => by simp [finiteLeaf] at h
  | d+1, i, p::r, xl, o, hw, h => by
    have p2 : i+d+2 ≤ p := hw p (by simp)
    rw [show i+(d+1) = (i+d)+1 from rfl] at h
    simp only [finiteLeaf] at h
    split_ifs at h with hx
    have nx : 0 < (survivor (p-(i+d+2)) r).length := by
      simpa [List.length_pos_iff] using hx
    have so := ordered_survivor o (show p-(i+d+2) ≤ p by omega)
    obtain ⟨w', ow, hw', dw, dd, hl⟩ := finite_steps d i (List.pairwise_cons.mp so.1).2
      (fun x hx => by have := so.2 x hx; omega) h
    have e := def_step (L := i+d+1) o (show p-(i+d+2) + (i+d+1+1) = p by omega) nx
    refine ⟨w', ow, hw', dom_trans (dom_trans (dom_tail o) (surv_later (List.pairwise_cons.mp o).2 _)) dw, ?_, hl⟩
    have : ((p:ℤ)+1) ≤ startBit (survivor (p-(i+d+2)) r) := by exact_mod_cast e.2
    have p2' : (i:ℤ)+d+2 ≤ p := by exact_mod_cast p2
    have e1 := e.1
    push_cast at e1 ⊢; linarith

theorem half_dom {X Y xl : Word} (oX : Ordered X) (oY : Ordered Y) (d : Dom Y X)
    (hY : ∀ y ∈ Y, 1 ≤ y) (h : halfLeaf X = some xl) :
    ∃ yl, halfLeaf Y = some yl ∧ Def xl + (Def Y - Def X) ≤ Def yl := by
  match X, Y, d, h with
  | [], _, _, h => simp [halfLeaf] at h
  | pX::rX, [], d, _ => simp [Dom] at d
  | pX::rX, pY::rY, d, h =>
    obtain ⟨le, dt⟩ := dom_cons d
    have pY1 : 1 ≤ pY := hY pY (by simp)
    simp only [halfLeaf] at h
    split_ifs at h with hx
    have nx : 0 < rX.length := by simpa [List.length_pos_iff] using hx
    have ny : 0 < rY.length := by have := dt.1; omega
    have orX := (List.pairwise_cons.mp oX).2
    have orY := (List.pairwise_cons.mp oY).2
    rw [show pX-1 = (pY-1)+(pX-pY) by omega] at h
    obtain ⟨X', oX', -, dX, dd, hl⟩ := finite_steps (pX-pY) (pY-1) orX
      (fun x hx => by have := (List.pairwise_cons.mp oX).1 x hx; omega) h
    obtain ⟨yl, hyl, ineq⟩ := finite_dom (pY-1) oX' orY (dom_trans dt dX)
      (fun y hy => by have := (List.pairwise_cons.mp oY).1 y hy; omega) hl
    refine ⟨yl, ?_, ?_⟩
    · simp only [halfLeaf]; rw [if_neg (by simpa [List.length_pos_iff] using ny)]; exact hyl
    · have l0 : startBit rY ≤ startBit rX := by rw [startBit_eq nx, startBit_eq ny]; exact dt.2 0 nx ny
      have l0' : (startBit rY : ℤ) ≤ startBit rX := by exact_mod_cast l0
      have e1 : Def (pY::rY) = (rY.length:ℤ) + 1 - pY := by simp [Def]
      have e2 : Def (pX::rX) = (rX.length:ℤ) + 1 - pX := by simp [Def]
      have e3 : Def rY = (rY.length:ℤ) - startBit rY := rfl
      have e4 : Def rX = (rX.length:ℤ) - startBit rX := rfl
      have lc : (pY:ℤ) ≤ pX := by exact_mod_cast le
      have dd' : Def X' + 2*((pX:ℤ)-pY) ≤ Def rX := by
        have : ((pX - pY : ℕ) : ℤ) = (pX:ℤ) - pY := by omega
        rw [← this]; exact dd
      linarith

theorem upper_dom {X Y xl : Word} (oX : Ordered X) (oY : Ordered Y) (d : Dom Y X)
    (hY : ∀ y ∈ Y, 4 ≤ y) (h : upperLeaf X = some xl) :
    ∃ yl, upperLeaf Y = some yl ∧ Def xl + (Def Y - Def X) ≤ Def yl := by
  match X, Y, d, h with
  | [], _, _, h => simp [upperLeaf] at h
  | pX::rX, [], d, _ => simp [Dom] at d
  | pX::rX, pY::rY, d, h =>
    obtain ⟨le, dt⟩ := dom_cons d
    have pY4 : 4 ≤ pY := hY pY (by simp)
    simp only [upperLeaf] at h
    split_ifs at h with hx
    have nx : 0 < (survivor (pX-4) rX).length := by simpa [List.length_pos_iff] using hx
    have dS := surv_dom (sX := pX-4) (sY := pY-4) (List.pairwise_cons.mp oX).2 dt (by omega)
    have ny : 0 < (survivor (pY-4) rY).length := by have := dS.1; omega
    have sX := ordered_survivor oX (show pX-4 ≤ pX by omega)
    have sY := ordered_survivor oY (show pY-4 ≤ pY by omega)
    obtain ⟨yl, hyl, ineq⟩ := half_dom (List.pairwise_cons.mp sX.1).2 (List.pairwise_cons.mp sY.1).2 dS
      (fun y hy => by have := sY.2 y hy; omega) h
    have eX := def_step (L := 3) oX (show pX-4 + (3+1) = pX by omega) nx
    have eY := def_step (L := 3) oY (show pY-4 + (3+1) = pY by omega) ny
    have hd : startBit (survivor (pY-4) rY) ≤ startBit (survivor (pX-4) rX) := by
      rw [startBit_eq nx, startBit_eq ny]; exact dS.2 0 nx ny
    refine ⟨yl, ?_, ?_⟩
    · simp only [upperLeaf]; rw [if_neg (by simpa [List.length_pos_iff] using ny)]; exact hyl
    · have hd' : (startBit (survivor (pY-4) rY) : ℤ) ≤ startBit (survivor (pX-4) rX) := by
        exact_mod_cast hd
      linarith [eX.1, eY.1]

theorem leaf_not_limit {o : Option Word} (h : ¬ leafPass 1 o) : ∃ w, o = some w ∧ 1 < Def w := by
  cases o with
  | none => exact (h trivial).elim
  | some w => refine ⟨w, rfl, ?_⟩; simp only [leafPass, not_le] at h; unfold Def; omega

theorem leaf_not_fus {w : Word} (h : 2 < Def w) : ¬ leafPass 2 (some w) := by
  simp only [leafPass, not_le]; unfold Def at h; omega

theorem lead_ge {w : Word} {m : ℕ} (o : Ordered w) (b : value w ≤ bit m) : ∀ y ∈ w, m ≤ y := by
  cases w with
  | nil => simp
  | cons p r =>
    have hp : m ≤ p := by
      by_contra! lt
      linarith [(head_bounds o).1, bit_lt lt]
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hp
    · have := (List.pairwise_cons.mp o).1 y hy; omega

/-- Same finite table: a dominating word with larger `Def` is not fusible when the other is not a limit. -/
theorem compare_finite (i : ℕ) {X Y : Word} (vX : Valid X) (vY : Valid Y) (bY : value Y ≤ bit (i+1))
    (d : Dom Y X) (gain : Def X < Def Y) (nl : ¬ Limit (C i - value X))
    (bX : value X ≤ bit (i+1)) : ¬ IsFusible (C i - value Y) := by
  intro f
  obtain ⟨xl, hx, dx⟩ := leaf_not_limit (fun h => nl ((level_two_finite i X vX bX).2.mpr h))
  obtain ⟨yl, hy, dy⟩ := finite_dom i vX.1.1 vY.1.1 d (lead_ge vY.1.1 bY) hx
  have := (level_two_finite i Y vY bY).1.mp f
  rw [hy] at this
  exact leaf_not_fus (by linarith) this

/-- The `5/2` table (limit of the finite table). -/
theorem compare_half {X Y : Word} (vX : Valid X) (vY : Valid Y) (bX : value X ≤ 1/2) (bY : value Y ≤ 1/2)
    (d : Dom Y X) (gain : Def X < Def Y) (nl : ¬ Limit (5/2 - value X)) : ¬ IsFusible (5/2 - value Y) := by
  intro f
  obtain ⟨xl, hx, dx⟩ := leaf_not_limit (fun h => nl ((level_two_half X vX bX).2.mpr h))
  obtain ⟨yl, hy, dy⟩ := half_dom vX.1.1 vY.1.1 d (fun y hy => vY.1.2 y hy) hx
  have := (level_two_half Y vY bY).1.mp f
  rw [hy] at this
  exact leaf_not_fus (by linarith) this

/-- The `41/16` table (the run of `3/2`). -/
theorem compare_upper {X Y : Word} (vX : Valid X) (vY : Valid Y) (bX : value X ≤ 1/16) (bY : value Y ≤ 1/16)
    (d : Dom Y X) (gain : Def X < Def Y) (nl : ¬ Limit (41/16 - value X)) : ¬ IsFusible (41/16 - value Y) := by
  intro f
  obtain ⟨xl, hx, dx⟩ := leaf_not_limit (fun h => nl ((level_two_upper X vX bX).2.mpr h))
  have b4 : value Y ≤ bit 4 := by rw [show bit 4 = (1:ℚ)/16 by norm_num]; exact bY
  obtain ⟨yl, hy, dy⟩ := upper_dom vX.1.1 vY.1.1 d (lead_ge vY.1.1 b4) hx
  have := (level_two_upper Y vY bY).1.mp f
  rw [hy] at this
  exact leaf_not_fus (by linarith) this

/-! ## Carry estimate: the prefix of a sum costs at most all of one summand. -/

def pre (k : ℕ) (w : Word) : ℕ := (w.filter (· ≤ k)).length

private theorem filter_split (k : ℕ) (w : Word) :
    (w.filter (· ≤ k)).length + (w.filter (k < ·)).length = w.length := by
  induction w with
  | nil => rfl
  | cons i t ih =>
    by_cases h : i ≤ k
    · simp [List.filter_cons, h, Nat.not_lt.mpr h]; omega
    · simp [List.filter_cons, h, Nat.lt_of_not_le h]; omega

private theorem filter_value (k : ℕ) (w : Word) :
    value (w.filter (· ≤ k)) + value (w.filter (k < ·)) = value w := by
  induction w with
  | nil => simp
  | cons i t ih =>
    by_cases h : i ≤ k
    · simp [List.filter_cons, h, Nat.not_lt.mpr h]; linarith
    · simp [List.filter_cons, h, Nat.lt_of_not_le h]; linarith

private theorem scaled {w : Word} {K : ℕ} (ow : Ordered w) (hk : ∀ i ∈ w, i ≤ K) :
    ∃ n : ℕ, (n:ℚ) = value w * 2^K ∧ pc n = w.length := by
  refine ⟨numerator K w, ?_, ?_⟩
  · rw [← numerator_eq hk]; field_simp
  · cases w with
    | nil => simp [numerator, pc_zero]
    | cons _ _ => exact (numerator_stats ow hk).1

theorem carry_prefix {a b w : Word} (oa : Ordered a) (ob : Ordered b) (ow : Ordered w)
    (eq : value a + value b = value w) (k : ℕ) : pre k w ≤ a.length + pre k b := by
  have cg (s : Word) : ∀ i ∈ s.filter (· ≤ k), i ≤ k := fun i m => of_decide_eq_true (List.mem_filter.mp m).2
  obtain ⟨A, ha, pa⟩ := scaled (oa.filter _) (cg a)
  obtain ⟨B, hb, pb⟩ := scaled (ob.filter _) (cg b)
  obtain ⟨N, hn, pn⟩ := scaled (ow.filter _) (cg w)
  have x0 : (0:ℚ) < 2^k := by positivity
  have ft (s : Word) (os : Ordered s) : value (s.filter (k < ·)) * 2^k < 1 := by
    have h : value (s.filter (k < ·)) < 1/2^k :=
      value_lt (os.filter _) (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
    rwa [lt_div_iff₀ x0] at h
  have f0 (s : Word) : 0 ≤ value (s.filter (k < ·)) * 2^k := by positivity [value_nonneg (s.filter (k < ·))]
  have ev (s : Word) : value (s.filter (· ≤ k)) * 2^k + value (s.filter (k < ·)) * 2^k = value s * 2^k := by
    rw [← add_mul, filter_value]
  have eq' : value a * 2^k + value b * 2^k = value w * 2^k := by rw [← add_mul, eq]
  have ea := ev a; have eb := ev b; have ew := ev w
  have fa := ft a oa; have fb := ft b ob; have fw := ft w ow
  have ga := f0 a; have gb := f0 b; have gw := f0 w
  have low : A + B ≤ N := by
    have : (A:ℚ) + B < N + 1 := by rw [ha, hb, hn]; linarith
    have : A + B < N + 1 := by exact_mod_cast this
    omega
  have high : N ≤ A + B + 1 := by
    have : (N:ℚ) < A + B + 2 := by rw [ha, hb, hn]; linarith
    have : N < A + B + 2 := by exact_mod_cast this
    omega
  have sa := filter_split k a
  have pA : pc A + 0 ≤ (a.filter (· ≤ k)).length := by omega
  unfold pre
  rw [← pn, ← pb]
  by_cases az : a.filter (k < ·) = []
  · have e0 : value (a.filter (k < ·)) * 2^k = 0 := by rw [az]; simp
    have : (N:ℚ) < A + B + 1 := by rw [ha, hb, hn]; linarith
    have : N < A + B + 1 := by exact_mod_cast this
    have e : N = A + B := by omega
    have c := pc_add A B
    rw [← e] at c; omega
  · have pos : 0 < (a.filter (k < ·)).length := List.length_pos_iff.mpr az
    have c : pc N ≤ pc A + pc B + 1 := by
      rcases (show N = A + B ∨ N = A + B + 1 by omega) with e | e
      · have := pc_add A B; rw [← e] at this; omega
      · have h1 := pc_add (A+B) 1; have h2 := pc_add A B; rw [pc_one, ← e] at h1; omega
    omega

/-! ## Prefix counts and domination; the packaged carry comparison -/

theorem pre_cons (t a : ℕ) (r : Word) : pre t (a::r) = if a ≤ t then pre t r + 1 else pre t r := by
  unfold pre; by_cases h : a ≤ t <;> simp [List.filter_cons, h]

theorem pre_zero {t : ℕ} {w : Word} (h : ∀ x ∈ w, t < x) : pre t w = 0 := by
  unfold pre
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x hx; have := h x hx; simp; omega

theorem pre_all {t : ℕ} {w : Word} (h : ∀ x ∈ w, x ≤ t) : pre t w = w.length := by
  unfold pre; rw [List.filter_eq_self.mpr (fun x hx => by simpa using h x hx)]

theorem pre_le (t : ℕ) (w : Word) : pre t w ≤ w.length := List.length_filter_le _ _

theorem pre_append (t : ℕ) (v w : Word) : pre t (v ++ w) = pre t v + pre t w := by
  unfold pre; simp [List.filter_append]

theorem lt_pre_iff : ∀ {w : Word} (o : Ordered w) (k t : ℕ) (hk : k < w.length), k < pre t w ↔ w[k] ≤ t
  | [], _, k, t, hk => by simp at hk
  | a::r, o, k, t, hk => by
    have or' := (List.pairwise_cons.mp o).2
    rw [pre_cons]
    by_cases ha : a ≤ t
    · rw [if_pos ha]
      cases k with
      | zero => simp [ha]
      | succ k =>
        have := lt_pre_iff or' k t (by simpa using hk)
        simp only [List.getElem_cons_succ]; omega
    · rw [if_neg ha, pre_zero (fun x hx => by have := (List.pairwise_cons.mp o).1 x hx; omega)]
      cases k with
      | zero => simp; omega
      | succ k =>
        have hk' : k < r.length := by simp at hk; omega
        have := (List.pairwise_cons.mp o).1 (r[k]'hk') (List.getElem_mem _)
        simp only [List.getElem_cons_succ]; omega

/-- Prefix-count domination is bitwise domination. -/
theorem dom_of_pre {X Y : Word} (oX : Ordered X) (oY : Ordered Y) (h : ∀ t, pre t X ≤ pre t Y) : Dom Y X := by
  refine ⟨?_, fun k hx hy => ?_⟩
  · have e := pre_all (t := X.sum) (w := X) (fun x hx => List.le_sum_of_mem hx)
    have := h X.sum; have := pre_le X.sum Y; omega
  · exact (lt_pre_iff oY k X[k] hy).mp (lt_of_lt_of_le ((lt_pre_iff oX k X[k] hx).mpr le_rfl) (h _))

/-- The carry estimate, packaged: if `A+B = S0+X` with every bit of `S0` before `X` and
`|A| ≤ |S0|`, then `B` dominates `X` and has at least `|S0|-|A|` more bits. -/
theorem carry_dom {A B S0 X : Word} (oA : Ordered A) (oB : Ordered B) (oS : Ordered (S0 ++ X))
    (eq : value A + value B = value S0 + value X) (sep : ∀ x ∈ X, ∀ y ∈ S0, y < x)
    (e : A.length ≤ S0.length) : Dom B X ∧ X.length + (S0.length - A.length) ≤ B.length := by
  have oX : Ordered X := (List.pairwise_append.mp oS).2.1
  have c (t : ℕ) := carry_prefix oA oB oS (by rw [value_append]; exact eq) t
  constructor
  · refine dom_of_pre oX oB (fun t => ?_)
    have ct := c t
    rw [pre_append] at ct
    by_cases hx : pre t X = 0
    · omega
    · have x0 : 0 < X.length := by have := pre_le t X; omega
      have lt0 := (lt_pre_iff oX 0 t x0).mp (by omega)
      have hs : pre t S0 = S0.length :=
        pre_all (fun y hy => by have := sep X[0] (List.getElem_mem _) y hy; omega)
      omega
  · have ct := c ((S0 ++ X).sum + B.sum)
    rw [pre_append, pre_all (fun y hy => ?_), pre_all (fun y hy => ?_)] at ct
    · have := pre_le ((S0 ++ X).sum + B.sum) B; omega
    · have := List.le_sum_of_mem (show y ∈ S0 ++ X from List.mem_append_right _ hy); omega
    · have := List.le_sum_of_mem (show y ∈ S0 ++ X from List.mem_append_left _ hy); omega

/-- Different finite tables (compare the initial checkpoint of Y with checkpoint `d` of X):
X tested `d` levels deeper gains `2d` of `Def`. -/
theorem cross_finite (s d : ℕ) {X Y xl : Word} (oX : Ordered X) (oY : Ordered Y)
    (hX : ∀ x ∈ X, s+d+1 ≤ x) (hY : ∀ y ∈ Y, s+1 ≤ y) (dom : Dom Y X)
    (h : finiteLeaf (s+d) X = some xl) :
    ∃ yl, finiteLeaf s Y = some yl ∧ Def xl + (Def Y - Def X) + 2*d ≤ Def yl := by
  obtain ⟨X', oX', -, dX, dd, hl⟩ := finite_steps d s oX hX h
  obtain ⟨yl, hy, ineq⟩ := finite_dom s oX' oY (dom_trans dom dX) hY hl
  exact ⟨yl, hy, by linarith⟩

#print axioms level_two_finite
#print axioms level_two_half
#print axioms level_two_upper
#print axioms compare_finite
#print axioms compare_half
#print axioms compare_upper
#print axioms carry_prefix
#print axioms carry_dom
#print axioms cross_finite
end
end FusibleNumber.Theorem6
