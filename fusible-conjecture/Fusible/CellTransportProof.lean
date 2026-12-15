module

public import Fusible.EndpointCover

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.CellTransport

open EnxLimit GapA2
open FusibleNumber.Theorem6

private def liftDigits (d : ℕ) (tail : Word) : Word := tail.map (d + ·)

private theorem lift_ordered {d : ℕ} {tail : Word} (h : Ordered tail) :
    Ordered (liftDigits d tail) := by
  exact List.pairwise_map.mpr (h.imp (fun h => by omega))

private theorem append_digits {w tail : Word} {d : ℕ} (hw : Digits w)
    (fine : ∀ i ∈ w, i ≤ d) (ht : Digits tail) :
    Digits (w ++ liftDigits d tail) := by
  refine ⟨List.pairwise_append.mpr ⟨hw.1, lift_ordered ht.1, ?_⟩, ?_⟩
  · intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    have := fine a ha
    have := ht.2 i hi
    omega
  · intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact hw.2 i h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      have := ht.2 j hj
      omega

private theorem append_valid {w tail : Word} {d : ℕ} (hw : Digits w)
    (fine : ∀ i ∈ w, i ≤ d) (ht : Valid tail) :
    Valid (w ++ liftDigits d tail) :=
  ⟨append_digits hw fine ht.1, by simp [liftDigits, ht.2]⟩

private theorem spacing {w : Word} (hw : Ordered w) (i k : ℕ) (h : i+k < w.length) :
    w[i]?.getD 0 + k ≤ w[i+k]?.getD 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₀ : i+k < w.length := by omega
    have step : w[i+k]?.getD 0 < w[i+(k+1)]?.getD 0 := by
      rw [List.getElem?_eq_getElem h₀, List.getElem?_eq_getElem h]
      exact hw.rel_get_of_lt (a := ⟨i+k,h₀⟩) (b := ⟨i+(k+1),h⟩) (by
        change i+k < i+(k+1); omega)
    have := ih h₀
    omega

private theorem lift_value (d : ℕ) (t : Word) : value (liftDigits d t) = bit d * value t := by
  induction t with
  | nil => simp [liftDigits]
  | cons i t ih =>
    simp only [liftDigits, List.map_cons, value_cons] at *
    have b : bit (d+i) = bit d * bit i := by simp [bit,pow_add]; ring
    rw [b, ih, mul_add]

/-- The finite prefix comparisons used by a source and target chart. -/
def Embeds (source target : Word) (d e : ℕ) : Prop :=
  let k := d-e
  target.length+k ≤ source.length ∧
    (∀ i : Fin target.length, source[i.val]?.getD 0 ≤ target[i.val]?.getD 0) ∧
    (0 < k → source[target.length+k-1]?.getD 0 ≤ e+k)

instance (source target : Word) (d e : ℕ) : Decidable (Embeds source target d e) := by
  unfold Embeds
  infer_instance

private theorem embeds_flat {w v t : Word} {d e : ℕ} (hw : Ordered w)
    (hwCap : ∀ i ∈ w, i ≤ d) (ht : Valid t) (check : Embeds w v d e) :
    Flat (w ++ liftDigits d t) (v ++ liftDigits e t) := by
  obtain ⟨len, first, edge⟩ := check
  unfold Flat liftDigits
  simp only [List.length_append, List.length_map]
  refine ⟨by omega, ?_⟩
  intro i hi
  by_cases prefixIndex : i < v.length
  · rw [List.getElem?_append_left (show i < w.length by omega), List.getElem?_append_left prefixIndex]
    exact first ⟨i,prefixIndex⟩
  rw [List.getElem?_append_right (show v.length ≤ i by omega)]
  have atT : i-v.length < t.length := by omega
  have tv : 0 < t[i-v.length]?.getD 0 := by
    rw [List.getElem?_eq_getElem atT]
    exact ht.1.2 _ (List.getElem_mem _)
  have lower : i-v.length+1 ≤ t[i-v.length]?.getD 0 := by
    have h₀ : 0 < t.length := by omega
    have hp : 0 < t[0]?.getD 0 := by
      rw [List.getElem?_eq_getElem h₀]
      exact ht.1.2 _ (List.getElem_mem _)
    have hh := spacing ht.1.1 0 (i-v.length) (by omega)
    simp only [Nat.zero_add] at hh
    omega
  simp only [List.getElem?_map,List.getElem?_eq_getElem atT,Option.map_some,Option.getD_some]
  by_cases sourcePrefix : i < w.length
  · rw [List.getElem?_append_left sourcePrefix]
    by_cases early : i < v.length+(d-e)
    · have h := edge (by omega)
      have span := spacing hw i (v.length+(d-e)-1-i) (by omega)
      rw [show i + (v.length+(d-e)-1-i) = v.length+(d-e)-1 by omega] at span
      simp only [List.getElem?_eq_getElem atT,Option.getD_some] at lower
      omega
    · have cap := hwCap w[i] (List.getElem_mem _)
      simp only [List.getElem?_eq_getElem sourcePrefix, List.getElem?_eq_getElem atT,Option.getD_some] at lower ⊢
      omega
  · rw [List.getElem?_append_right (show w.length ≤ i by omega)]
    have atW : i-w.length < t.length := by omega
    have span := spacing ht.1.1 (i-w.length) (w.length-v.length) (by omega)
    rw [show i-w.length+(w.length-v.length) = i-v.length by omega] at span
    simp only [List.getElem?_map,List.getElem?_eq_getElem atW,Option.map_some,Option.getD_some]
    simp only [List.getElem?_eq_getElem atW,List.getElem?_eq_getElem atT,Option.getD_some] at span
    omega

private theorem box_digits {N d : ℕ} {w : Word} {x : ℚ} (fine : ∀ i ∈ w, i ≤ d)
    (lo : Point N w - bit d < x) (hi : x < Point N w) (fx : IsFusible x) :
    ∃ t : Word, Valid t ∧ x = Point N (w ++ liftDigits d t) := by
  let k := hmax x
  let D := Point N w - x
  have gp : EnxLimit.Grid (Point N w) (d+k) := by
    unfold Point
    apply gSub _ (gUp (value_grid fine) (by omega))
    exact gUp (n := 0) ⟨(N : ℤ)+1, by push_cast; norm_num⟩ (Nat.zero_le _)
  have gd : EnxLimit.Grid D (d+k) := gSub gp (Splits.gridF fx (by dsimp [k]; omega))
  obtain ⟨u, ou, uv, uf⟩ := digits_of_grid k d D gd (by dsimp [D]; linarith)
    (by dsimp [D]; linarith)
  let t : Word := u.map (·-d)
  have eq : liftDigits d t = u := by
    simp only [liftDigits,t,List.map_map]
    conv_rhs => rw [← List.map_id u]
    apply List.map_congr_left
    intro i hi
    have := (uf i hi).1
    simp; omega
  have ht : Valid t := by
    refine ⟨⟨List.pairwise_map.mpr (ou.imp_of_mem (fun {a b} ha _ hab => ?_)), ?_⟩, ?_⟩
    · have := (uf a ha).1
      omega
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      have := (uf j hj).1
      omega
    · intro h
      have un : u = [] := by simpa [h,liftDigits] using eq.symm
      rw [un,value_nil] at uv
      dsimp [D] at uv
      linarith
  refine ⟨t,ht,?_⟩
  unfold Point
  rw [value_append,eq,uv]
  dsimp [D,Point]
  ring

private theorem cut_at_two {P : ℚ} (ih : IH P) (hP : (2 : ℚ) < P)
    {w : Word} (hw : Valid w) (fail : startBit w + 2 < w.length) :
    ∃ c : Cut 2 w, c.pre = w.take (startBit w+1) ∧
      hmax c.W = endBit (w.take (startBit w+1)) := by
  have trace : Failure 1 w (startBit w+1) 0 w := by
    cases w with
    | nil => exact (hw.2 rfl).elim
    | cons a r => exact Failure.leaf fail
  have eq : Point 2 w - 1 = Point 1 w := by unfold Point; norm_num; ring
  have hlow : ¬ IsFusible (Point 2 w - 1) := by
    rw [eq]
    exact trace.nonfusible hw ih (by have hh := (point_bounds (N := 1) hw).2; norm_num at hh; linarith)
  obtain ⟨c⟩ := geometric_cut (N := 2) le_rfl hw.1 hw.2 hlow
  have bound := cut_replay P 2 le_rfl (by simpa using hP) ih w hw hlow c _ _ _ trace
  have hc : c.pre = w.take (startBit w+1) := by
    calc
      c.pre = (c.pre ++ c.tail).take c.pre.length := List.take_left.symm
      _ = w.take c.pre.length := congrArg (List.take c.pre.length) c.split.symm
      _ = _ := by rw [bound.1]
  exact ⟨c,hc,by rw [← c.last,hc]⟩

private theorem append_split {a b : Word} {i : ℕ} (hi : i ≤ a.length) :
    (a ++ b).drop i = a.drop i ++ b := List.drop_append_of_le_length hi

/-- The explicit data for a single level-two chart exit. The retained prefix
is supplied as a certificate, along with the arithmetic of the carry. -/
structure Exit (w : Word) (M shift : ℕ) (u : Word) : Prop where
  fails : startBit w + 2 < w.length
  shift_eq : shift = startBit (w.drop (startBit w+1)) - endBit (w.take (startBit w+1))
  available : shift < (w.drop (startBit w+1)).length
  carry : ∃ e : Word,
    u = e ++ suffix (w.drop (startBit w+1)) shift ∧
    (M = 1 ∧ e = [] ∧ 2 - value (w.take (startBit w+1)) -
      bit (endBit (w.take (startBit w+1))) = 1 ∨
     M = 2 ∧ value e = value (w.take (startBit w+1)) +
      bit (endBit (w.take (startBit w+1))))

/-- Chart data accepts an identity chart at levels one and two, or a completed cut at level two. -/
inductive Chart (N : ℕ) (w : Word) (d : ℕ) : ℕ → ℕ → Word → Prop
  | identity : Chart N w d N 0 w
  | exit {M shift u} : N = 2 → Exit w M shift u → Chart N w d M shift u

private theorem exit_walk {P : ℚ} (ih : IH P) (hP : (2 : ℚ) < P)
    {w t u : Word} {d M s : ℕ} (hw : Digits w) (fine : ∀ i ∈ w, i ≤ d)
    (ht : Digits t) (hs : s ≤ d) (h : Exit w M s u)
    (room : s+1 < (w.drop (startBit w+1)).length ∨ t ≠ []) :
    Walk s (Point 2 (w ++ liftDigits d t)) (Point M (u ++ liftDigits (d-s) t)) := by
  let n := startBit w+1
  let pre := w.take n
  let q := w.drop n
  have hn : n < w.length := by have := h.fails; dsimp [n]; omega
  have hq : q ≠ [] := by
    intro h
    have e := congrArg List.length h
    simp [q] at e
    omega
  obtain ⟨a,r,qr⟩ : ∃ a r, q = a :: r := by cases hqr : q with
    | nil => exact (hq hqr).elim
    | cons a r => exact ⟨a,r,rfl⟩
  let z := w ++ liftDigits d t
  have hv : Valid z := ⟨append_digits hw fine ht, by
    intro hz
    have hh := congrArg List.length hz
    have hf := h.fails
    simp only [z,List.length_append,List.length_nil] at hh
    omega⟩
  have hz0 : startBit z = startBit w := by
    cases w with
    | nil => simp at hn
    | cons => rfl
  have hz : startBit z + 2 < z.length := by
    have hp := h.fails
    rw [hz0]
    simp only [z, List.length_append]
    omega
  obtain ⟨c,hpre,hW⟩ := cut_at_two ih hP hv hz
  have cp : c.pre = pre := by rw [hpre,hz0]; exact List.take_append_of_le_length hn.le
  have cz : hmax c.W = endBit pre := by rw [← cp, c.last]
  have ct : c.tail = a :: (r ++ liftDigits d t) := by
    have eq := c.split
    rw [cp] at eq
    apply List.append_cancel_left (as := pre)
    rw [← eq]
    dsimp only [z,pre]
    rw [← List.cons_append, ← qr, ← List.append_assoc, List.take_append_drop]
  have hstep : s = a - hmax c.W := by
    have he : startBit q = a := by rw [qr]; rfl
    have H := h.shift_eq
    change s = startBit q - endBit pre at H
    rwa [he,← cz] at H
  have hlen : s ≤ r.length := by
    have hh := h.available
    change s < q.length at hh
    rw [qr,List.length_cons] at hh
    omega
  have hlong : a - hmax c.W < (r ++ liftDigits d t).length := by
    rw [← hstep,List.length_append]
    simp only [liftDigits,List.length_map]
    rcases room with ir | tailNE
    · change s+1 < q.length at ir
      rw [qr,List.length_cons] at ir
      omega
    · have hp := List.length_pos_iff.mpr tailNE
      omega
  have hord : Ordered c.tail :=
    (List.pairwise_append.mp (c.split ▸ hv.1.1)).2.1
  have walk := block_exits c ct hord hlong
  change Walk (a-hmax c.W) (Point 2 z) (c.W+1-value (survivor (a-hmax c.W) (r++liftDigits d t))) at walk
  rw [← hstep] at walk
  have htMap : (liftDigits d t).map (·-s) = liftDigits (d-s) t := by
    simp only [liftDigits,List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    omega
  have hvMap : survivor s (r ++ liftDigits d t) =
      suffix q s ++ liftDigits (d-s) t := by
    rw [survivor,append_split hlen,List.map_append,htMap,qr,suffix_cons,survivor]
  obtain ⟨e,hu,carry⟩ := h.carry
  have hWValue : c.W = 2 - value pre - bit (endBit pre) := by
    have hp := c.prefixValue
    rw [cp] at hp
    change value pre = (2 : ℚ) - Z c.W at hp
    unfold Z at hp
    rw [Cell.two_gapOf,cz] at hp
    linarith
  have hWCarry : c.W = (M : ℚ) - value e := by
    rcases carry with ⟨rfl,rfl,he⟩ | ⟨rfl,he⟩
    · change (2 : ℚ) - value pre - bit (endBit pre) = 1 at he
      rw [hWValue,he,value_nil]; norm_num
    · change value e = value pre + bit (endBit pre) at he
      rw [hWValue,he]; norm_num; ring
  have eq : Point M (u ++ liftDigits (d-s) t) =
      c.W+1-value (survivor s (r++liftDigits d t)) := by
    unfold Point
    rw [hu,hvMap,List.append_assoc,value_append,hWCarry]
    ring
  exact eq.symm ▸ walk

private theorem chart_walk {P : ℚ} (ih : IH P) (hP : (2 : ℚ) < P)
    {N M d s : ℕ} {w u t : Word} (chart : Chart N w d M s u)
    (hw : Digits w) (fine : ∀ i ∈ w, i ≤ d) (ht : Valid t) (hs : s ≤ d) :
    Walk s (Point N (w ++ liftDigits d t)) (Point M (u ++ liftDigits (d-s) t)) := by
  cases chart with
  | identity => simpa using Walk.refl (Point N (w ++ liftDigits d t))
  | exit hN ex => subst N; exact exit_walk ih hP hw fine ht.1 hs ex (Or.inr ht.2)

private theorem upward {a : ℚ} (ha : IsFusible a) (k : ℕ) : IsFusible (a + k) := by
  induction k with
  | zero => simpa using ha
  | succ k ih => simpa [Nat.cast_succ,add_assoc] using add_one ih

/-- Verified translation of both the open part of a cell and its roof.
The roof certificate can be supplied independently of the selected open chart. -/
theorem box_shift_of_charts {P A B : ℚ} (ih : IH P) (hP : (3 : ℚ) ≤ P)
    {N M Ns Mt d s z : ℕ} {w v u t : Word}
    (src : Chart N w d Ns s u) (dst : Chart M v d Mt z t)
    (srcRoof : Point N w = A) (dstRoof : Point M v = B)
    (srcBelow : A ≤ P) (roof : IsFusible B)
    (hw : Digits w) (hv : Digits v) (hu : Digits u) (ht : Digits t)
    (capW : ∀ i ∈ w, i ≤ d) (capV : ∀ i ∈ v, i ≤ d)
    (capU : ∀ i ∈ u, i ≤ d-s) (capT : ∀ i ∈ t, i ≤ d-z)
    (sd : s ≤ d) (zd : z ≤ d)
    (levels : 1 ≤ Ns ∧ Ns ≤ Mt ∧ Mt ≤ 2)
    (check : Embeds u t (d-s) (d-z)) : BoxShift A d (A-B) := by
  intro x lo hi fx
  rcases hi.eq_or_lt with rfl | hi
  · convert roof using 1; ring
  obtain ⟨r,hr,hx⟩ := box_digits capW (srcRoof.symm ▸ lo) (srcRoof.symm ▸ hi) fx
  have srcWalk := chart_walk ih (by linarith) src hw capW hr sd
  have dstWalk := chart_walk ih (by linarith) dst hv capV hr zd
  have fSrc := (srcWalk.forward ih (hx ▸ hi.trans_le srcBelow) (hx ▸ fx)).1
  have fUp : IsFusible (Point Mt (u ++ liftDigits (d-s) r)) := by
    have hf := upward fSrc (Mt-Ns)
    rw [Point, Nat.cast_sub levels.2.1] at hf
    convert hf using 1
    unfold Point
    ring
  have vu := append_valid hu capU hr
  have vt := append_valid ht capT hr
  have flat := embeds_flat hu.1 capU hr check
  have fT : IsFusible (Point Mt (t ++ liftDigits (d-z) r)) := by
    by_cases one : Mt = 1
    · subst Mt
      cases hu' : u ++ liftDigits (d-s) r with
      | nil => exact (vu.2 hu').elim
      | cons a as =>
        cases ht' : t ++ liftDigits (d-z) r with
        | nil => exact (vt.2 ht').elim
        | cons b bs =>
          rw [hu', ht'] at flat
          exact (ht' ▸ (level_one_dominance (hu' ▸ vu.1) (ht' ▸ vt.1) flat).1 (hu' ▸ fUp))
    · have two : Mt = 2 := by omega
      subst Mt
      exact ((repaired_theorem6.2.2 P 2 le_rfl (by norm_num; linarith) ih).2.2.1.1
        _ _ vu vt ((point_bounds vu).2.trans_le (by norm_num; exact hP)) fUp).1 flat
  have ff := dstWalk.inverse fT
  have eq : Point M (v ++ liftDigits d r) = x-(A-B) := by
    rw [hx]
    unfold Point at srcRoof dstRoof ⊢
    rw [value_append,value_append]
    linarith
  exact eq ▸ ff

/-- The locally checkable arithmetic of an exit, with its carried prefix. -/
def ExitCheck (w : Word) (M shift : ℕ) (u e : Word) : Prop :=
  let head := w.take (startBit w+1)
  let tail := w.drop (startBit w+1)
  startBit w+2 < w.length ∧ shift = startBit tail - endBit head ∧ shift < tail.length ∧
    u = e ++ suffix tail shift ∧
    (M = 1 ∧ e = [] ∧ 2 - value head - bit (endBit head) = (1 : ℚ) ∨
     M = 2 ∧ value e = value head + bit (endBit head))

instance (w : Word) (M s : ℕ) (u e : Word) : Decidable (ExitCheck w M s u e) := by
  unfold ExitCheck
  infer_instance

private theorem ExitCheck.sound {w u e : Word} {M s : ℕ} (h : ExitCheck w M s u e) :
    Exit w M s u :=
  ⟨h.1,h.2.1,h.2.2.1,⟨e,h.2.2.2⟩⟩

/-- Decidable ordered positive digits within the specified grid. -/
def WordCheck (d : ℕ) (w : Word) : Prop :=
  w.Pairwise (· < ·) ∧ ∀ i : Fin w.length, 0 < w[i.val] ∧ w[i.val] ≤ d

instance (d : ℕ) (w : Word) : Decidable (WordCheck d w) := by
  unfold WordCheck
  infer_instance

private theorem WordCheck.sound {d : ℕ} {w : Word} (h : WordCheck d w) :
    Digits w ∧ ∀ i ∈ w, i ≤ d := by
  refine ⟨⟨h.1, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hi
    exact (h.2 ⟨j,hj⟩).1
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hi
    exact (h.2 ⟨j,hj⟩).2

private theorem stop_roof {P : ℚ} (ih : IH P) (hP : (2 : ℚ) < P)
    {w : Word} (hw : Valid w) (fail : startBit w+2 < w.length)
    (short : (w.drop (startBit w+1)).length ≤
      startBit (w.drop (startBit w+1)) - endBit (w.take (startBit w+1)) + 1) :
    IsFusible (Point 2 w) := by
  obtain ⟨c,pre,hW⟩ := cut_at_two ih hP hw fail
  have tl : c.tail = w.drop (startBit w+1) := by
    have h := congrArg (List.drop c.pre.length) c.split
    rw [List.drop_left] at h
    have len : c.pre.length = startBit w+1 := by
      rw [pre,List.length_take,Nat.min_eq_left (by omega)]
    rw [len] at h
    exact h.symm
  obtain ⟨a,r,tail⟩ : ∃ a r, c.tail = a :: r := by
    cases hc : c.tail with
    | nil => exact (c.tailNonempty hc).elim
    | cons a r => exact ⟨a,r,rfl⟩
  have hs := short
  rw [← tl,tail,← hW] at hs
  change r.length+1 ≤ a - hmax c.W + 1 at hs
  have hn : r ≠ [] := by
    intro e
    have h := congrArg List.length c.split
    rw [List.length_append,pre,tail,e,List.length_take,List.length_cons,List.length_nil] at h
    rw [Nat.min_eq_left (by omega)] at h
    omega
  have ho : Ordered c.tail := (List.pairwise_append.mp (c.split ▸ hw.1.1)).2.1
  obtain ⟨_,walk,_,atBottom⟩ := block_stops c tail ho hn (by omega)
  exact walk.inverse atBottom.1

/-- Each carried prefix in the list certifies one full exit of a nonempty roof word. -/
def RoofCheck (N : ℕ) (w : Word) (trace : List Word) : Prop :=
  WordCheck (endBit w) w ∧ 1 ≤ N ∧ N ≤ 2 ∧
  (w = [] ∨ w.length ≤ startBit w+2 ∨
    (N = 2 ∧
      let tail := w.drop (startBit w+1)
      let s := startBit tail - endBit (w.take (startBit w+1))
      tail.length ≤ s+1 ∨
      match trace with
      | [] => False
      | e :: rest =>
        let M := if e = [] then 1 else 2
        let u := e ++ suffix tail s
        ExitCheck w M s u e ∧ RoofCheck M u rest))
termination_by structural trace

instance (N : ℕ) (w : Word) (trace : List Word) : Decidable (RoofCheck N w trace) := by
  induction trace generalizing N w with
  | nil =>
    rw [RoofCheck]
    dsimp
    infer_instance
  | cons e rest ih =>
    rw [RoofCheck]
    dsimp
    letI : ∀ (M : ℕ) (u : Word), Decidable (RoofCheck M u rest) := ih
    infer_instance

private theorem terminal_roof {P : ℚ} (ih : IH P) (hP : (2 : ℚ) < P)
    {N : ℕ} {w : Word} (hw : Digits w) (hn : 1 ≤ N) (hn' : N ≤ 2)
    (h : w = [] ∨ w.length ≤ startBit w+2 ∨
      N = 2 ∧ (w.drop (startBit w+1)).length ≤
        startBit (w.drop (startBit w+1)) - endBit (w.take (startBit w+1)) + 1) :
    IsFusible (Point N w) := by
  have bottom (budget : w.length ≤ startBit w+2) : IsFusible (Point N w) := by
    cases w with
    | nil => simpa [Point] using integer_fusible (N+1)
    | cons a r =>
      have f := (level_one hw).1.mpr budget
      by_cases h1 : N = 1
      · simpa [h1] using f
      · have h2 : N = 2 := by omega
        subst N
        convert add_one f using 1
        unfold Point
        norm_num; ring
  rcases h with rfl | budget | ⟨hN,short⟩
  · simpa [Point] using integer_fusible (N+1)
  · exact bottom budget
  · by_cases fail : startBit w+2 < w.length
    · subst N
      exact stop_roof ih hP ⟨hw, by intro h; simp [h] at fail⟩ fail short
    · exact bottom (Nat.le_of_not_gt fail)

/-- Soundness of the closed endpoint check. -/
theorem roof_check_sound {P : ℚ} (ih : IH P) (hP : (2 : ℚ) < P)
    {N : ℕ} {w : Word} {trace : List Word} (h : RoofCheck N w trace) : IsFusible (Point N w) := by
  induction trace generalizing N w with
  | nil =>
    rw [RoofCheck] at h
    obtain ⟨checked,nlow,nhigh,hor⟩ := h
    rcases hor with e | b | ⟨hN,sh | no⟩
    · exact terminal_roof ih hP checked.sound.1 nlow nhigh (Or.inl e)
    · exact terminal_roof ih hP checked.sound.1 nlow nhigh (Or.inr (Or.inl b))
    · exact terminal_roof ih hP checked.sound.1 nlow nhigh (Or.inr (Or.inr ⟨hN,sh⟩))
    · exact no.elim
  | cons e rest rec =>
    rw [RoofCheck] at h
    obtain ⟨checked,nlow,nhigh,hor⟩ := h
    rcases hor with e' | b | ⟨hN,sh | step⟩
    · exact terminal_roof ih hP checked.sound.1 nlow nhigh (Or.inl e')
    · exact terminal_roof ih hP checked.sound.1 nlow nhigh (Or.inr (Or.inl b))
    · exact terminal_roof ih hP checked.sound.1 nlow nhigh (Or.inr (Or.inr ⟨hN,sh⟩))
    · by_cases equiv : (w.drop (startBit w+1)).length ≤
          startBit (w.drop (startBit w+1)) - endBit (w.take (startBit w+1)) + 1
      · exact terminal_roof ih hP checked.sound.1 nlow nhigh (Or.inr (Or.inr ⟨hN,equiv⟩))
      · subst N
        dsimp at step
        let s := startBit (w.drop (startBit w+1)) - endBit (w.take (startBit w+1))
        let d := max s (endBit w)
        have fine : ∀ i ∈ w, i ≤ d := fun i hi => (checked.sound.2 i hi).trans (le_max_right _ _)
        have hs : s ≤ d := le_max_left _ _
        have ht : Digits [] := ⟨.nil, by simp⟩
        have walk := exit_walk ih hP checked.sound.1 fine ht hs step.1.sound (Or.inl (Nat.lt_of_not_ge equiv))
        have ff := rec step.2
        simpa [liftDigits] using walk.inverse (by simpa [liftDigits] using ff)

/-- A chart selected from a roof word. The terminal numerical data is independently checked. -/
structure ChartData where
  level : ℕ
  shift : ℕ
  word : Word
  carry : Word

def ChartCheck (N : ℕ) (w : Word) (c : ChartData) : Prop :=
  (c.level = N ∧ c.shift = 0 ∧ c.word = w) ∨
    (N = 2 ∧ ExitCheck w c.level c.shift c.word c.carry)

instance (N : ℕ) (w : Word) (c : ChartData) : Decidable (ChartCheck N w c) := by
  unfold ChartCheck
  infer_instance

private theorem ChartCheck.sound {N d : ℕ} {w : Word} {c : ChartData}
    (h : ChartCheck N w c) : Chart N w d c.level c.shift c.word := by
  cases c with
  | mk l s u e =>
    rcases h with ⟨hh,hs,hw⟩ | ⟨hN,exit⟩
    · dsimp at hh hs hw
      subst l s u
      exact .identity
    · exact .exit hN exit.sound

structure CellData where
  level : ℕ
  word : Word
  chart : ChartData
  roofTrace : List Word := []

def CellCheck (d : ℕ) (A : ℚ) (c : CellData) : Prop :=
  Point c.level c.word = A ∧
    WordCheck d c.word ∧ ChartCheck c.level c.word c.chart ∧ c.chart.shift ≤ d ∧
    WordCheck (d-c.chart.shift) c.chart.word

instance (d : ℕ) (A : ℚ) (c : CellData) : Decidable (CellCheck d A c) := by
  unfold CellCheck
  infer_instance

def TransportCheck (d : ℕ) (A B : ℚ) (source target : CellData) : Prop :=
  CellCheck d A source ∧ CellCheck d B target ∧
    RoofCheck target.level target.word target.roofTrace ∧
    (1 ≤ source.chart.level ∧ source.chart.level ≤ target.chart.level ∧ target.chart.level ≤ 2) ∧
    Embeds source.chart.word target.chart.word (d-source.chart.shift) (d-target.chart.shift)

instance (d : ℕ) (A B : ℚ) (source target : CellData) :
    Decidable (TransportCheck d A B source target) := by
  unfold TransportCheck
  infer_instance

theorem transport_check_sound {P A B : ℚ} (ih : IH P) (hP : (3 : ℚ) ≤ P)
    {d : ℕ} {source target : CellData} (hA : A ≤ P) (h : TransportCheck d A B source target) :
    BoxShift A d (A-B) := by
  obtain ⟨⟨srcEq,srcWord,srcChart,srcShift,srcFine⟩,
    ⟨dstEq,dstWord,dstChart,dstShift,dstFine⟩,roof,levels,embed⟩ := h
  exact box_shift_of_charts ih hP srcChart.sound dstChart.sound srcEq dstEq hA
    (dstEq ▸ roof_check_sound ih (by linarith) roof)
    srcWord.sound.1 dstWord.sound.1 srcFine.sound.1 dstFine.sound.1
    srcWord.sound.2 dstWord.sound.2 srcFine.sound.2 dstFine.sound.2 srcShift dstShift levels embed

/-- Translations either leave the arm unchanged or supply two word charts. -/
def ArmCheck (d : ℕ) (A B : ℚ) : Option (CellData × CellData) → Prop
  | none => A = B
  | some (src,dst) => TransportCheck d A B src dst

instance (d : ℕ) (A B : ℚ) (trace : Option (CellData × CellData)) :
    Decidable (ArmCheck d A B trace) := by
  cases trace with
  | none => unfold ArmCheck; infer_instance
  | some data => cases data; unfold ArmCheck; infer_instance

private theorem arm_sound (d : ℕ) (A B : ℚ) (hA : A ≤ 3073/1024)
    (trace : Option (CellData × CellData)) (h : ArmCheck d A B trace) :
    BoxShift A d (A-B) := by
  cases trace with
  | none =>
    change A = B at h
    subst B
    intro x _ _ fx
    simpa using fx
  | some data =>
    obtain ⟨src,dst⟩ := data
    exact transport_check_sound (P := 3073/1024)
      (fun x fx hx => good_first_band ⟨x,fx⟩ hx) (by norm_num) hA h

structure WordRow where
  m : ℕ
  j : ℕ
  k : ℕ
  x : ℚ
  y : ℚ
  centerNumerator : ℕ
  left : Option (CellData × CellData)
  right : Option (CellData × CellData)

def WordRow.roofA (row : WordRow) : ℚ := (row.j : ℚ)/2^row.m
def WordRow.roofB (row : WordRow) : ℚ := (row.k : ℚ)/2^row.m
def WordRow.center (row : WordRow) : ℚ := (row.centerNumerator : ℚ)/2048

def WordRowCheck (row : WordRow) : Prop :=
  let A := row.roofA
  let B := row.roofB
  let W := row.center
  A+B = 2*(3073/1024)-1+bit row.m ∧
    A ≤ 3073/1024 ∧ B ≤ 3073/1024 ∧
    ArmCheck row.m A row.x row.left ∧ ArmCheck row.m B row.y row.right ∧
    row.x-row.y+bit row.m ≤ 1 ∧ row.y-row.x+bit row.m ≤ 1 ∧
    W = 3073/1024-((A-row.x)+(B-row.y))/2 ∧ 2 ≤ W ∧ W ≤ 6145/2048

instance (row : WordRow) : Decidable (WordRowCheck row) := by
  unfold WordRowCheck
  infer_instance

/-- Soundness of one numerical row, including the center price. -/
theorem word_row_sound (row : WordRow) (h : WordRowCheck row) :
    EndpointCellBound row.m row.roofA (2*(3073/1024)-1+bit row.m-row.roofA) := by
  obtain ⟨sum,la,lb,left,right,lega,legb,eq,lo,hi⟩ := h
  have hb : row.roofB = 2*(3073/1024)-1+bit row.m-row.roofA := by linarith
  rw [← hb]
  exact endpoint_cell_translate
    (⟨row.j,by simp [WordRow.roofA]⟩) (⟨row.k,by simp [WordRow.roofB]⟩)
    (arm_sound _ _ _ la _ left) (arm_sound _ _ _ lb _ right) lega legb eq
    (⟨row.centerNumerator,by norm_num [WordRow.center]⟩) lo hi

end FusibleNumber.TheoremC.HeightBridge.EB.CellTransport

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CellTransport.box_shift_of_charts

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CellTransport.transport_check_sound

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.CellTransport.word_row_sound
