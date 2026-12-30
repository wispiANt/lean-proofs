module
public import Anchors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace OrderGap
open Filter Topology
variable {n h k r m : ℕ}

abbrev Choices (k r : ℕ) := Bool → Fin (k-r) → Fin (r+1)

def free (i : Fin (k-r)) : Fin k := ⟨r+i.val,by omega⟩
def ctl (hr : r ≤ k) (j : Fin r) : Fin k := ⟨j.val,by omega⟩
def mark (hm : 2*k ≤ m+1) (i j : Fin k) : Fin m := ⟨i.val+j.val,by omega⟩

def level (a B : ℝ) (u : Fin (r+1)) :=
  threshold (2*a+B) (a+2*B) ((u.val : ℝ)+1/2)

def delta (w : Choices k r) (b : Bool) (i : Fin k) : ℝ :=
  if hi : i.val < r then (if b then (i.val : ℝ)+1 else -((i.val : ℝ)+1))
  else
    let x := level (param b i) (base k (!b)) (w b ⟨i.val-r, by omega⟩)
    if b then -x else x

theorem dfree (w : Choices k r) (b : Bool) (i : Fin (k-r)) :
    delta w b (free i) =
      let x := level (param b (free i)) (base k (!b)) (w b i)
      if b then -x else x := by
  simp [delta,free]

theorem dctl (hr : r ≤ k) (w : Choices k r) (b : Bool) (j : Fin r) :
    delta w (!b) (ctl hr j) = if b then -((j.val : ℝ)+1) else (j.val : ℝ)+1 := by
  cases b <;> simp [delta,ctl,j.isLt]

theorem level_cmp {a B : ℝ} (ha : 0 < a) (hb : 0 < B) (u : Fin (r+1)) (j : Fin r) :
    let y := (j.val : ℝ)+1
    let b := B+y
    let x := level a B u
    ((2*a+b)*y-(a+2*b)*x ≠ 0) ∧ (0 < (2*a+b)*y-(a+2*b)*x ↔ u.val ≤ j.val) := by
  let y := (j.val : ℝ)+1
  let s := (u.val : ℝ)+1/2
  let P := 2*a+B
  let Q := a+2*B
  have mon := threshold_strict (show 0 < P by unfold P; positivity)
    (show 0 < Q by unfold Q; positivity)
  have ys : y ∈ Set.Ici 0 := by unfold y; exact le_of_lt (by positivity)
  have ss : s ∈ Set.Ici 0 := by unfold s; exact le_of_lt (by positivity)
  have eq : threshold P Q y = (2*a+(B+y))*y/(a+2*(B+y)) := by
    unfold threshold P Q
    ring
  have den : 0 < a+2*(B+y) := by unfold y; positivity
  change ((2*a+(B+y))*y-(a+2*(B+y))*threshold P Q s ≠ 0) ∧
    (0 < (2*a+(B+y))*y-(a+2*(B+y))*threshold P Q s ↔ u.val ≤ j.val)
  by_cases h : u.val ≤ j.val
  · have t : s < y := by
      unfold s y
      linarith [show (u.val : ℝ) ≤ j.val by exact_mod_cast h]
    have p := mon ss ys t
    rw [eq,lt_div_iff₀ den,mul_comm (threshold _ _ _)] at p
    exact ⟨(sub_pos.mpr p).ne',iff_of_true (sub_pos.mpr p) h⟩
  have t : y < s := by
    unfold s y
    linarith [show (j.val : ℝ)+1 ≤ u.val by exact_mod_cast (Nat.lt_of_not_le h)]
  have p := mon ys ss t
  rw [eq,div_lt_iff₀ den,mul_comm (threshold _ _ _)] at p
  exact ⟨(sub_neg.mpr p).ne,iff_of_false (sub_neg.mpr p).not_gt h⟩

def moved (w : Choices k r) (t : ℝ) (b : Bool) (i : Fin k) :=
  move (param b i) t (delta w b i)

def readSide (b : Bool) (x : ℝ) := if b then x < 0 else 0 < x

theorem marker (hr : r ≤ k) (hm : 2*k ≤ m+1) (w : Choices k r)
    {t : ℝ} (ht : 0 < t) (b : Bool) (i : Fin (k-r)) (j : Fin r) :
    let z := det (moved w t b (free i)) (moved w t (!b) (ctl hr j))
      (cubic (negParam k (mark hm (free i) (ctl hr j))))
    z ≠ 0 ∧ (readSide b z ↔ (w b i).val ≤ j.val) := by
  let a := param b (free i)
  let B := base k (!b)
  let y := (j.val : ℝ)+1
  let x := level a B (w b i)
  have neg : negParam k (mark hm (free i) (ctl hr j)) = -a-(B+y) := by
    cases b <;> simp [a,B,y,base,negParam,mark,param,ctl] <;> ring
  have cmp := level_cmp (par_pos b (free i))
    (base_pos (!b) (Nat.zero_lt_of_lt (free i).isLt)) (w b i) j
  let D := (2*a+(B+y))*y-(a+2*(B+y))*x
  change D ≠ 0 ∧ (0 < D ↔ (w b i).val ≤ j.val) at cmp
  have h : param (!b) (ctl hr j) = B+y := rfl
  simp only [moved,dfree,dctl,h,neg]
  change let z := det (move a t (if b then -x else x)) (move (B+y) t (if b then -y else y)) (cubic (-a-(B+y)))
    z ≠ 0 ∧ (readSide b z ↔ (w b i).val ≤ j.val)
  rw [shifted_det]
  have eq : (2*a+(B+y))*(-y)-(a+2*(B+y))*(-x) = -D := by unfold D; ring
  cases b
  · exact ⟨mul_ne_zero ht.ne' cmp.1,(mul_pos_iff_of_pos_left ht).trans cmp.2⟩
  simp only [ite_true,eq,readSide]
  simp only [mul_neg,neg_lt_zero,neg_ne_zero]
  exact ⟨mul_ne_zero ht.ne' cmp.1,(mul_pos_iff_of_pos_left ht).trans cmp.2⟩

def assemble (e : Split n h k) (H : Drawing h) (p : Bool → Drawing k) : Drawing n :=
  fun l => Sum.elim H (Sum.elim (p false) (p true)) (e.symm l)

@[simp] theorem assemble_parts (e : Split n h k) (H : Drawing h) (p : Bool → Drawing k) (b) :
    row (parts e (assemble e H p)) b = (H,p b) := by
  cases b <;> simp [row,parts,site,assemble]

def witness (e : Split n h k) (H : Drawing h) (w : Choices k r) (t : ℝ) :=
  assemble e H (moved w t)

theorem witness_gp (e : Split n h k) (H : Drawing h)
    :
    ∀ᶠ t in Near, ∀ w : Choices k r, ∀ b,
      keep (atSlot (row (parts e (witness e H w t)) b)) (atSlot (H,center b)) := by
  simp only [eventually_all,witness,assemble_parts]
  intro w b
  let F := fun t => atSlot (H,moved w t b)
  have eq : F 0 = atSlot (H,center b) := by
    funext i
    cases i <;> simp [F,atSlot,moved,move,center,cubic]
  have c (i) : Continuous fun t => F t i := by
    cases i <;> simp only [F,atSlot,moved,move,Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  have hh := nearKeep F c
  rw [eq] at hh
  exact hh

theorem keep_flag (e : Split n h k) {f : Flag h k} (gp : GP (atSlot f)) {p q : Drawing n}
    (hk : keep q p) {b : Bool} (h : keep (atSlot (row (parts e p) b)) (atSlot f)) :
    row (parts e q) b ∈ flagEvent f := by
  intro i j l
  have hs := sign_of_keep h gp i j l
  have hg : GP (atSlot (row (parts e p) b)) := fun a c d ac ad cd =>
    (h _ _ _ (gp a c d ac ad cd)).nz (gp a c d ac ad cd)
  refine Iff.trans ?_ hs.1
  have key : keep (atSlot (row (parts e q) b)) (atSlot (row (parts e p) b)) := by
    intro a c d
    simp only [row_parts]
    exact hk _ _ _
  exact (sign_of_keep key hg i j l).1

def markerValue (e : Split n h k) (v : Layout h k m) (hr : r ≤ k) (hm : 2*k ≤ m+1)
    (q : Drawing n) (b : Bool) (i : Fin (k-r)) (j : Fin r) : ℝ :=
  det (q (index e (.inr (free i,b)))) (q (index e (.inr (ctl hr j,!b))))
    (q (index e (.inl (v (.inl (mark hm (free i) (ctl hr j)))))))

theorem read_marker (e : Split n h k) (v : Layout h k m) (hr : r ≤ k) (hm : 2*k ≤ m+1)
    (H : Drawing h) (hc : ∀ j, H (v (.inl j)) = cubic (negParam k j))
    (w : Choices k r) {t : ℝ} (ht : 0 < t) {q : Drawing n} (hq : keep q (witness e H w t))
    (b : Bool) (i : Fin (k-r)) (j : Fin r) :
    readSide b (markerValue e v hr hm q b i j) ↔ (w b i).val ≤ j.val := by
  have eq : markerValue e v hr hm (witness e H w t) b i j =
      det (moved w t b (free i)) (moved w t (!b) (ctl hr j))
        (cubic (negParam k (mark hm (free i) (ctl hr j)))) := by
    cases b <;> simp [markerValue,witness,assemble,index,hc]
  have key := marker hr hm w ht b i j
  have ne : markerValue e v hr hm (witness e H w t) b i j ≠ 0 := eq ▸ key.1
  have hs : S (markerValue e v hr hm q b i j) (markerValue e v hr hm (witness e H w t) b i j) :=
    hq _ _ _ ne
  rw [eq] at hs
  exact Iff.trans (by cases b; exact hs.1; exact hs.2) key.2

theorem same_marker (e : Split n h k) (v : Layout h k m) (hr : r ≤ k) (hm : 2*k ≤ m+1)
    {p q : Drawing n} (h : word p = word q) (b : Bool) (i : Fin (k-r)) (j : Fin r) :
    readSide b (markerValue e v hr hm p b i j) ↔ readSide b (markerValue e v hr hm q b i j) := by
  unfold markerValue
  cases b
  · exact all_signs h _ _ _
  simp only [readSide,ite_true]
  rw [sw,sw (q _),neg_lt_zero,neg_lt_zero]
  exact all_signs h _ _ _

theorem decode_level {a b : Fin (r+1)}
    (h : ∀ j : Fin r, a.val ≤ j.val ↔ b.val ≤ j.val) : a = b := by
  apply Fin.ext
  by_contra ne
  rcases Ne.lt_or_gt ne with ha|hb
  · have := (h ⟨a.val, by omega⟩).mp le_rfl
    exact ha.not_ge this
  have := (h ⟨b.val, by omega⟩).mpr le_rfl
  exact hb.not_ge this

theorem mixed_bound (e : Split n h k) (v : Layout h k m) (hn : 3 ≤ n)
    (hr : r ≤ k) (hm : 2*k ≤ m+1)
    (H : Drawing h) (hc : ∀ j, H (v (.inl j)) = cubic (negParam k j))
    (gp : ∀ b, GP (atSlot (H,center (k := k) b))) :
    (r+1)^(2*(k-r)) ≤
      (extensions e (H,center false) (H,center true)).words.card := by
  let s := extensions e (H,center false) (H,center true)
  obtain ⟨t,ht,hw⟩ := (positive_near.and (witness_gp (r := r) e H)).exists
  choose q hq keepq using fun w : Choices k r => simple_near hn (witness e H w t)
  have mem (w : Choices k r) : word (q w) ∈ s.words := by
    apply (s.exactOn _ (hq w)).mp
    exact ⟨keep_flag e (gp false) (keepq w) (hw w false),
      keep_flag e (gp true) (keepq w) (hw w true)⟩
  let enc := fun w : Choices k r => (⟨word (q w),mem w⟩ : ↥s.words)
  have inj : Function.Injective enc := by
    intro a b eq
    have eq' : word (q a) = word (q b) := congrArg Subtype.val eq
    funext c i
    apply decode_level
    intro j
    rw [← read_marker e v hr hm H hc a ht (keepq a) c i j,
      ← read_marker e v hr hm H hc b ht (keepq b) c i j]
    exact same_marker e v hr hm eq' c i j
  have card : Fintype.card (Choices k r) = (r+1)^(2*(k-r)) := by
    simp only [Choices,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_mul]
    rw [Nat.mul_comm (k-r)]
  rw [← card]
  exact (Fintype.card_le_of_injective enc inj).trans_eq (Fintype.card_coe _)

end OrderGap
