module
public import Perturb
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace OrderGap
open Filter Topology

variable {h k m : ℕ}

abbrev Center (k : ℕ) := Bool × Fin k
abbrev Corner (k : ℕ) := Center k × Fin 3
abbrev Layout (h k m : ℕ) := (Fin m ⊕ Corner k) ≃ Fin h

def base (k : ℕ) (b : Bool) : ℝ := if b then 30*k else 10*k
def param (b : Bool) (i : Fin k) := base k b + (i.val + 1 : ℝ)
def negParam (k : ℕ) (j : Fin m) : ℝ := -(40*k + (j.val : ℝ) + 2)
def center (b : Bool) (i : Fin k) := cubic (param b i)
def vertex (e : Layout h k m) (b : Bool) (i : Fin k) (a : Fin 3) :=
  e (.inr ((b,i),a))

theorem sbounds (b : Bool) (i : Fin k) :
    base k b < param b i ∧ param b i ≤ base k b + k := by
  have h : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
  unfold param
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]

theorem base_pos (b : Bool) (hk : 0 < k) : 0 < base k b := by
  cases b <;> simp [base] <;> positivity

theorem par_pos (b : Bool) (i : Fin k) : 0 < param b i :=
  (base_pos b (Nat.zero_lt_of_lt i.isLt)).trans (sbounds b i).1

theorem param_inj {b c : Bool} {i j : Fin k} (e : param b i = param c j) :
    (b,i) = (c,j) := by
  have a := sbounds b i
  have d := sbounds c j
  have hk : 0 < (k : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  cases b <;> cases c <;> simp [base] at a d ⊢
  · simp [param] at e; exact Fin.ext e
  · linarith
  · linarith
  simp [param] at e; exact Fin.ext e

theorem center_det {i j l : Fin k} {b c : Bool}
    (a : i ≠ j) (d : (c,l) ≠ (b,i)) (e : (c,l) ≠ (b,j)) :
    det (center b i) (center b j) (center c l) ≠ 0 := by
  unfold center
  rw [cubic_det]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr fun h => a (congrArg Prod.snd (param_inj h.symm)))
    (sub_ne_zero.mpr fun h => d (param_inj h)))
    (sub_ne_zero.mpr fun h => e (param_inj h)))
    (add_pos (add_pos (par_pos _ _) (par_pos _ _)) (par_pos _ _)).ne'

def δx (a : Fin 3) : ℝ := if a = 0 then 1 else if a = 1 then -1 else 0
def δy (a : Fin 3) : ℝ := if a = 0 then 0 else if a = 1 then 1 else -1

def corner (p : Point) (a : Fin 3) (t : ℝ) : Point :=
  (p.1+t*δx a, p.2+t*δy a)

@[simp] theorem corner_zero (p : Point) (a : Fin 3) : corner p a 0 = p := by simp [corner]

theorem inside_corner (p : Point) {t : ℝ} (ht : 0 < t) :
    Inside (corner p 0 t) (corner p 1 t) (corner p 2 t) p := by
  simp [Inside,det,corner,δx,δy]
  constructor
  all_goals repeat' first | constructor | nlinarith [sq_pos_of_pos ht]

def crossDir (p : Point) (a : Fin 3) (q : Point) :=
  δx a * (q.2-p.2) - δy a * (q.1-p.1)

theorem cross_ne {x y : ℝ} (ne : x ≠ y) (a : Fin 3) :
    crossDir (cubic x) a (cubic y) ≠ 0 := by
  have lt {x y : ℝ} (h : x < y) : x^3 < y^3 := (Odd.strictMono_pow (by decide : Odd 3)) h
  rcases ne.lt_or_gt with h | h <;> have := lt h <;> fin_cases a <;>
    norm_num [crossDir, δx, δy, cubic] <;> linarith

def rough (e : Layout h k m) (t : ℝ) : Drawing h :=
  fun z => Sum.elim (fun j => cubic (negParam k j))
    (fun p : Corner k => corner (center p.1.1 p.1.2) p.2 t) (e.symm z)

def draft (e : Layout h k m) (b : Bool) (t : ℝ) : Flag h k := (rough e t, center b)

@[simp] theorem rough_v (e : Layout h k m) (t : ℝ) (b : Bool) (i : Fin k) (a : Fin 3) :
    rough e t (vertex e b i a) = corner (center b i) a t := by simp [rough,vertex]

@[simp] theorem rough_c (e : Layout h k m) (t : ℝ) (j : Fin m) :
    rough e t (e (.inl j)) = cubic (negParam k j) := by simp [rough]

def farParam (e : Layout h k m) (a : Fin h) : ℝ :=
  Sum.elim (negParam k) (fun _ => -(100*(k : ℝ)+a.val+1)) (e.symm a)

@[simp] theorem far_c (e : Layout h k m) (j : Fin m) :
    farParam e (e (.inl j)) = negParam k j := by simp [farParam]

theorem far_bounds (hm : m ≤ 3*k) (e : Layout h k m) (a : Fin h) :
    farParam e a ≤ -100*(k : ℝ) ∨
      -45*(k : ℝ) ≤ farParam e a ∧ farParam e a ≤ -40*(k : ℝ) := by
  unfold farParam
  cases e.symm a with
  | inl j =>
    have h1 : (j.val : ℝ) + 1 ≤ 3*k := by exact_mod_cast (j.isLt.trans_le hm)
    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := j.isLt.trans_le hm; omega)
    simp only [Sum.elim_inl,negParam]
    right
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j.val]
  | inr j =>
    left
    simp only [Sum.elim_inr]
    linarith [Nat.cast_nonneg (α := ℝ) a.val]

theorem far_inj (hm : m ≤ 3*k) (e : Layout h k m) : Function.Injective (farParam e) := by
  intro x y
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  have aux (i : Fin m) (j : Corner k) :
      farParam e (e (.inl i)) ≠ farParam e (e (.inr j)) := by
    have h : (i.val : ℝ) + 1 ≤ 3*k := by exact_mod_cast (i.isLt.trans_le hm)
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := i.isLt.trans_le hm; omega)
    simp [farParam,negParam]
    linarith [Nat.cast_nonneg (α := ℝ) (e (.inr j)).val]
  cases a with
  | inl i =>
    cases b with
    | inl j => simp [negParam, Fin.ext_iff]
    | inr j => exact fun h => (aux i j h).elim
  | inr i =>
    cases b with
    | inl j => exact fun h => (aux j i h.symm).elim
    | inr j =>
      intro h
      apply Fin.ext
      simpa [farParam] using h

def far (e : Layout h k m) (b : Bool) : Flag h k := (fun a => cubic (farParam e a), center b)

theorem far_gp (hk : 0 < k) (hm : m ≤ 3*k) (e : Layout h k m) (b : Bool) :
    GP (atSlot (far e b)) := by
  let r : Slot h k → ℝ := Sum.elim (farParam e) (param b)
  have he : atSlot (far e b) = fun i => cubic (r i) := by funext i; cases i <;> rfl
  rw [he]
  have pos : 0 < (k : ℝ) := by exact_mod_cast hk
  have sep (a : Fin h) (i : Fin k) : farParam e a < param b i := by
    rcases far_bounds hm e a with h|h <;> linarith [par_pos b i]
  apply cubic_gp
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (far_inj hm e h)
    · exact ((sep x y).ne h).elim
    · exact ((sep y x).ne' h).elim
    exact congrArg Sum.inr (congrArg Prod.snd (param_inj (b := b) (c := b) (i := x) (j := y) h))
  have bounds (x : Slot h k) : r x ≤ -100*(k : ℝ) ∨
      -45*(k : ℝ) ≤ r x ∧ r x ≤ -40*(k : ℝ) ∨ base k b < r x ∧ r x ≤ base k b + k := by
    cases x with
    | inl a => exact (far_bounds hm e a).imp_right Or.inl
    | inr i => exact Or.inr (Or.inr (sbounds b i))
  intro i j l
  have a := bounds i
  have c := bounds j
  have d := bounds l
  cases b <;> simp only [base,ite_true,Bool.false_eq_true,ite_false] at a c d <;> grind

variable (e : Layout h k m) (b : Bool)

theorem draft_cont (a : Slot h k) :
    Continuous fun t => atSlot (draft e b t) a := by
  cases a with
  | inr => exact continuous_const
  | inl a =>
    change Continuous (fun t => rough e t a)
    unfold rough
    cases e.symm a <;> simp only [Sum.elim_inl, Sum.elim_inr, corner] <;> fun_prop

theorem clear_limit (i : Fin k) (a c : Slot h k)
    (ne : det (atSlot (draft e b 0) a) (atSlot (draft e b 0) c) (center b i) ≠ 0) :
    ∀ᶠ t in Near, Clear (vertex e b) (draft e b t) i a c := by
  apply nearClear _ (draft_cont e b)
  exact ⟨ne, fun l => by simp [draft,S]⟩

theorem clear_incident {i j : Fin k} (ne : i ≠ j) (a : Fin 3) :
    ∀ᶠ t in Near, Clear (vertex e b) (draft e b t) i (.inr j) (.inl (vertex e b j a)) := by
  let p := center b j
  let q := center b i
  have cross : crossDir p a q ≠ 0 :=
    cross_ne (fun h => ne (congrArg Prod.snd (param_inj h.symm))) a
  have ident (t : ℝ) (x : Point) : det p (corner p a t) x = t * crossDir p a x := by
    unfold det corner crossDir
    simp only
    ring
  have hh : ∀ᶠ t in Near, ∀ l, S (crossDir p a (corner q l t)) (crossDir p a q) := by
    rw [eventually_all]
    intro l
    simpa using nearSign (g := fun t => crossDir p a (corner q l t))
      (by unfold crossDir corner; fun_prop) (by simpa using cross)
  filter_upwards [positive_near, hh] with t ht hs
  simp only [Clear,draft,atSlot,Sum.elim_inl,Sum.elim_inr,rough_v]
  change det p (corner p a t) q ≠ 0 ∧ ∀ l, S (det p (corner p a t) (corner q l t))
    (det p (corner p a t) q)
  have neg (x : ℝ) : t*x < 0 ↔ x < 0 := by
    constructor
    · exact fun h => lt_of_not_ge fun a => h.not_ge (mul_nonneg ht.le a)
    exact mul_neg_of_pos_of_neg ht
  simp only [ident, S, mul_pos_iff_of_pos_left ht, neg]
  exact ⟨mul_ne_zero ht.ne' cross,hs⟩

theorem draft_anchor (hk : 0 < k) (hm : m ≤ 3*k) (i j : Fin k) (ne : i ≠ j) (z : Fin h) :
    ∀ᶠ t in Near, Clear (vertex e b) (draft e b t) i (.inr j) (.inl z) ∨
      Clear (vertex e b) (draft e b t) j (.inr i) (.inl z) := by
  obtain ⟨a,rfl⟩ := e.surjective z
  rcases a with l | ⟨⟨c,l⟩,a⟩
  · apply Eventually.mono (clear_limit e b i (.inr j) (.inl (e (.inl l))) _) (fun _ => Or.inl)
    simp only [draft, atSlot, Sum.elim_inr, Sum.elim_inl, rough_c]
    have h := far_gp hk hm e b (.inr j) (.inl (e (.inl l))) (.inr i) (by simp)
      (by simp [Ne.symm ne]) (by simp)
    simpa [atSlot,far] using h
  change ∀ᶠ t in Near, Clear _ _ _ _ (.inl (vertex e c l a)) ∨
    Clear _ _ _ _ (.inl (vertex e c l a))
  by_cases h1 : (c,l) = (b,j)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h1
    exact (clear_incident e _ ne a).mono fun _ => Or.inl
  by_cases h2 : (c,l) = (b,i)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h2
    exact (clear_incident e _ ne.symm a).mono fun _ => Or.inr
  refine (clear_limit e b i (.inr j) (.inl (vertex e c l a)) ?_).mono fun _ => Or.inl
  simp only [draft, atSlot, Sum.elim_inl, Sum.elim_inr, rough_v,corner_zero]
  rw [← rot (center b i)]
  exact center_det ne h2 h1

theorem draft_protected (hk : 0 < k) (hm : m ≤ 3*k) :
    ∀ᶠ t in Near, Protected (vertex e b) (draft e b t) := by
  have aa : ∀ᶠ t in Near, ∀ i j, i ≠ j → ∀ z,
      Clear (vertex e b) (draft e b t) i (.inr j) (.inl z) ∨
      Clear (vertex e b) (draft e b t) j (.inr i) (.inl z) := by
    simp only [eventually_all]
    exact draft_anchor e b hk hm
  have ss : ∀ᶠ t in Near, ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      Clear (vertex e b) (draft e b t) i (.inr j) (.inr l) := by
    simp only [eventually_all]
    intro i j l a c d
    apply clear_limit
    exact center_det (b := b) (c := b) d (by simp [a]) (by simp [c])
  filter_upwards [aa,ss,positive_near,nearKeep _ (draft_cont e b)] with t ha hs ht hp
  refine ⟨fun i => ?_,ha,hs,?_⟩
  · simpa [Triangle,draft] using inside_corner (center b i) ht
  intro i j l a c d
  have h := center_det (b := b) (c := b) a (l := l) (by simp [Ne.symm c]) (by simp [Ne.symm d])
  have aux (j l : Fin k) (pos : 0 < det (center b i) (center b j) (center b l)) (x y : Fin 3) :
      0 < det (center b i) (rough e t (vertex e b j x)) (rough e t (vertex e b l y)) := by
    have h0 : 0 < det (atSlot (draft e b 0) (.inr i))
        (atSlot (draft e b 0) (.inl (vertex e b j x)))
        (atSlot (draft e b 0) (.inl (vertex e b l y))) := by
      simpa [atSlot,draft] using pos
    exact (hp _ _ _ h0.ne').1.mpr h0
  rcases h.lt_or_gt with hn|hg
  · rw [sw',neg_lt_zero] at hn
    exact .inr fun x y => aux l j hn y x
  exact .inl (aux j l hg)

def anchorMove (e : Layout h k m) (t s : ℝ) : Drawing h :=
  fun i => lerp (rough e t i) (cubic (farParam e i)) s

theorem anchors_exist (hk : 0 < k) (hm : m ≤ 3*k) :
    ∃ H : Drawing h, (∀ j, H (e (.inl j)) = cubic (negParam k j)) ∧
    ∀ b, Protected (vertex e b) (H,center b) ∧ GP (atSlot (H,center (k := k) b)) := by
  obtain ⟨t,ht⟩ := (eventually_all.mpr (fun c => draft_protected e c hk hm)).exists
  let F := fun (c : Bool) s => (anchorMove e t s, center (k := k) c)
  have all : ∀ᶠ s in Near, ∀ c, Protected (vertex e c) (F c s) ∧ GP (atSlot (F c s)) := by
    rw [eventually_all]
    intro c
    have h0 : F c 0 = draft e c t := by simp [F,draft]; funext i; simp [anchorMove]
    have eq (s : ℝ) : atSlot (F c s) =
        fun i => lerp (atSlot (draft e c t) i) (atSlot (far e c) i) s := by
      funext i
      cases i <;> simp [F,draft,far,atSlot,anchorMove]
    have ct (i) : Continuous (fun s => atSlot (F c s) i) := by
      simp_rw [eq]
      unfold lerp
      fun_prop
    refine (nearProtected _ ct (by rw [h0]; exact ht c)).and ?_
    simp_rw [eq]
    exact generic_move _ _ (far_gp hk hm e c)
  obtain ⟨s,hs⟩ := all.exists
  exact ⟨anchorMove e t s, fun j => by simp [anchorMove],hs⟩

end OrderGap
