module

public import DebSokal.Roots.SignBarrier

/-!
# Factoring a monic polynomial from alternating signs

Order the test points by increasing magnitude on the negative axis. A sign change supplies
a root, and synthetic division transfers the remaining sign conditions to a monic
quotient. Iteration gives a product of linear factors.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Translate.Root
open Triangles

inductive Monic : ℕ → (ℝ → ℝ) → Prop
  | one : Monic 0 (fun _ => 1)
  | step {n f} (a : ℝ) (h : Monic n f) : Monic (n+1) (fun x => a+x*f x)

variable {f g : ℝ → ℝ} {n : ℕ}

lemma Monic.slope (hf : Monic n f) (x z : ℝ) :
    ∃ d, Slope (fun h => f (x+h*z)) d := by
  induction hf with
  | one => exact ⟨_,Slope.const 1⟩
  | step a _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,(Slope.const a).add ((Slope.line x z).mul h)⟩

lemma Monic.factor (hf : Monic (n+1) f) (t : ℝ) :
    ∃ q, Monic n q ∧ ∀ x, f x = f t + (x-t)*q x := by
  induction n generalizing f with
  | zero =>
    cases hf with
    | step a h =>
      cases h
      exact ⟨_,.one,fun x => by ring⟩
  | succ n ih =>
    cases hf with
    | @step _ p a h =>
      obtain ⟨q,hq,e⟩ := ih h
      refine ⟨_,.step (p t) hq,fun x => ?_⟩
      dsimp only
      rw [e x]; ring

lemma Monic.root (hf : Monic n f) {a b : ℝ} (ab : a < b)
    (ha : 0 < f (-a)) (hb : f (-b) < 0) :
    ∃ t, a < t ∧ t < b ∧ f (-t) = 0 := by
  by_contra! q
  have e : 0 < f (-b) := by
    apply backward (neg_le_neg ab.le) ha
    · intro x _ _
      obtain ⟨_,h⟩ := hf.slope x (-1)
      simpa only [mul_neg_one,← sub_eq_add_neg] using h.control
    intro x lo hi
    obtain ⟨d,h⟩ := hf.slope x 1
    refine ⟨d,by simpa using h,fun z => ?_⟩
    have l : -b < x := lo.lt_of_ne (by intro u; rw [← u] at z; exact hb.ne z)
    have r : x < -a := hi.lt_of_ne (by intro u; rw [u] at z; exact ha.ne' z)
    exact False.elim (q (-x) (by simpa using neg_lt_neg r) (by simpa using neg_lt_neg l)
      (by simpa using z))
  exact e.not_ge hb.le

def prod : List ℝ → ℝ → ℝ
  | [],_ => 1
  | a::l,x => (x+a)*prod l x

def ordered (t : ℝ) : List ℝ → Prop
  | [] => True
  | a::l => t < a ∧ ordered a l

lemma ordered.all {t : ℝ} {l : List ℝ} (e : ordered t l) : ∀ a ∈ l, t < a := by
  induction l generalizing t with
  | nil => simp
  | cons a l ih =>
    rw [ordered] at e
    intro b hb
    rcases List.mem_cons.mp hb with rfl|h
    · exact e.1
    exact e.1.trans (ih e.2 b h)

lemma ordered.weaken {t u : ℝ} {l : List ℝ} (e : ordered t l) (h : u ≤ t) : ordered u l := by
  cases l with
  | nil => trivial
  | cons a l => rw [ordered] at *; exact ⟨h.trans_lt e.1,e.2⟩

def alternating : List ℝ → (ℝ → ℝ) → Prop
  | [],_ => True
  | a::l,F => F (-a) < 0 ∧ alternating l (fun x => -F x)

lemma transfer {l : List ℝ} (p : alternating l f)
    (h : ∀ a ∈ l, ∃ u > 0, g (-a) = u * f (-a)) : alternating l g := by
  induction l generalizing f g with
  | nil => trivial
  | cons a l ih =>
    obtain ⟨u,hu,e⟩ := h a List.mem_cons_self
    rw [alternating] at p ⊢
    refine ⟨by rw [e]; exact mul_neg_of_pos_of_neg hu p.1,ih p.2 ?_⟩
    intro b hb
    obtain ⟨v,hv,t⟩ := h b (List.mem_cons_of_mem _ hb)
    exact ⟨v,hv,by rw [t,mul_neg]⟩

theorem split_roots {l : List ℝ} {a : ℝ} (h : Monic (l.length+1) f)
    (p : 0 < f (-a)) (e : ordered a l) (z : alternating l f) :
    ∃ u : List ℝ, u.length = l.length+1 ∧ ordered a u ∧ f = prod u := by
  induction l generalizing a f with
  | nil =>
    obtain ⟨q,hq,t⟩ := h.factor (-a)
    cases hq
    refine ⟨[a+f (-a)],rfl,⟨lt_add_of_pos_right _ p,trivial⟩,?_⟩
    funext x
    rw [t x,prod,prod]; ring
  | cons b l ih =>
    rw [ordered] at e
    rw [alternating] at z
    obtain ⟨u,au,ub,zu⟩ := h.root e.1 p z.1
    obtain ⟨q,hq,t⟩ := h.factor (-u)
    simp only [zu,zero_add,sub_neg_eq_add] at t
    have eq (v : ℝ) (hv : u < v) : q (-v) = (v-u)⁻¹ * -f (-v) := by
      rw [t (-v),← neg_mul,show -(-v+u)=v-u by ring,inv_mul_cancel_left₀ (sub_pos.mpr hv).ne']
    have q0 : 0 < q (-b) := by rw [eq b ub]; exact mul_pos (_root_.inv_pos.mpr (sub_pos.mpr ub)) (neg_pos.mpr z.1)
    have alt : alternating l q := by
      apply transfer z.2
      intro v hv
      have r := ub.trans (e.2.all v hv)
      exact ⟨_,_root_.inv_pos.mpr (sub_pos.mpr r),eq _ r⟩
    obtain ⟨v,len,o,fv⟩ := ih hq q0 e.2 alt
    exact ⟨u::v,by simp [len],⟨au,o.weaken ub.le⟩,by funext x; rw [t x,fv,prod]⟩

end DebSokal.Translate.Root
