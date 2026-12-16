module

public import OrdinaryDiversity.Barrier
public import OrdinaryDiversity.Caps

@[expose] public section

namespace FranklWang.Barrier

def inside (b : Rect) (p e : ℝ) :=
  (b.l : ℝ) ≤ p ∧ p ≤ b.h ∧ (b.a : ℝ) ≤ e ∧ e ≤ b.b

theorem inside_halves {b : Rect} {p e : ℝ} (h : inside b p e) :
    inside (halves b).1 p e ∨ inside (halves b).2 p e := by
  unfold halves
  split
  · rcases le_total p (((b.l+b.h)/2 : Int) : ℝ) with g | g
    · exact Or.inl ⟨h.1,g,h.2.2⟩
    exact Or.inr ⟨g,h.2⟩
  rcases le_total e (((b.a+b.b)/2 : Int) : ℝ) with g | g
  · exact Or.inl ⟨h.1,h.2.1,h.2.2.1,g⟩
  exact Or.inr ⟨h.1,h.2.1,g,h.2.2.2⟩

private theorem enclosed {l h : Int} {p : ℝ} (hl : (l : ℝ) ≤ p) (hh : p ≤ h) :
    ∃ x : ℝ, |x| ≤ 1 ∧ p = (((l+h)/2 : Int) : ℝ) + (((h-l+1)/2 : Int) : ℝ)*x := by
  let c : Int := (l+h)/2
  let w : Int := (h-l+1)/2
  have a : (c : ℝ) - w ≤ p := by
    apply le_trans _ hl
    exact_mod_cast (show c - w ≤ l by unfold c w; omega)
  have b : p ≤ (c : ℝ) + w := by
    apply le_trans hh
    exact_mod_cast (show h ≤ c + w by unfold c w; omega)
  change ∃ x : ℝ, |x| ≤ 1 ∧ p = (c : ℝ) + (w : ℝ)*x
  by_cases g : (w : ℝ) = 0
  · exact ⟨0,by simp,by linarith⟩
  have hw : 0 < (w : ℝ) := by rcases lt_or_gt_of_ne g with t | t <;> linarith
  refine ⟨(p-c)/w, ?_, ?_⟩
  · rw [abs_div,abs_of_pos hw,div_le_iff₀ hw,abs_le]
    constructor <;> linarith
  · field_simp
    ring

/-- Every real point in the initial rectangle has a successful leaf,
with the same normalized coordinates for every expression in that leaf.
The inputs p and e here are in raw ticks. -/
theorem coverage {f : A → A → Bool} {t : Tree} {b : Rect} {p e : ℝ}
    (hv : verify f t b = true) (hi : inside b p e) :
    ∃ (c w a d : Int) (x y : ℝ), |x| ≤ 1 ∧ |y| ≤ 1 ∧
      p = (c : ℝ) + w*x ∧ e = (a : ℝ) + d*y ∧
      f ⟨c,w,0,0,true⟩ ⟨a,0,d,0,true⟩ = true := by
  induction t generalizing b with
  | leaf =>
    obtain ⟨x,hx,he⟩ := enclosed hi.1 hi.2.1
    obtain ⟨y,hy,hg⟩ := enclosed hi.2.2.1 hi.2.2.2
    exact ⟨_,_,_,_,x,y,hx,hy,he,hg,hv⟩
  | fork l r ih jh =>
    rw [verify,Bool.and_eq_true] at hv
    exact (inside_halves hi).elim (ih hv.1) (jh hv.2)

noncomputable def evaluate (as : List Int) (x : ℝ) :=
  as.foldr (fun a v => v*x + (a : ℝ)/10000000000) 0
noncomputable def delta (as : List Int) (p e : ℝ) : ℝ :=
  match as with
  | [] => 0
  | _::bs => delta bs p e * (8*p-3+8*e) + 8*evaluate bs (8*p-3)

theorem divided_difference (as : List Int) (p e : ℝ) :
    evaluate as (8*(p+e)-3) = evaluate as (8*p-3) + e*delta as p e := by
  induction as with
  | nil => simp [evaluate,delta]
  | cons a as ih =>
    have unfold_eval (x : ℝ) :
        evaluate (a::as) x = evaluate as x * x + (a : ℝ)/10000000000 := rfl
    rw [unfold_eval,unfold_eval,ih,delta]
    ring

noncomputable def primitive (a b c p : ℝ) :=
  (p-1/2)*(a+b*(2*p-1)/2+c*(2*p-1)^2/3)

theorem cubic_difference (a b c p e : ℝ) :
    primitive a b c (p+e) - primitive a b c p =
    e*(a+b*(2*p-1+e)+c*((2*p-1+e)^2+e^2/3)) := by
  unfold primitive
  ring

end FranklWang.Barrier

namespace FranklWang.Replay
theorem split_coverage {f : Nat → Nat → Bool} {a b k : Nat} {p : ℝ}
    (hv : split f k a b = true) (hp : (a : ℝ) ≤ p) (hq : p ≤ b) :
    ∃ l h : Nat, a ≤ l ∧ h ≤ b ∧ (l : ℝ) ≤ p ∧ p ≤ h ∧ f l h = true := by
  induction k generalizing a b with
  | zero => exact ⟨a,b,le_rfl,le_rfl,hp,hq,hv⟩
  | succ k ih =>
    simp only [split,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hv
    rcases hv with g | ⟨⟨h,h₁⟩,h₂⟩
    · exact ⟨a,b,le_rfl,le_rfl,hp,hq,g⟩
    rcases le_total p (((a+b)/2 : Nat) : ℝ) with e | e
    · obtain ⟨l,u,ha,hb,g⟩ := ih h₁ hp e
      exact ⟨l,u,ha,by omega,g⟩
    obtain ⟨l,u,ha,hb,g⟩ := ih h₂ e hq
    exact ⟨l,u,by omega,hb,g⟩
end FranklWang.Replay
