module

public import GeneralPosition.Average

@[expose] public section

namespace Cascade
open Generic Degree
noncomputable section

theorem LinePoly.detect {P T : Type} [AddCommGroup P] [Module ℝ P]
    [TopologicalSpace P] [IsTopologicalAddGroup P] [ContinuousSMul ℝ P]
    [Finite T] (v : T → P → ℝ) (h : ∀ t, LinePoly (v t)) :
    Dense {p | ∀ t, v t p = 0 → ∀ q, v t q = 0} := by
  classical
  let S := {t : T // ∃ p, v t p ≠ 0}
  apply (LinePoly.simultaneous (fun t : S => v t.val)
    (fun t => h _) (fun t => t.property)).mono
  intro p hp t ht q
  by_contra hn
  exact hp ⟨t,q,hn⟩ ht

namespace Generic
variable {I B L : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype L] [DecidableEq L] {J : Finset I} (block : I → B)

abbrev Signs (J : Finset I) (B : Type) := (↥J → B) → Option Bool

def factor : Option Bool → ℝ
  | none => 0
  | some true => 1
  | some false => -1

def frozen (l : Order J L) (s : Signs J B) (p : Params I L) :=
  ∑ a, factor (s a) * (minor block p l a).det

omit [Fintype L] [DecidableEq L] in
theorem freeze_sum (l : Order J L) (p : Params I L) (g : (↥J → B) → ℝ)
    (hg : ∀ a, g a = 0 ∨ g a = |(minor block p l a).det|) :
    ∃ s : Signs J B, frozen block l s p = ∑ a, g a ∧
      ∀ a, s a ≠ none → g a ≠ 0 := by
  classical
  let s := fun a => if g a = 0 then none else some (decide (0 ≤ (minor block p l a).det))
  refine ⟨s,Finset.sum_congr rfl ?_,fun a ha hz => ha (by simp [s,hz])⟩
  intro a _
  by_cases h : g a = 0
  · simp [s,h,factor]
  have he := (hg a).resolve_left h
  dsimp [s]
  rw [ite_eq_right h,he]
  by_cases hd : 0 ≤ (minor block p l a).det
  · simp [hd,abs_of_nonneg hd,factor]
  simp [hd,abs_of_neg (lt_of_not_ge hd),factor]

omit [Fintype L] [DecidableEq L] in
theorem frozen_poly (l : Order J L) (s : Signs J B) :
    LinePoly (frozen block l s) :=
  LinePoly.sum _ _ fun a => (LinePoly.const _).mul (polynomial J block (labels l) a)

def test (t : ((I → L) × (↥J → B)) ⊕
    (Order J L × Signs J B × Signs J B) ⊕ ((Order J L → Signs J B) × I))
    (p : Params I L) : ℝ :=
  match t with
  | .inl (lab,a) => (matrix J block lab p a).det
  | .inr (.inl (l,s,u)) => frozen block l s p - frozen block l u p
  | .inr (.inr (s,i)) => ∑ l, frozen block l (s l) p * p.2 (l none) i

def Detect (J : Finset I) (p : Params I L) :=
  ∀ t, test (J := J) block t p = 0 → ∀ q, test block t q = 0

theorem dense_detect : Dense {p : Params I L | Detect block J p} := by
  apply LinePoly.detect (test block)
  rintro (⟨lab,a⟩ | ⟨l,s,u⟩ | ⟨s,i⟩)
  · exact polynomial J block lab a
  · exact (frozen_poly block l s).sub (frozen_poly block l u)
  · apply LinePoly.sum
    intro l
    apply (frozen_poly block l (s l)).mul
    intro x y
    exact ⟨Polynomial.C (x.2 (l none) i) + Polynomial.X * Polynomial.C (y.2 (l none) i),
      fun t => by simp; ring⟩

theorem Detect.complete {p : Params I L} (hp : Detect block J p)
    (h : ∀ b, Fintype.card {i // block i = b} ≤ Jᶜ.card) :
    Complete J block p := by
  intro lab hl a ha hz
  obtain ⟨σ,hσ⟩ := slots_of_size J block _ ha
  obtain ⟨q,hq⟩ := completion J block _ hl (fun b => room_of_size J block b (h b)) _ σ hσ
  exact hq (hp (.inl (lab,a)) hz q)

end Generic
namespace Failure
variable {d r k : ℕ} {f : Failure d r k} {J : Finset f.Slot}
  (e : f.V ≃ₗ[ℝ] (↥(Jᶜ) → ℝ)) (p : Params f.Slot ↥f.U)

theorem frozen_balance [Fintype ↥f.U] [Nonempty (Fin r)]
    (h : f.NoMotion (decode e p)) (hc : Complete J Sigma.fst p)
    (hd : Detect Sigma.fst J p) :
    ∃ (s : Order J ↥f.U → Signs J (Fin r)) (y : f.Slot → ℝ),
      (∀ l, 0 < frozen Sigma.fst l (s l) p) ∧
      (∀ q : Params f.Slot ↥f.U, ∀ i ∈ Jᶜ,
        ∑ l, frozen Sigma.fst l (s l) q * q.2 (l none) i = 0) ∧
      ∀ l b, ∃ u : Signs J (Fin r),
        (∀ q : Params f.Slot ↥f.U, frozen Sigma.fst l (s l) q = frozen Sigma.fst l u q) ∧
        ∀ a, u a ≠ none → contribution Sigma.fst p y b l a ≠ 0 := by
  classical
  obtain ⟨y,hr,hp,he⟩ := regular_balance e p h hc
  have hw (l : Order J ↥f.U) : ∃ s : Signs J (Fin r),
      frozen Sigma.fst l s p = weight J (minor Sigma.fst p l) y := by
    obtain ⟨s,hs,_⟩ := freeze_sum Sigma.fst l p
      (fun a => term J (minor Sigma.fst p l a) y) (by intro a; unfold term; split <;> simp)
    exact ⟨s,hs⟩
  choose s hs using hw
  refine ⟨s,y,fun l => (hs l).symm ▸ hp l,?_,?_⟩
  · intro q i hi
    apply hd (.inr (.inr (s,i))) _ q
    have hz := congrArg (fun z => e z ⟨i,hi⟩) he
    simp only [map_sum,map_smul,map_zero,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Pi.zero_apply] at hz
    simpa only [test,hs,decode,e.apply_symm_apply] using hz
  intro l b
  obtain ⟨u,hu,ha⟩ := freeze_sum Sigma.fst l p
    (fun a => contribution Sigma.fst p y b l a) (by
      intro a; unfold contribution localTerm; split <;> simp)
  refine ⟨u,fun q => sub_eq_zero.mp (hd (.inr (.inl (l,s l,u))) ?_ q),ha⟩
  apply sub_eq_zero.mpr
  rw [hs,hu]
  exact weight_at J (balanced J Sigma.fst (labels l) p) (hr l) _

end Failure
end
end Cascade
