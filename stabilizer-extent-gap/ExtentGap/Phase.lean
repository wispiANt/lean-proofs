module
public import ExtentGap.Slice
noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {n m : ℕ}

def AffineBit (l : Bits n → Bool) :=
  ∀ x y z, l (add (add x y) z) = ((l x ^^ l y) ^^ l z)

def QPhase (P : Bits n → ℂ) :=
  ∃ l q, AffineBit l ∧ Quadratic q ∧ ∀ x, P x = phase (q x) * iphase (l x)

theorem LinearBit.affine {l : Bits n → Bool} (h : LinearBit l) : AffineBit l := by
  intro x y z
  rw [h,h]

theorem AffineBit.step {l : Bits n → Bool} (h : AffineBit l) (x y : Bits n) :
    l (add x y) = ((l x ^^ l origin) ^^ l y) := by simpa only [ze] using h x origin y

theorem AffineBit.deriv {l : Bits n → Bool} (h : AffineBit l) (a : Bits n) :
    diff a l = fun _ => l origin ^^ l a := by
  funext x
  rw [diff,h.step]
  simp

theorem AffineBit.quad {l : Bits n → Bool} (h : AffineBit l) : Quadratic l := by
  intro a b c x
  rw [h.deriv]
  simp [diff]

theorem AffineBit.xor {l t : Bits n → Bool} (h : AffineBit l) (g : AffineBit t) :
    AffineBit (xorF l t) := by
  intro x y z
  simp only [xorF,h x y z,g x y z]
  simp [Bool.xor_comm,Bool.xor_left_comm]

theorem AffineBit.product {l t : Bits n → Bool} (h : AffineBit l) (g : AffineBit t) :
    Quadratic (fun x => l x && t x) := by
  intro a b c x
  have hd : AffineBit (diff a (fun x => l x && t x)) := by
    have hu (y) : diff a (fun x => l x && t x) y =
        ((if l origin ^^ l a then t y else false) ^^
         (if t origin ^^ t a then l y else false) ^^
         ((l origin ^^ l a) && (t origin ^^ t a))) := by
      rw [diff]
      rw [h.step,g.step]
      generalize l y = p; generalize t y = q
      generalize l origin = r; generalize t origin = s
      generalize l a = u; generalize t a = v
      cases p <;> cases q <;> cases r <;> cases s <;> cases u <;> cases v <;> rfl
    have h1 : AffineBit (fun y => if l origin ^^ l a then t y else false) := by
      split <;> first | exact g | intro _ _ _; rfl
    have h2 : AffineBit (fun y => if t origin ^^ t a then l y else false) := by
      split <;> first | exact h | intro _ _ _; rfl
    rw [funext hu]
    exact (h1.xor h2).xor (t := fun _ => (l origin ^^ l a) && (t origin ^^ t a))
      (by intro _ _ _; simp)
  rw [hd.deriv]
  simp [diff]

theorem QPhase.mul {P Q : Bits n → ℂ} (hp : QPhase P) (hq : QPhase Q) :
    QPhase (fun x => P x * Q x) := by
  obtain ⟨l,q,hl,hq',h⟩ := hp
  obtain ⟨t,r,ht,hr,g⟩ := hq
  refine ⟨xorF l t,xorF (xorF q r) (fun x => l x && t x),hl.xor ht,
    quadratic_xor (quadratic_xor hq' hr) (hl.product ht),?_⟩
  intro x
  dsimp only
  rw [h,g]
  simp only [xorF,phase_xor]
  cases l x <;> cases t x <;> simp [iphase,phase,sign]
  ring_nf
  cases r x <;> cases q x <;> simp

theorem QPhase.comp {P : Bits n → ℂ} (hp : QPhase P) {L : Bits m → Bits n}
    (h : AffineMap L) : QPhase (P ∘ L) := by
  obtain ⟨l,q,hl,hq,he⟩ := hp
  refine ⟨l ∘ L,q ∘ L,?_,quadratic_on hq h,fun _ => he _⟩
  intro x y z
  simp only [Function.comp_apply,h x y z,hl _ _ _]

theorem QPhase.norm {P : Bits n → ℂ} (hp : QPhase P) (x) : ‖P x‖ = 1 := by
  obtain ⟨l,q,_,_,h⟩ := hp
  rw [h]
  cases l x <;> cases q x <;> simp [iphase,phase,sign]

theorem QPhase.canonical {P : Bits n → ℂ} (hp : QPhase P) :
    ∃ (b : Bool) (l q : Bits n → Bool), LinearBit l ∧ Quadratic q ∧ ∀ x, P x =
      iphase b * (phase (q x) * iphase (l x)) := by
  obtain ⟨l,q,hl,hq,h⟩ := hp
  let t x := l origin ^^ l x
  have ht : LinearBit t := by
    intro x y
    simp [t,hl.step,Bool.xor_comm,Bool.xor_left_comm]
  have hu : LinearBit (fun x => l origin && t x) := by
    cases l origin
    · intro _ _; rfl
    · simpa using ht
  refine ⟨l origin,t,xorF q (fun x => l origin && t x),ht,quadratic_xor hq (linear_quadratic hu),?_⟩
  intro x
  have he := i_xor (l origin) (t x)
  rw [show (l origin ^^ t x) = l x by simp [t]] at he
  rw [h,he]
  simp only [xorF,phase_xor]
  ac_rfl

theorem QPhase.derivative {P : Bits n → ℂ} (hp : QPhase P) (d : Bits n) :
    ∃ (b : Bool) (a : Bits n → Bool), AffineBit a ∧ ∀ x,
      P (add x d) = P x * (phase (a x) * iphase b) := by
  obtain ⟨b,l,q,hl,hq,h⟩ := hp.canonical
  have ht : LinearBit (fun x => l x && l d) := by
    cases l d
    · simp [LinearBit]
    · simpa using hl
  have ha : AffineBit (diff d q) := second_zero_affine (hq d)
  refine ⟨l d, xorF (diff d q) (fun x => l x && l d), ha.xor ht.affine, ?_⟩
  intro x
  rw [h,h,hl,i_xor]
  simp only [xorF,diff,phase_xor]
  simp only [← mul_assoc]
  cases q x <;> simp [phase,sign]

end ExtentGap
