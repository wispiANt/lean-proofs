module

public import FixedProof.Scores.MaxA

@[expose] public section

/-! Lemma 40 (i): for a set `S` of involutions of a finite space that is closed under conjugation, `Γ g = 𝔼_s (g∘s - g)²` and `𝒟 g = 𝔼_s (g - g∘s)`
satisfy `‖Γ g‖₂ ≤ 6 ‖g‖_∞ ‖𝒟 g‖₂`. -/
open Finset
open scoped BigOperators Classical

namespace Last.Sc
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- the mean over `Ω` without a group -/
noncomputable def EΩ (f : Ω → ℝ) : ℝ := 𝔼 ω, f ω

/-- the difference along `s` -/
def dd (s : Equiv.Perm Ω) (g : Ω → ℝ) (ω : Ω) : ℝ := g (s ω) - g ω
/-- the energy -/
noncomputable def Gam (S : Finset (Equiv.Perm Ω)) (g : Ω → ℝ) (ω : Ω) : ℝ := 𝔼 s ∈ S, dd s g ω ^ 2
/-- the Laplacian -/
noncomputable def Dir (S : Finset (Equiv.Perm Ω)) (g : Ω → ℝ) (ω : Ω) : ℝ := 𝔼 s ∈ S, (g ω - g (s ω))

/-- involutions, closed under conjugation -/
structure Invo (S : Finset (Equiv.Perm Ω)) : Prop where
  ne : S.Nonempty
  inv : ∀ s ∈ S, ∀ ω, s (s ω) = ω
  conj : ∀ s ∈ S, ∀ t ∈ S, t * s * t ∈ S

variable {S : Finset (Equiv.Perm Ω)}

theorem EΩ_perm (s : Equiv.Perm Ω) (f : Ω → ℝ) : EΩ (fun ω => f (s ω)) = EΩ f := Fintype.expect_equiv s _ _ fun _ => rfl
theorem EΩ_add (f f' : Ω → ℝ) : EΩ (fun ω => f ω + f' ω) = EΩ f + EΩ f' := expect_add_distrib _ _ _
theorem EΩ_sub (f f' : Ω → ℝ) : EΩ (fun ω => f ω - f' ω) = EΩ f - EΩ f' := expect_sub_distrib _ _ _
theorem EΩ_mul (c : ℝ) (f : Ω → ℝ) : EΩ (fun ω => c * f ω) = c * EΩ f := (mul_expect _ _ _).symm
theorem EΩ_mono {f f' : Ω → ℝ} (h : ∀ ω, f ω ≤ f' ω) : EΩ f ≤ EΩ f' := expect_le_expect fun ω _ => h ω
theorem EΩ_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ EΩ f := expect_nonneg fun ω _ => h ω
theorem EΩ_neg (f : Ω → ℝ) : EΩ (fun ω => -f ω) = -EΩ f := expect_neg_distrib _ _
theorem EΩ_expect {ι : Type*} (I : Finset ι) (f : ι → Ω → ℝ) : EΩ (fun ω => 𝔼 i ∈ I, f i ω) = 𝔼 i ∈ I, EΩ (f i) := expect_comm _ _ _

/-- an involution is self-adjoint -/
theorem EΩ_adj {s : Equiv.Perm Ω} (hs : ∀ ω, s (s ω) = ω) (φ ψ : Ω → ℝ) : EΩ (fun ω => φ ω * ψ (s ω)) = EΩ (fun ω => φ (s ω) * ψ ω) := by
  rw [← EΩ_perm s fun ω => φ ω * ψ (s ω)]; simp only [hs]

theorem EΩ_cs (f g : Ω → ℝ) : EΩ (fun ω => f ω * g ω) ≤ √(EΩ fun ω => f ω ^ 2) * √(EΩ fun ω => g ω ^ 2) := by
  have h := expect_mul_sq_le_sq_mul_sq (s := (univ : Finset Ω)) f g
  have e0 : 0 ≤ EΩ (fun ω => f ω ^ 2) * EΩ (fun ω => g ω ^ 2) := mul_nonneg (EΩ_nonneg fun _ => sq_nonneg _) (EΩ_nonneg fun _ => sq_nonneg _)
  rw [← Real.sqrt_mul (EΩ_nonneg fun _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le h

/-- Cauchy–Schwarz for a mean over an index set and `Ω` -/
theorem cs2 {ι : Type*} (I : Finset ι) (X Y : ι → Ω → ℝ) :
    𝔼 i ∈ I, EΩ (fun ω => X i ω * Y i ω) ≤ √(𝔼 i ∈ I, EΩ fun ω => X i ω ^ 2) * √(𝔼 i ∈ I, EΩ fun ω => Y i ω ^ 2) := by
  calc 𝔼 i ∈ I, EΩ (fun ω => X i ω * Y i ω) ≤ 𝔼 i ∈ I, √(EΩ fun ω => X i ω ^ 2) * √(EΩ fun ω => Y i ω ^ 2) := expect_le_expect fun i _ => EΩ_cs _ _
    _ ≤ √(𝔼 i ∈ I, √(EΩ fun ω => X i ω ^ 2) ^ 2) * √(𝔼 i ∈ I, √(EΩ fun ω => Y i ω ^ 2) ^ 2) := by
        have h := expect_mul_sq_le_sq_mul_sq (s := I) (fun i => √(EΩ fun ω => X i ω ^ 2)) fun i => √(EΩ fun ω => Y i ω ^ 2)
        rw [← Real.sqrt_mul (expect_nonneg fun _ _ => sq_nonneg _)]
        exact Real.le_sqrt_of_sq_le h
    _ = _ := by
        congr 2 <;> exact expect_congr rfl fun i _ => Real.sq_sqrt (EΩ_nonneg fun _ => sq_nonneg _)

theorem Dir_adj (S : Finset (Equiv.Perm Ω)) (hS : Invo S) (g h : Ω → ℝ) : EΩ (fun ω => g ω * Dir S h ω) = EΩ (fun ω => Dir S g ω * h ω) := by
  unfold Dir
  simp only [mul_expect, expect_mul, EΩ_expect]
  refine expect_congr rfl fun s hs => ?_
  have := EΩ_adj (hS.inv s hs) g h
  simp only [mul_sub, sub_mul, EΩ_sub, this]

/-- `𝒟` commutes with every `t ∈ S` -/
theorem Dir_comm (hS : Invo S) {t : Equiv.Perm Ω} (ht : t ∈ S) (h : Ω → ℝ) (ω : Ω) : Dir S (fun ω => h (t ω)) ω = Dir S h (t ω) := by
  unfold Dir
  simp only [expect_sub_distrib]
  congr 1
  refine expect_nbij (fun s => t * s * t) (fun s hs => hS.conj s hs t ht) (fun s _ => ?_) ?_ ?_
  · simp [Equiv.Perm.mul_apply, hS.inv t ht]
  · intro a _ b _ e
    have := congrArg (fun x => t * x * t) e
    simp only [mul_assoc] at this
    have tt : t * t = 1 := Equiv.ext fun ω => hS.inv t ht ω
    simpa [← mul_assoc, tt] using this
  · intro s hs
    refine ⟨t * s * t, hS.conj s hs t ht, ?_⟩
    have tt : t * t = 1 := Equiv.ext fun ω => hS.inv t ht ω
    show t * (t * s * t) * t = s
    rw [← mul_assoc, ← mul_assoc, tt, one_mul, mul_assoc, tt, mul_one]

theorem dd_sq_inv {s : Equiv.Perm Ω} (hs : ∀ ω, s (s ω) = ω) (g : Ω → ℝ) (ω : Ω) : dd s g (s ω) ^ 2 = dd s g ω ^ 2 := by
  unfold dd; rw [hs]; ring

/-- `E_{s,t} ‖d_s d_t g‖² = 4 ‖𝒟 g‖²` -/
theorem dd2 (hS : Invo S) (g : Ω → ℝ) :
    𝔼 st ∈ S ×ˢ S, EΩ (fun ω => dd st.1 (dd st.2 g) ω ^ 2) = 4 * EΩ (fun ω => Dir S g ω ^ 2) := by
  -- one difference
  have one : ∀ s ∈ S, ∀ h : Ω → ℝ, EΩ (fun ω => dd s h ω ^ 2) = -2 * EΩ (fun ω => h ω * dd s h ω) := fun s hs h => by
    have := EΩ_adj (hS.inv s hs) h h
    have e1 : EΩ (fun ω => h (s ω) ^ 2) = EΩ (fun ω => h ω ^ 2) := EΩ_perm s fun ω => h ω ^ 2
    unfold dd
    have e2 : EΩ (fun ω => (h (s ω) - h ω) ^ 2) = EΩ (fun ω => h (s ω) ^ 2) - 2 * EΩ (fun ω => h ω * h (s ω)) + EΩ (fun ω => h ω ^ 2) := by
      rw [← EΩ_mul, ← EΩ_sub, ← EΩ_add]; congr 1; ext ω; ring
    have e3 : EΩ (fun ω => h ω * (h (s ω) - h ω)) = EΩ (fun ω => h ω * h (s ω)) - EΩ (fun ω => h ω ^ 2) := by
      rw [← EΩ_sub]; congr 1; ext ω; ring
    rw [e2, e3, e1]; ring
  have avg : ∀ h : Ω → ℝ, ∀ ω, 𝔼 s ∈ S, dd s h ω = -Dir S h ω := fun h ω => by
    unfold Dir dd; rw [← expect_neg_distrib]; exact expect_congr rfl fun _ _ => by ring
  rw [expect_product]
  have st : ∀ t ∈ S, 𝔼 s ∈ S, EΩ (fun ω => dd s (dd t g) ω ^ 2) = 2 * EΩ (fun ω => dd t g ω * dd t (Dir S g) ω) := by
    intro t ht
    rw [expect_congr rfl fun s hs => one s hs (dd t g), ← mul_expect, ← EΩ_expect]
    simp only [← mul_expect, avg]
    have : ∀ ω, Dir S (dd t g) ω = dd t (Dir S g) ω := fun ω => by
      unfold dd
      have := Dir_comm hS ht g ω
      unfold Dir at this ⊢
      simp only [expect_sub_distrib] at this ⊢
      linarith
    simp only [this]
    rw [show (fun ω => dd t g ω * -dd t (Dir S g) ω) = fun ω => -(dd t g ω * dd t (Dir S g) ω) by ext; ring]
    rw [show EΩ (fun ω => -(dd t g ω * dd t (Dir S g) ω)) = -EΩ (fun ω => dd t g ω * dd t (Dir S g) ω) from expect_neg_distrib _ _]
    ring
  rw [expect_comm, expect_congr rfl st, ← mul_expect]
  have tt : ∀ t ∈ S, EΩ (fun ω => dd t g ω * dd t (Dir S g) ω) = -2 * EΩ (fun ω => g ω * dd t (Dir S g) ω) := by
    intro t ht
    have a1 := EΩ_adj (hS.inv t ht) g (Dir S g)
    have a2 : EΩ (fun ω => g (t ω) * Dir S g (t ω)) = EΩ (fun ω => g ω * Dir S g ω) := EΩ_perm t fun ω => g ω * Dir S g ω
    unfold dd
    have e1 : EΩ (fun ω => (g (t ω) - g ω) * (Dir S g (t ω) - Dir S g ω)) =
        EΩ (fun ω => g (t ω) * Dir S g (t ω)) - EΩ (fun ω => g (t ω) * Dir S g ω) - EΩ (fun ω => g ω * Dir S g (t ω)) + EΩ (fun ω => g ω * Dir S g ω) := by
      rw [← EΩ_sub, ← EΩ_sub, ← EΩ_add]; congr 1; ext ω; ring
    have e2 : EΩ (fun ω => g ω * (Dir S g (t ω) - Dir S g ω)) = EΩ (fun ω => g ω * Dir S g (t ω)) - EΩ (fun ω => g ω * Dir S g ω) := by
      rw [← EΩ_sub]; congr 1; ext ω; ring
    rw [e1, e2, a2, ← a1]; ring
  rw [expect_congr rfl tt, ← mul_expect, ← EΩ_expect]
  simp only [← mul_expect, avg]
  have := Dir_adj S hS g (Dir S g)
  rw [show (fun ω => g ω * -Dir S (Dir S g) ω) = fun ω => -(g ω * Dir S (Dir S g) ω) by ext; ring,
    show EΩ (fun ω => -(g ω * Dir S (Dir S g) ω)) = -EΩ (fun ω => g ω * Dir S (Dir S g) ω) from expect_neg_distrib _ _, this]
  simp only [sq]; ring

/-- **Lemma 40 (i)**: `‖Γ g‖₂ ≤ 6 ‖g‖_∞ ‖𝒟 g‖₂` -/
theorem gam_le (hS : Invo S) {g : Ω → ℝ} {B : ℝ} (hg : ∀ ω, |g ω| ≤ B) :
    EΩ (fun ω => Gam S g ω ^ 2) ≤ 36 * B ^ 2 * EΩ (fun ω => Dir S g ω ^ 2) := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hg (Classical.arbitrary Ω))
  set Γ := Gam S g with hΓ
  set D := Dir S g with hD
  have Γ0 : ∀ ω, 0 ≤ Γ ω := fun ω => expect_nonneg fun _ _ => sq_nonneg _
  set a := √(EΩ fun ω => Γ ω ^ 2)
  set d := √(EΩ fun ω => D ω ^ 2)
  -- one `s`
  have one : ∀ s ∈ S, EΩ (fun ω => Γ ω * dd s g ω ^ 2) =
      -2 * EΩ (fun ω => Γ ω * (g ω * dd s g ω)) - EΩ (fun ω => dd s Γ ω * (g ω * dd s g ω)) := by
    intro s hs
    have iv := hS.inv s hs
    have pt : ∀ ω, dd s g ω ^ 2 = -(g ω * dd s g ω) - g (s ω) * dd s g (s ω) := fun ω => by unfold dd; rw [iv]; ring
    have a1 := EΩ_adj iv Γ fun ω => g ω * dd s g ω
    have e1 : EΩ (fun ω => Γ ω * dd s g ω ^ 2) = -EΩ (fun ω => Γ ω * (g ω * dd s g ω)) - EΩ (fun ω => Γ ω * (g (s ω) * dd s g (s ω))) := by
      have : (fun ω => Γ ω * dd s g ω ^ 2) = fun ω => -(Γ ω * (g ω * dd s g ω)) - Γ ω * (g (s ω) * dd s g (s ω)) := by ext ω; rw [pt]; ring
      rw [this, EΩ_sub, EΩ_neg]
    have e2 : EΩ (fun ω => dd s Γ ω * (g ω * dd s g ω)) = EΩ (fun ω => Γ (s ω) * (g ω * dd s g ω)) - EΩ (fun ω => Γ ω * (g ω * dd s g ω)) := by
      rw [← EΩ_sub]; congr 1; ext ω; unfold dd; ring
    rw [e1, e2, a1]; ring
  have total : EΩ (fun ω => Γ ω ^ 2) = 2 * EΩ (fun ω => Γ ω * g ω * D ω) -
      𝔼 s ∈ S, EΩ (fun ω => dd s Γ ω * (g ω * dd s g ω)) := by
    have e0 : EΩ (fun ω => Γ ω ^ 2) = 𝔼 s ∈ S, EΩ (fun ω => Γ ω * dd s g ω ^ 2) := by
      rw [← EΩ_expect]; congr 1; ext ω; rw [sq, ← mul_expect]; simp only [hΓ, Gam]
    rw [e0, expect_congr rfl one, expect_sub_distrib, ← mul_expect, ← EΩ_expect]
    have : ∀ ω, 𝔼 s ∈ S, Γ ω * (g ω * dd s g ω) = -(Γ ω * g ω * D ω) := fun ω => by
      rw [← mul_expect, ← mul_expect]; simp only [hD, Dir, dd]
      rw [expect_sub_distrib, expect_sub_distrib]; ring
    rw [show (fun ω => 𝔼 s ∈ S, Γ ω * (g ω * dd s g ω)) = fun ω => -(Γ ω * g ω * D ω) from funext this, EΩ_neg]; ring
  -- the first term
  have t1 : 2 * EΩ (fun ω => Γ ω * g ω * D ω) ≤ 2 * B * (a * d) := by
    have : EΩ (fun ω => Γ ω * g ω * D ω) ≤ EΩ (fun ω => Γ ω * (B * |D ω|)) := EΩ_mono fun ω => by
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Γ0 ω)
      calc g ω * D ω ≤ |g ω * D ω| := le_abs_self _
        _ = |g ω| * |D ω| := abs_mul _ _
        _ ≤ B * |D ω| := mul_le_mul_of_nonneg_right (hg ω) (abs_nonneg _)
    have c := EΩ_cs Γ fun ω => |D ω|
    simp only [sq_abs] at c
    have e : EΩ (fun ω => Γ ω * (B * |D ω|)) = B * EΩ (fun ω => Γ ω * |D ω|) := by rw [← EΩ_mul]; congr 1; ext; ring
    rw [e] at this
    nlinarith [mul_le_mul_of_nonneg_left c B0]
  -- the second term
  have t2 : -𝔼 s ∈ S, EΩ (fun ω => dd s Γ ω * (g ω * dd s g ω)) ≤ B * (2 * a) * (2 * d) := by
    have pt : ∀ s ω, dd s Γ ω = 𝔼 t ∈ S, (dd t g (s ω) + dd t g ω) * dd s (dd t g) ω := fun s ω => by
      simp only [hΓ, Gam, dd]; rw [← expect_sub_distrib]; exact expect_congr rfl fun _ _ => by ring
    have e : 𝔼 s ∈ S, EΩ (fun ω => dd s Γ ω * (g ω * dd s g ω)) =
        𝔼 st ∈ S ×ˢ S, EΩ (fun ω => g ω * dd st.1 g ω * (dd st.2 g (st.1 ω) + dd st.2 g ω) * dd st.1 (dd st.2 g) ω) := by
      rw [expect_product]
      refine expect_congr rfl fun s _ => ?_
      simp only [pt, expect_mul, ← EΩ_expect]
      congr 1; ext ω; exact expect_congr rfl fun _ _ => by ring
    rw [e]
    set X : Equiv.Perm Ω × Equiv.Perm Ω → Ω → ℝ := fun st ω => |dd st.1 g ω| * |dd st.2 g (st.1 ω) + dd st.2 g ω|
    set Y : Equiv.Perm Ω × Equiv.Perm Ω → Ω → ℝ := fun st ω => |dd st.1 (dd st.2 g) ω|
    have b1 : -𝔼 st ∈ S ×ˢ S, EΩ (fun ω => g ω * dd st.1 g ω * (dd st.2 g (st.1 ω) + dd st.2 g ω) * dd st.1 (dd st.2 g) ω) ≤
        B * 𝔼 st ∈ S ×ˢ S, EΩ (fun ω => X st ω * Y st ω) := by
      rw [← expect_neg_distrib, mul_expect]
      refine expect_le_expect fun st _ => ?_
      rw [← EΩ_neg, ← EΩ_mul]
      refine EΩ_mono fun ω => ?_
      simp only [X, Y]
      have h1 : -(g ω * dd st.1 g ω * (dd st.2 g (st.1 ω) + dd st.2 g ω) * dd st.1 (dd st.2 g) ω) ≤
          |g ω| * (|dd st.1 g ω| * |dd st.2 g (st.1 ω) + dd st.2 g ω| * |dd st.1 (dd st.2 g) ω|) := by
        rw [← abs_mul, ← abs_mul, ← abs_mul]
        refine (neg_le_abs _).trans (le_of_eq ?_); congr 1; ring
      calc _ ≤ _ := h1
        _ ≤ B * (|dd st.1 g ω| * |dd st.2 g (st.1 ω) + dd st.2 g ω| * |dd st.1 (dd st.2 g) ω|) := mul_le_mul_of_nonneg_right (hg ω) (by positivity)
        _ = _ := by ring
    have b2 := cs2 (S ×ˢ S) X Y
    have xx : 𝔼 st ∈ S ×ˢ S, EΩ (fun ω => X st ω ^ 2) ≤ 4 * EΩ (fun ω => Γ ω ^ 2) := by
      have p1 : ∀ st ∈ S ×ˢ S, EΩ (fun ω => X st ω ^ 2) ≤ 2 * EΩ (fun ω => dd st.1 g ω ^ 2 * dd st.2 g ω ^ 2) + 2 * EΩ (fun ω => dd st.1 g ω ^ 2 * dd st.2 g ω ^ 2) := by
        intro st hst
        have iv := hS.inv st.1 (mem_product.1 hst).1
        have q : EΩ (fun ω => dd st.1 g ω ^ 2 * dd st.2 g (st.1 ω) ^ 2) = EΩ (fun ω => dd st.1 g ω ^ 2 * dd st.2 g ω ^ 2) := by
          rw [← EΩ_perm st.1 fun ω => dd st.1 g ω ^ 2 * dd st.2 g ω ^ 2]
          congr 1; ext ω; rw [dd_sq_inv iv]
        calc EΩ (fun ω => X st ω ^ 2) ≤ EΩ (fun ω => 2 * (dd st.1 g ω ^ 2 * dd st.2 g (st.1 ω) ^ 2) + 2 * (dd st.1 g ω ^ 2 * dd st.2 g ω ^ 2)) := by
              refine EΩ_mono fun ω => ?_
              simp only [X, mul_pow, sq_abs]
              nlinarith [mul_nonneg (sq_nonneg (dd st.1 g ω)) (sq_nonneg (dd st.2 g (st.1 ω) - dd st.2 g ω))]
          _ = _ := by rw [EΩ_add, EΩ_mul, EΩ_mul, q]
      refine (expect_le_expect p1).trans (le_of_eq ?_)
      rw [expect_congr rfl fun st _ => (show 2 * EΩ (fun ω => dd st.1 g ω ^ 2 * dd st.2 g ω ^ 2) + 2 * EΩ (fun ω => dd st.1 g ω ^ 2 * dd st.2 g ω ^ 2)
        = 4 * EΩ (fun ω => dd st.1 g ω ^ 2 * dd st.2 g ω ^ 2) by ring), ← mul_expect, expect_product]
      congr 1
      simp only
      rw [show (𝔼 i ∈ S, 𝔼 j ∈ S, EΩ fun ω => dd i g ω ^ 2 * dd j g ω ^ 2) = 𝔼 i ∈ S, EΩ (fun ω => 𝔼 j ∈ S, dd i g ω ^ 2 * dd j g ω ^ 2) from
        expect_congr rfl fun i _ => (EΩ_expect _ _).symm, ← EΩ_expect]
      congr 1; ext ω
      simp only [hΓ, Gam]
      rw [sq, expect_mul_expect]
    have yy := dd2 hS g
    have Y2 : 𝔼 st ∈ S ×ˢ S, EΩ (fun ω => Y st ω ^ 2) = 4 * EΩ (fun ω => D ω ^ 2) := by
      simp only [Y, sq_abs]; exact yy
    have s1 : √(𝔼 st ∈ S ×ˢ S, EΩ fun ω => X st ω ^ 2) ≤ 2 * a := by
      rw [show 2 * a = √(4 * EΩ fun ω => Γ ω ^ 2) by
        rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt xx
    have s2 : √(𝔼 st ∈ S ×ˢ S, EΩ fun ω => Y st ω ^ 2) = 2 * d := by
      rw [Y2, Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
    have d0 : 0 ≤ d := Real.sqrt_nonneg _
    calc _ ≤ _ := b1
      _ ≤ B * (√(𝔼 st ∈ S ×ˢ S, EΩ fun ω => X st ω ^ 2) * √(𝔼 st ∈ S ×ˢ S, EΩ fun ω => Y st ω ^ 2)) := mul_le_mul_of_nonneg_left b2 B0
      _ ≤ B * (2 * a * (2 * d)) := by rw [s2]; gcongr
      _ = _ := by ring
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have d0 : 0 ≤ d := Real.sqrt_nonneg _
  have aa : a ^ 2 = EΩ (fun ω => Γ ω ^ 2) := Real.sq_sqrt (EΩ_nonneg fun _ => sq_nonneg _)
  have dd' : d ^ 2 = EΩ (fun ω => D ω ^ 2) := Real.sq_sqrt (EΩ_nonneg fun _ => sq_nonneg _)
  have key : a ^ 2 ≤ 6 * B * d * a := by rw [aa, total]; nlinarith
  have k2 : a ≤ 6 * B * d := by
    rcases eq_or_lt_of_le a0 with h | h
    · rw [← h]; positivity
    · nlinarith
  rw [← aa, ← dd']
  calc a ^ 2 ≤ (6 * B * d) ^ 2 := pow_le_pow_left₀ a0 k2 2
    _ = _ := by ring

end Last.Sc
