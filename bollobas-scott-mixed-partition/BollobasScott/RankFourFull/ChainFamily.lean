module

public import BollobasScott.RankFourFull.ChainUnique

@[expose] public section

namespace BollobasScott.RankFour.Full.Chain
noncomputable section
open Finset FiniteSchedule
set_option maxHeartbeats 3200000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {r : V → State V → ℝ} {μ ν : State V → ℝ}

variable {u : State V → ℝ}

theorem family_continuous (R : (V → ℝ) → V → State V → ℝ)
    (pos : ∀ d i s, 0 < R d i s) (cont : ∀ i s, Continuous (fun d => R d i s))
    (law : (V → ℝ) → State V → ℝ)
    (m : ∀ d, law d ∈ simplex V) (bal : ∀ d, balanced (R d) (law d)) :
    Continuous law := by
  let : CompactSpace ↥(simplex V) := isCompact_iff_compactSpace.mp compact
  let pair := (V → ℝ) × ↥(simplex V)
  have graph : IsClosed {z : pair | balanced (R z.1) z.2.val} := by
    unfold balanced
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun s => isClosed_eq ?_ continuous_const
    have a (t : State V) : Continuous (fun z : pair => z.2.val t) :=
      (continuous_apply t).comp (continuous_subtype_val.comp continuous_snd)
    unfold flux
    apply continuous_finsetSum
    intro i _
    exact ((a _).mul ((cont i _).comp continuous_fst)).sub
      ((a _).mul ((cont i _).comp continuous_fst))
  rw [continuous_iff_isClosed]
  intro C hc
  have eq : law ⁻¹' C = Prod.fst '' ({z : pair | balanced (R z.1) z.2.val} ∩
      {z : pair | z.2.val ∈ C}) := by
    ext d
    constructor
    · intro h
      exact ⟨(d,⟨law d,m d⟩),⟨bal d,h⟩,rfl⟩
    rintro ⟨⟨d,ν⟩,⟨h,inC⟩,rfl⟩
    change law d ∈ C
    rw [unique (pos d) (m d) ν.property (bal d) h]
    exact inC
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (graph.inter
    (hc.preimage (continuous_subtype_val.comp continuous_snd)))

lemma symmetric (m : μ ∈ simplex V) (bal : balanced r μ)
    (pos : ∀ i s, 0 < r i s) (sym : ∀ i s, r i (reverse s) = r i s) :
    ∀ s, μ (reverse s) = μ s := by
  let ν := fun s => μ (reverse s)
  have n : ν ∈ simplex V := by
    let e : Equiv (State V) (State V) := ⟨reverse,reverse,reverse_twice,reverse_twice⟩
    exact ⟨fun s => m.1 _, (Equiv.sum_comp e μ).trans m.2⟩
  have b : balanced r ν := by
    intro s
    simpa only [flux,← reverse_flip,sym,ν] using bal (reverse s)
  exact fun s => congrFun (unique pos n m b bal) s

omit [DecidableEq V] in
lemma jump_cap (small : ∀ s, |u s| ≤ 237/500) (d : V → ℝ) (s : State V) :
    ∑ i, jump (rates d) (biases d) u i s ≤ (Fintype.card V : ℝ)+1 := by
  refine le_trans (b := ∑ _i : V, (1:ℝ)) (sum_le_sum ?_) (by simp)
  intro i _
  obtain ⟨p,a,b,c⟩ := bounds (d i)
  have h : spin i s * u s ≤ 237/500 := by
    unfold spin
    split <;> linarith [(abs_le.mp (small s)).1,(abs_le.mp (small s)).2]
  have k : 1 + bias (d i) * spin i s * u s ≤ 2 := by
    linarith only [c,mul_le_mul_of_nonneg_left h (zero_le_one.trans b)]
  unfold jump rates biases
  linarith only [a,mul_le_mul_of_nonneg_left k p.le]

theorem family (V : Type) [Fintype V] [DecidableEq V] : FamilyProperty V := by
  intro u small odd
  let R := fun d : V → ℝ => jump (rates d) (biases d) u
  have pos (d) (i) (s) : 0 < R d i s :=
    positive_jump (l := rates d) (B := biases d) (u := u) (i := i) (s := s)
      (bounds _).1 (bounds _).2.2 (small s)
  have cont (i s) : Continuous (fun d => R d i s) := by
    have l : Continuous (fun d : V → ℝ => rates d i) := continuous_schedule.1.comp (continuous_apply i)
    have b : Continuous (fun d : V → ℝ => biases d i) := continuous_schedule.2.comp (continuous_apply i)
    exact (l.mul (continuous_const.add ((b.mul continuous_const).mul continuous_const))).div_const _
  have rev (d i s) : R d i (reverse s) = R d i s := by
    simp [R,jump,reverse_spin,odd]
  choose law m bal using (fun d => exists_balanced (pos d) (by positivity) (jump_cap small d))
  exact ⟨law,family_continuous R pos cont law m bal,
    fun d => invariance (m d) (bal d),fun d => positive (pos d) (m d) (bal d),
    fun d => symmetric (m d) (bal d) (pos d) (rev d)⟩

end
end BollobasScott.RankFour.Full.Chain
