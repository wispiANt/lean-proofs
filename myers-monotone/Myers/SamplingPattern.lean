module

public import Myers.SamplingPSD

@[expose] public section

/-! Normalizing the averaging inequality over assignments and the four
colour-preserving symmetries. The first coordinate is normalized to the
identity only *after* taking the sum over assignments. -/
open Finset
namespace Myers.Sampling

abbrev Perm := Equiv.Perm (Fin 6)
abbrev OrderBits := Fin 6 → Fin 6 → Prop
abbrev Score := OrderBits → OrderBits → ℤ

def bits {α : Type*} [LT α] (x : Draw α) : OrderBits := fun i j => x i < x j

def avg (F : Score) (π : Perm) : ℤ :=
  ∑ p : Perm, F (bits p) (bits (π ∘ p))

def turn (π : Perm) : Perm := (Fin.revPerm.trans π).trans Fin.revPerm

def orbitSum (F : Score) (π : Perm) : ℤ :=
  avg F π + avg F π.symm + avg F (turn π) + avg F (turn π.symm)

def fourWays (F : Score) (x y : OrderBits) : ℤ :=
  F x y + F y x + F (flip x) (flip y) + F (flip y) (flip x)

theorem avg_relabel (F : Score) (x y : Perm) :
    ∑ p : Perm, F (bits (x ∘ p)) (bits (y ∘ p)) = avg F (x.symm.trans y) := by
  unfold avg
  refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun p => ?_
  have e : ⇑(x.symm.trans y) ∘ (x * p : Perm) = y ∘ p := by
    funext i
    change y (x.symm (x (p i))) = y (p i)
    rw [Equiv.symm_apply_apply]
  change _ = F (bits (x * p : Perm)) (bits (⇑(x.symm.trans y) ∘ (x * p : Perm)))
  rw [e]
  rfl

theorem avg_turn (F : Score) (x y : Perm) :
    ∑ p : Perm, F (flip (bits (x ∘ p))) (flip (bits (y ∘ p))) =
      avg F (turn (x.symm.trans y)) := by
  have e (a p : Perm) : flip (bits (a ∘ p)) = bits (⇑(a.trans Fin.revPerm) ∘ p) := by
    funext i j
    change (a (p j) < a (p i)) = ((a (p i)).rev < (a (p j)).rev)
    exact propext Fin.rev_lt_rev.symm
  simp only [e, avg_relabel]
  rfl

theorem avg_fourWays (F : Score) (x y : Perm) :
    ∑ p : Perm, fourWays F (bits (x ∘ p)) (bits (y ∘ p)) = orbitSum F (x.symm.trans y) := by
  unfold fourWays orbitSum
  simp only [sum_add_distrib, avg_relabel, avg_turn]
  rfl

theorem rank_exists {α : Type*} [LinearOrder α] (x : Draw α) (hx : Function.Injective x) :
    ∃ a : Perm, ∀ p : Perm, bits (x ∘ p) = bits (a ∘ p) := by
  let a := Tuple.sort x
  have h : StrictMono (x ∘ a) := (Tuple.monotone_sort x).strictMono_of_injective
    (hx.comp a.injective)
  refine ⟨a.symm, fun p => ?_⟩
  funext i j
  change (x (p i) < x (p j)) = (a.symm (p i) < a.symm (p j))
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    propext (h.lt_iff_lt (a := a.symm (p i)) (b := a.symm (p j)))

def axis {n N : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n × Fin N) : Fin n ×ₗ Fin N :=
  toLex (π v.1, v.2)

theorem axis_inj {n N : ℕ} (π : Equiv.Perm (Fin n)) (v : Draw (Fin n × Fin N))
    (ht : Function.Injective (Prod.snd ∘ v)) : Function.Injective (axis π ∘ v) := by
  intro i j h
  exact ht (congrArg (fun z => (ofLex z).2) h)

/-- A red pair is concordant, including when both draws are of the same vertex. -/
theorem concordant {n N : ℕ} (π : Equiv.Perm (Fin n)) (x y : Fin n × Fin N) :
    (axis 1 x < axis 1 y ↔ axis π x < axis π y) ↔
      (x.1 < y.1 ↔ π x.1 < π y.1) := by
  by_cases h : x.1 = y.1
  · simp [axis, Prod.Lex.toLex_lt_toLex, h]
  · simp [axis, Prod.Lex.toLex_lt_toLex, h, π.injective.eq_iff]

/-- The scalar may be evaluated using only untagged draws. Subtracted terms
depend on both coordinates of the tagged draws. Their joint expansion in terms
of the two order relations also supplies a uniform bound on tied draws. -/
theorem orbit_certificate {n : ℕ} {I : Type*} [Fintype I]
    (π : Equiv.Perm (Fin n)) (s : Draw (Fin n) → ℤ)
    (g : ∀ N : ℕ, I → Draw (Fin n × Fin N) → ℤ) (hg : ∀ N i, RootTerm (g N i))
    (F : Score) (horb : ∀ a, 0 ≤ orbitSum F a)
    (he : ∀ N v, s (Prod.fst ∘ v) - ∑ i, g N i v =
      fourWays F (bits (axis 1 ∘ v)) (bits (axis π ∘ v))) :
    0 ≤ ∑ v, s v := by
  classical
  let B := fun z : OrderBits × OrderBits => (fourWays F z.1 z.2).natAbs
  refine certificate s g hg (univ.sup B) ?_ ?_
  · intro N v
    rw [he]
    have h (x y : OrderBits) : (fourWays F x y).natAbs ≤ univ.sup B :=
      le_sup (f := B) (mem_univ (x,y))
    have := h (bits (axis 1 ∘ v)) (bits (axis π ∘ v))
    omega
  · intro N v ht
    obtain ⟨x,hx⟩ := rank_exists _ (axis_inj 1 v ht)
    obtain ⟨y,hy⟩ := rank_exists _ (axis_inj π v ht)
    simp only [he]
    simp only [← Function.comp_assoc, hx, hy, avg_fourWays]
    exact horb _

end Myers.Sampling
