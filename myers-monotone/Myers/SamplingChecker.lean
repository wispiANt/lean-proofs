module

public import Myers.SamplingBook

@[expose] public section

/-! Executable labelled checker. The same verified enumeration is used twice,
for the 720 assignments and for the 720 patterns. Only a pattern whose code is
minimal in its orbit requires an arithmetic check. -/
open Finset
namespace Myers.Sampling

def raw (c : Row) (π : Fin 6 → Fin 6) (w : Word) : ℤ :=
  value c (compareAt (read w.1)) (compareAt (π ∘ read w.1))

def run (b : Book) (c : Row) (π : Fin 6 → Fin 6) : ℤ :=
  (b.words.map (raw c π)).sum

theorem boolean_eq (f : Fin 6 → Fin 6) : boolean (bits f) = compareAt f := by
  exact boolean_bits f id

theorem run_eq (b : Book) (c : Row) (p : Perm) : run b c p = avg (score c) p := by
  unfold avg run
  symm
  refine b.sum_eq _ _ ?_
  intro w
  simp only [score, boolean_eq]
  rfl

def turned (p : Fin 6 → Fin 6) : Fin 6 → Fin 6 := fun i => (p i.rev).rev

def minimal (p q : Fin 6 → Fin 6) : Bool := decide
  (encode p ≤ encode q ∧ encode p ≤ encode (turned p) ∧ encode p ≤ encode (turned q))

def test (b : Book) (c : Row) (w : Word) : Bool :=
  let p := read w.1
  let q := read w.2
  if minimal p q then
    decide (0 ≤ run b c p + run b c q + run b c (turned p) + run b c (turned q))
  else true

theorem test_sound_min (b : Book) (c : Row) (h : b.words.all (test b c))
    (p : Perm) (hp : minimal p p.symm) : 0 ≤ orbitSum (score c) p := by
  have hx : p ∈ b.perms := List.mem_toFinset.mp (b.exhaustive.symm ▸ mem_univ p)
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
  have ht := List.all_eq_true.mp h w.1 w.2
  let π := b.asPerm w
  change (if minimal π π.symm then
    decide (0 ≤ run b c π + run b c π.symm + run b c (turn π) + run b c (turn π.symm))
    else true) = true at ht
  rw [ite_eq_left hp] at ht
  simpa only [run_eq, orbitSum] using of_decide_eq_true ht

theorem test_sound (b : Book) (c : Row) (h : b.words.all (test b c))
    (p : Perm) : 0 ≤ orbitSum (score c) p := by
  let m := test_sound_min b c h
  have ht : turn (turn p) = p := by apply Equiv.ext; intro i; change ((p i.rev.rev).rev).rev = _; simp
  have hu : turn (turn p.symm) = p.symm := by apply Equiv.ext; intro i; change ((p.symm i.rev.rev).rev).rev = _; simp
  have hs : (turn p).symm = turn p.symm := rfl
  have hv : (turn p.symm).symm = turn p := rfl
  have hp : minimal p p.symm ∨ minimal p.symm p ∨ minimal (turn p) (turn p.symm) ∨
      minimal (turn p.symm) (turn p) := by
    simp only [minimal, decide_eq_true_eq]
    change (encode p ≤ encode p.symm ∧ encode p ≤ encode (turn p) ∧ encode p ≤ encode (turn p.symm)) ∨
      (encode p.symm ≤ encode p ∧ encode p.symm ≤ encode (turn p.symm) ∧ encode p.symm ≤ encode (turn p)) ∨
      (encode (turn p) ≤ encode (turn p.symm) ∧ encode (turn p) ≤ encode (turn (turn p)) ∧
        encode (turn p) ≤ encode (turn (turn p.symm))) ∨
      (encode (turn p.symm) ≤ encode (turn p) ∧ encode (turn p.symm) ≤ encode (turn (turn p.symm)) ∧
        encode (turn p.symm) ≤ encode (turn (turn p)))
    rw [ht, hu]
    omega
  rcases hp with hp | hp | hp | hp
  · exact m _ hp
  · have := m p.symm hp
    simp only [orbitSum, Equiv.symm_symm] at this ⊢
    linarith
  · have := m (turn p) hp
    simp only [orbitSum, hs,ht,hu] at this ⊢
    linarith
  · have := m (turn p.symm) hp
    simp only [orbitSum,hv,ht,hu] at this ⊢
    linarith

theorem checker_sound (b : Book) (c : Row) (h : b.words.all (test b c))
    (hv : c.flags.Valid) {n : ℕ} (π : Equiv.Perm (Fin n)) (he : Allowed c (colour π)) :
    0 ≤ ∑ v, scalarAt c (colour π) v :=
  labelled_sound c π hv he (test_sound b c h)

end Myers.Sampling
