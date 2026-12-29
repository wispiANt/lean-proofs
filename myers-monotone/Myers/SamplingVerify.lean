module

public import Myers.SamplingQuick

@[expose] public section

open Finset
namespace Myers.Sampling.Grouped

def check (c : Row) (w : Word) : Bool :=
  let p := read w.1
  let q := read w.2
  if minimal p q then
    decide (0 ≤ quick c p + quick c q + quick c (turned p) + quick c (turned q))
  else true

theorem verify_min (b : Book) (c : Row) (h : b.words.all (check c))
    (p : Perm) (hp : minimal p p.symm) : 0 ≤ orbitSum (score c) p := by
  have hx : p ∈ b.perms := List.mem_toFinset.mp (b.exhaustive.symm ▸ mem_univ p)
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
  have ht := List.all_eq_true.mp h w.1 w.2
  let π := b.asPerm w
  change (if minimal π π.symm then
    decide (0 ≤ quick c π + quick c π.symm + quick c (turn π) + quick c (turn π.symm))
    else true) = true at ht
  rw [ite_eq_left hp] at ht
  simpa only [quick_eq, orbitSum] using of_decide_eq_true ht

theorem verify (b : Book) (c : Row) (h : b.words.all (check c))
    (p : Perm) : 0 ≤ orbitSum (score c) p := by
  let m := verify_min b c h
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

theorem compact_sound (b : Book) (c : Row) (h : b.words.all (check c))
    (hv : c.flags.Valid) {n : ℕ} (π : Equiv.Perm (Fin n)) (he : Allowed c (colour π)) :
    0 ≤ ∑ v, scalarAt c (colour π) v :=
  labelled_sound c π hv he (verify b c h)

end Myers.Sampling.Grouped
