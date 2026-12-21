module

public import TreeSwitchZero.Visibility

@[expose] public section


/-! A cyclic certificate rewrites an eigenvector in terms of a bounded
number of scalar functionals. All matrix equalities in the certificate
are over the integers. -/
namespace TreeSwitchZero.Visibility
open Polynomial Finset Matrix TreeSwitch TreePilot CensusCheck
open scoped Classical

noncomputable def hornerQ (d : ℤ) : List ℤ → ℚ[X]
  | [] => C (d : ℚ)
  | c :: cs => X * hornerQ d cs + C (c : ℚ)

theorem hornerQ_one (cs : List ℤ) : hornerQ 1 cs = monicPoly cs := by
  induction cs with
  | nil => simp [hornerQ, monicPoly]
  | cons c cs ih => simp [hornerQ, monicPoly, ih]

theorem coord_ne (cs : List ℤ) (h : ∃ c ∈ cs, c ≠ 0) :
    hornerQ 0 cs ≠ 0 ∧ (hornerQ 0 cs).natDegree < cs.length := by
  induction cs with
  | nil => simp at h
  | cons c cs ih =>
    rw [hornerQ]
    by_cases he : ∃ d ∈ cs, d ≠ 0
    · obtain ⟨hn,hl⟩ := ih he
      have ht : (C (c : ℚ)).natDegree < (X * hornerQ 0 cs).natDegree := by
        rw [natDegree_mul X_ne_zero hn]
        simp
      have hd := natDegree_add_eq_left_of_natDegree_lt ht
      rw [natDegree_mul X_ne_zero hn, natDegree_X] at hd
      exact ⟨fun hz => by rw [hz, natDegree_zero] at hd; omega, by rw [hd,List.length_cons]; omega⟩
    push Not at he
    have hz : hornerQ 0 cs = 0 := by
      clear ih h
      induction cs with
      | nil => simp [hornerQ]
      | cons d ds ih =>
        simp [hornerQ, he d (by simp), ih (fun a ha => he a (by simp [ha]))]
    have hc : c ≠ 0 := by
      obtain ⟨d,hd,hn⟩ := h
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hn
      · exact (hn (he d hd)).elim
    simp [hz,hc]

theorem coord_eval_ne (cs f : List ℤ) (l : ℝ)
    (he : minpoly ℚ l = monicPoly f)
    (h : ∃ c ∈ cs, c ≠ 0) (hlen : cs.length ≤ f.length) :
    aeval l (hornerQ 0 cs) ≠ 0 := by
  intro hz
  obtain ⟨hn,hl⟩ := coord_ne cs h
  have le := natDegree_le_of_dvd (minpoly.dvd ℚ l hz) hn
  rw [he,(monicPoly_spec f).2] at le
  omega

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def realAdj (N : V → Finset V) : Matrix V V ℝ := (adj N).map (Int.castRingHom ℝ)

def act (N : V → Finset V) (b : V → ℤ) (d : ℤ) : List ℤ → V → ℤ
  | [] => fun v => d * b v
  | c :: cs => fun v => (∑ j ∈ N v, act N b d cs j) + c * b v

noncomputable def pair (b : V → ℤ) (x : V → ℝ) := (fun i => (b i : ℝ)) ⬝ᵥ x

theorem act_pair (N : V → Finset V) (b : V → ℤ) (d : ℤ) (cs : List ℤ)
    (ha : (realAdj N).IsSymm)
    (x : V → ℝ) (l : ℝ) (hx : realAdj N *ᵥ x = l • x) :
    pair (act N b d cs) x = aeval l (hornerQ d cs) * pair b x := by
  induction cs with
  | nil =>
    simp [pair, hornerQ, act, dotProduct, Finset.mul_sum, mul_assoc]
  | cons c cs ih =>
    let y := act N b d cs
    have hrec : (fun i => (act N b d (c :: cs) i : ℝ)) =
        realAdj N *ᵥ (fun i => (y i : ℝ)) + (c : ℝ) • (fun i => (b i : ℝ)) := by
      ext i
      simp [realAdj, act, y, mulVec, dotProduct, adj, apply_ite]
    unfold pair at *
    rw [hrec, add_dotProduct, smul_dotProduct, ← ha.eq, mulVec_transpose, ← dotProduct_mulVec, hx,
        dotProduct_smul]
    simp only [y, ih, hornerQ, map_add, map_mul, aeval_X, smul_eq_mul, add_mul,
      mul_assoc, map_intCast]

end TreeSwitchZero.Visibility
