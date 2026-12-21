module

public import TreeSwitchZero.ParamPrefix

@[expose] public section


/-! A cleared exchange identity with the full ordering fixed.
The numerator is polynomial and all factors in its denominator are
permitted by that ordering. Addition and composition combine the lists
of factors. -/
namespace TreeSwitchZero.Residue.Forms
open Finset MvPolynomial Primitive Primitive.Poly
noncomputable section
variable {J ι V : Type}

variable [DecidableEq ι] [Fintype J] [Fintype ι] [DecidableEq V]
  {e : J → V} {w : ι → Vector V} {order : List (ι × ι)}
  {M : Submodule ℝ (RatFun V)} {g g' : RatFun V} {y z : MvPolynomial ι (RatFun V)}

def Moves (e : J → V) (w : ι → Vector V) (order : List (ι × ι))
    (M : Submodule ℝ (RatFun V)) (g : RatFun V) (y : MvPolynomial ι (RatFun V)) : Prop :=
  ∃ (ps : List (MvPolynomial ι ℝ)) (u : MvPolynomial ι (RatFun V)),
    Supported M u ∧ ExactTop e w (extend ps.prod * y - C g * u) ∧
    ∀ p ∈ ps, Exchange.Possible order p

lemma Moves.add (hy : Moves e w order M g y) (hz : Moves e w order M g z) :
    Moves e w order M g (y + z) := by
  obtain ⟨ps,u,hu,he,hp⟩ := hy
  obtain ⟨qs,v,hv,hf,hq⟩ := hz
  refine ⟨ps ++ qs,_,(hu.mul qs.prod).add (hv.mul ps.prod),?_,?_⟩
  · rw [List.prod_append,map_mul]
    convert (he.mul qs.prod).add (hf.mul ps.prod) using 1
    ring
  · intro t ht
    exact (List.mem_append.mp ht).elim (hp t) (hq t)

lemma Moves.mul (hy : Moves e w order M g y) (q : MvPolynomial ι ℝ) :
    Moves e w order M g (extend q * y) := by
  obtain ⟨ps,u,hu,he,hp⟩ := hy
  refine ⟨ps,_,hu.mul q,?_,hp⟩
  convert he.mul q using 1
  ring

lemma moves_sum {κ : Type} (s : Finset κ) (f : κ → MvPolynomial ι (RatFun V))
    (h : ∀ i ∈ s, Moves e w order M g (f i)) : Moves e w order M g (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨[], 0, ?_, ?_, by simp⟩
    · intro k
      simp
    · simpa using (exact_zero (e := e) (w := w))
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

lemma moves_poly (h : ∀ t ∈ M, Moves e w order M g' (C g * C t))
    (hy : Supported M y) : Moves e w order M g' (C g * y) := by
  obtain ⟨s,p,hm,hp⟩ := supported_sum hy
  rw [hp]
  rw [mul_sum]
  apply moves_sum
  intro i hi
  rw [mul_left_comm]
  exact (h _ (hm i hi)).mul _

lemma Moves.trans (hy : Moves e w order M g y)
    (h : ∀ t ∈ M, Moves e w order M g' (C g * C t)) : Moves e w order M g' y := by
  obtain ⟨ps,u,hu,he,hp⟩ := hy
  obtain ⟨qs,v,hv,hf,hq⟩ := moves_poly h hu
  refine ⟨ps ++ qs,v,hv,?_,?_⟩
  · rw [List.prod_append,map_mul]
    convert (he.mul qs.prod).add hf using 1
    ring
  · intro t ht
    exact (List.mem_append.mp ht).elim (hp t) (hq t)

def factor (a : ι → Pol V) (p : ι × ι) := inc (a p.1) / inc (a p.2)

variable {a : ι → Pol V} {q : Pol V} {pre post : List (ι × ι)}

lemma ExchangeStep.move (step : ExchangeStep e a q M)
    (ha : ∀ i, a i ≠ 0) (hq : q ≠ 0) (hg : g ≠ 0) (ht : Tracks a q pre g)
    (p : ι × ι) (hpre : pre ≠ []) (hs : order = pre ++ p :: post) (t : RatFun V) (hm : t ∈ M) :
    Moves e (twist a q) order M (g * factor a p) (C g * C t) := by
  obtain ⟨ps,hp,u,hu,x,hx⟩ := step p.1 p.2
    (fun i => changes pre i - if i = p.2 then 1 else 0) t hm
  refine ⟨ps,u,hu,?_,?_⟩
  · have he := transport_shift e (twist a q)
      (mul_ne_zero hg (div_ne_zero (inc_ne hq) (inc_ne (ha p.2))))
      (ht.translate hg ha hq p.2) x
    rw [hx] at he
    have e₁ : g * (inc q / inc (a p.2)) * (inc (a p.2) / inc q * t) = g * t := by
      have hn := inc_ne hq
      have hb := inc_ne (ha p.2)
      field_simp
    have e₂ : g * (inc q / inc (a p.2)) * (inc (a p.1) / inc q) = g * factor a p := by
      have hn := inc_ne hq
      have hb := inc_ne (ha p.2)
      unfold factor
      field_simp
    rw [mul_sub, mul_left_comm, ← map_mul, e₁, ← mul_assoc (C _) (C _), ← map_mul, e₂,
      map_mul C g t] at he
    exact he
  · intro r hr
    obtain ⟨F,h₁,h₂,rfl⟩ := hp r hr
    exact possible_shift hpre hs F h₁ h₂

end
end TreeSwitchZero.Residue.Forms
