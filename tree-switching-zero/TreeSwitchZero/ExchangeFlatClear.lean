module

public import TreeSwitchZero.ExchangeFlatInduction
public import TreeSwitchZero.ParamSpan

@[expose] public section


/-! Saturation by the allowed denominator factors, and the polynomial
test for a cleared single-step exchange. -/
namespace TreeSwitchZero.Residue.Forms.Flat
open Finset MvPolynomial Primitive Primitive.Poly
noncomputable section
variable {ι P R : Type} [CommRing P] [CommRing R]

def Factors (μ : ι → P) (h b : ι) (ps : List P) :=
  ∀ p ∈ ps, ∃ s : Finset ι, h ∈ s ∧ b ∉ s ∧ p = ∑ i ∈ s, μ i

def Stable (f : P →+* R) (U : AddSubgroup R) := ∀ p z, z ∈ U → f p * z ∈ U

variable {f : P →+* R} {U : AddSubgroup R} (hf : Stable f U)
    (μ : ι → P) (h b : ι)

def sat (hf : Stable f U) (μ : ι → P) (h b : ι) : AddSubgroup R where
  carrier := {z | ∃ ps, Factors μ h b ps ∧ f ps.prod * z ∈ U}
  zero_mem' := ⟨[], by simp [Factors], by simp⟩
  add_mem' := by
    rintro x y ⟨ps,hp,ex⟩ ⟨qs,hq,ey⟩
    refine ⟨ps ++ qs, fun p e => (List.mem_append.mp e).elim (hp p) (hq p), ?_⟩
    rw [List.prod_append, map_mul, mul_add, mul_assoc, mul_left_comm, mul_assoc]
    exact U.add_mem (hf _ _ ex) (hf _ _ ey)
  neg_mem' := by
    rintro x ⟨ps,hp,ex⟩
    exact ⟨ps,hp,by rw [mul_neg]; exact U.neg_mem ex⟩

lemma into {x : R} (hx : x ∈ U) : x ∈ sat hf μ h b :=
  ⟨[], by simp [Factors], by simpa using hx⟩

lemma stable_sat : Stable f (sat hf μ h b) := by
  rintro p z ⟨ps,hp,hz⟩
  exact ⟨ps,hp,by rw [mul_left_comm]; exact hf _ _ hz⟩

lemma sat_test : Test (fun i => f (μ i)) h b (sat hf μ h b) where
  mul i := stable_sat hf μ h b (μ i)
  clear s hs hb z := by
    rintro ⟨ps,hp,hz⟩
    refine ⟨(∑ i ∈ s, μ i) :: ps, ?_, ?_⟩
    · intro p e
      rcases List.mem_cons.mp e with rfl | e
      · exact ⟨s,hs,hb,rfl⟩
      · exact hp p e
    · rw [List.prod_cons, map_mul, map_sum, mul_comm _ (f ps.prod), mul_assoc]
      exact hz

variable {V J : Type} [DecidableEq V] [Fintype J] [Fintype ι]
    (e : J → V) (w : ι → Vector V) (k : ι → ℝ) (M : Submodule ℝ (RatFun V))
    (d : RatFun V)

def differential : Poly ι (Vec J V) →+ MvPolynomial ι (RatFun V) where
  toFun x := rep ((upper e univ w).D x) +
    ∑ a, C (scalar (k a)) * rep (lift (dot (w a ∘ e)) x)
  map_zero' := by simp
  map_add' := by intros; simp [mul_add, sum_add_distrib]; abel

def target : AddSubgroup (MvPolynomial ι (RatFun V)) where
  carrier := {z | ∃ y, Supported M y ∧ ∃ x, differential e w k x = z - C d * y}
  zero_mem' := ⟨0,by intro i; simp,0,by simp⟩
  add_mem' := by
    rintro a b ⟨u,hu,x,hx⟩ ⟨v,hv,y,hy⟩
    exact ⟨u + v,hu.add hv,x+y,by rw [map_add,hx,hy,mul_add]; abel⟩
  neg_mem' := by
    rintro a ⟨u,hu,x,hx⟩
    have h0 : Supported M (0 : MvPolynomial ι (RatFun V)) := by intro i; simp
    exact ⟨0-u,h0.sub hu,0-x,by rw [map_sub,map_zero,hx,mul_sub,mul_zero]; abel⟩

omit [DecidableEq V] [Fintype ι] in
lemma lift_mult (p : Poly ι ℝ) (a : ι) (x : Poly ι (Vec J V)) :
    rep (lift (dot (w a ∘ e)) (multiply p p.support x)) =
      extend (rep p) * rep (lift (dot (w a ∘ e)) x) := by
  have he (i) : lift (dot (w a ∘ e)) (term i (p i) x) =
      term i (p i) (lift (dot (w a ∘ e)) x) := by
    induction x using Finsupp.induction with
    | zero => simp
    | single_add b y x _ _ ih =>
      rw [map_add,map_add,map_add,map_add,ih,term_single,lift_single,lift_single,
        term_single,dot_smul]
  rw [multiply_apply,map_sum]
  simp only [he]
  rw [← multiply_apply,rep_multiplier,rep_all]

lemma differential_mult (p : Poly ι ℝ) (x : Poly ι (Vec J V)) :
    differential e w k (multiply p p.support x) = extend (rep p) * differential e w k x := by
  have he : (upper e univ w).D (multiply p p.support x) =
      multiply p p.support ((upper e univ w).D x) := (clear e univ w p).commute x
  simp only [differential, AddMonoidHom.coe_mk, ZeroHom.coe_mk, he, rep_multiplier, rep_all,
    lift_mult, mul_add, mul_sum, mul_left_comm (extend (rep p)) (C _)]

lemma target_stable : Stable extend (target e w k M d) := by
  rintro p z ⟨y,hy,x,hx⟩
  exact ⟨_,hy.mul p,multiply (rep.symm p) (rep.symm p).support x,by
    rw [differential_mult,AddEquiv.apply_symm_apply,hx,mul_sub,mul_left_comm (extend p) (C d)]⟩

lemma target_basic {z : RatFun V} (hz : z ∈ M) :
    C (d * z) ∈ target e w k M d :=
  ⟨C z,supported_C hz,0,by simp⟩

end
end TreeSwitchZero.Residue.Forms.Flat
