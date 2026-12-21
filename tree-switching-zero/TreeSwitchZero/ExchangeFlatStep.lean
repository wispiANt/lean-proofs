module

public import TreeSwitchZero.ExchangeFlatClear
public import TreeSwitchZero.ExchangeFlatDeletion
public import TreeSwitchZero.WedgeDot
public import TreeSwitchZero.ParamShift

@[expose] public section


/-! Wu and Yang, conclusion of Lemma 3.2. The contribution outside F
is a combination of the new basis fractions. The full sum is the
translated twisted differential of a closed primitive. -/
namespace TreeSwitchZero.Residue.Forms.Flat
open Finset MvPolynomial Primitive Primitive.Poly
noncomputable section
variable {ι V J : Type} [DecidableEq V] [Fintype J] [DecidableEq J] [Fintype ι]
    (e : J → V) (A : ι → Pol V) (q : Pol V)
    (k : ι → ℝ) (M : Submodule ℝ (RatFun V))

def value := Forms.wedge fun i => twist A q i ∘ e

omit [DecidableEq J] in
lemma translated (w : ι → Vector V) (u : Vec J V) (hu : div e u = 0) :
    differential e w k (Finsupp.single 0 u) =
      ∑ a, extend (X a + C (k a)) * C (dot (w a ∘ e) u) := by
  simp only [differential,AddMonoidHom.coe_mk,ZeroHom.coe_mk,rep_D_single,hu,map_zero,
    zero_add,lift_single,rep_single,extend,map_add,map_X,map_C,add_mul,sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [mul_comm,C_mul_X_eq_monomial]

omit [DecidableEq V] [Fintype J] [DecidableEq J] [Fintype ι] in
lemma del_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (l : List ι) (v : List ι → R) :
    f (del l v) = del l (fun j => f (v j)) := by
  induction l generalizing v with
  | nil => exact map_zero f
  | cons i l ih => rw [del,map_sub,del,ih]

def Covered (h : ι) (l : List ι) :=
  ∃ y ∈ M, value e A q l = inc (A h) / inc q * y

lemma single_list (ha : ∀ i, A i ≠ 0)
    (h b : ι)
    (finish : ∀ j : List ι, j.length = Fintype.card J →
      A h ∉ space A j → Covered e A q M h j)
    (l : List ι) (hl : l.length = Fintype.card J) (hb : A b ∉ space A l) :
    C (value e A q l) ∈ sat (target_stable e (twist A q) k M (inc (A h) / inc q))
      (fun a => X a + C (k a)) h b := by
  classical
  let d := inc (A h) / inc q
  let w := twist A q
  let μ := fun a => X a + C (k a)
  let v : List ι → MvPolynomial ι (RatFun V) := fun j => C (value e A q j)
  by_cases hh : A h ∈ space A l
  · have hv : Laws A l.length v := by
      rw [hl]
      have law := wedge_laws A e q ha
      exact ⟨fun t a b j ht => (congrArg C (law.swap t a b j ht)).trans (map_neg _ _),
        fun t a j ht => (congrArg C (law.diag t a j ht)).trans (map_zero _),
        fun t j a ht ha => (congrArg C (law.deletion t j a ht ha)).trans (del_map _ _ _)⟩
    apply decompose (sat_test (target_stable e w k M d) μ h b) l hv hh hb
    intro j hj hs ho
    apply into
    have hj' := hj.trans hl
    obtain ⟨u,hu,he⟩ := wedge_dot e w (twist_closed _ _) j hj'
    have all : act (fun a => extend (μ a)) univ v j ∈ target e w k M d := by
      refine ⟨0,by intro i; simp,Finsupp.single 0 u,?_⟩
      rw [mul_zero,sub_zero,translated _ _ _ _ hu]
      exact sum_congr rfl fun i _ => by rw [he]; rfl
    have rest : act (fun a => extend (μ a)) (univ \ cl A l) v j ∈ target e w k M d := by
      apply AddSubgroup.sum_mem
      intro i hi
      apply target_stable
      obtain ⟨y,hy,hy'⟩ := finish (i :: j) hj'
        (outside ho hs hh (fun e => (mem_sdiff.mp hi).2 (mem_cl.mpr e)))
      unfold v
      rw [hy']
      exact target_basic _ _ _ _ _ hy
    unfold act at all rest ⊢
    rw [← sum_sdiff (subset_univ (cl A l))] at all
    exact (AddSubgroup.add_mem_cancel_left _ rest).mp all
  · obtain ⟨y,hy,he⟩ := finish l hl hh
    rw [he]
    exact into _ _ _ _ (target_basic _ _ _ _ _ hy)

def Starts (b : ι) := {z | ∃ l : List ι, l.length = Fintype.card J ∧
  A b ∉ space A l ∧ z = value e A q l}

theorem step (ha : ∀ i, A i ≠ 0)
    (start : ∀ b t, t ∈ M → inc (A b) / inc q * t ∈ Submodule.span ℝ (Starts e A q b))
    (finish : ∀ h (j : List ι), j.length = Fintype.card J →
      A h ∉ space A j → Covered e A q M h j) :
    ExchangeStep e A q M := by
  intro h b k t ht
  let μ := fun a => X a + C (k a)
  let U := target_stable e (twist A q) k M (inc (A h) / inc q)
  suffices C (inc (A b) / inc q * t) ∈ sat U μ h b from this
  have hs := start b t ht
  generalize inc (A b) / inc q * t = z at hs ⊢
  induction hs using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l,hl,hb,rfl⟩ := hz
    exact single_list e A q k M ha h b (finish h) l hl hb
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
  | smul r z _ hz =>
    rw [Algebra.smul_def,map_mul]
    have he : extend (C r : MvPolynomial ι ℝ) = C (algebraMap ℝ (RatFun V) r) :=
      MvPolynomial.map_C _ _
    rw [← he]
    exact stable_sat U μ h b _ _ hz

end
end TreeSwitchZero.Residue.Forms.Flat
