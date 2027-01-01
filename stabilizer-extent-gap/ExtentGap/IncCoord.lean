module
public import ExtentGap.IncLabels
public import ExtentGap.IncRank
public import ExtentGap.Rank

noncomputable section
@[expose] public section
open Classical Finset Module
namespace ExtentGap.Inc
variable {ι : Type} {j d p : ℕ}

abbrev Tests (j d : ℕ) := (Fin (j+1) → F) →ₗ[F] (Fin d → F)

/-- Evaluation of all affine forms, with the constant coefficient first. -/
def forms (X : ι → Bits j) : (Fin (j+1) → F) →ₗ[F] (ι → F) where
  toFun u i := u 0 + ∑ c : Fin j, vec (X i) c * u c.succ
  map_add' u v := by
    funext i
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
    ac_rfl
  map_smul' a u := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,mul_add,mul_sum,RingHom.id_apply]
    simp_rw [mul_left_comm a]

theorem forms_range (X : ι → Bits j) : (forms X).range = coords X := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    have e : forms X u = u 0 • (1 : ι → F) +
        ∑ c : Fin j, u c.succ • (fun i => letter (X i c)) := by
      funext i
      simp [forms,Finset.sum_apply,mul_comm,vec,letter]
    rw [e]
    exact (coords X).add_mem ((coords X).smul_mem _ (coord_one _))
      ((coords X).sum_mem fun c _ => (coords X).smul_mem _ (coord_col X c))
  · refine Submodule.span_le.mpr ?_
    rintro _ (rfl|⟨c,rfl⟩)
    · exact ⟨Fin.cons 1 (fun _ => 0), by ext; simp [forms]⟩
    · exact ⟨Fin.cons 0 (fun k => if k = c then 1 else 0), by
        funext i; simp [forms,mul_ite]; rfl⟩

def omitFirst (j : ℕ) : (Fin (j+1) → F) →ₗ[F] (Fin j → F) where
  toFun v i := v i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Identical labels imply row differences in the projected annihilator. -/
theorem no_pairs (X : ι → Bits j) (f : Tests j d) (hc : ¬ Crowded p d X) :
    ¬ ∃ e : (Fin p ⊕ Fin p) ↪ ι, ∀ k, ∀ l ∈ f.ker.map (forms X),
        l (e (.inl k)) = l (e (.inr k)) := by
  rintro ⟨e,he⟩
  apply hc
  refine ⟨(orth f.ker).map (omitFirst j),?_,e,?_⟩
  · apply (Submodule.finrank_map_le _ _).trans
    have h := orth_dim f.ker
    have h' := f.finrank_range_add_finrank_ker
    have hr := dim_le_card f.range
    rw [finrank_pi] at h'
    rw [Fintype.card_fin] at hr
    unfold dim at h hr
    omega
  · intro k
    let a := e (.inl k)
    let b := e (.inr k)
    refine ⟨Fin.cons 0 (vec (X a) + vec (X b)),?_,?_⟩
    · intro u hu
      have h : forms X u a = forms X u b := he k _ ⟨u,hu,rfl⟩
      simp only [forms,LinearMap.coe_mk,AddHom.coe_mk,add_right_inj] at h
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,Pi.add_apply,zero_mul,zero_add,add_mul,
        sum_add_distrib,h]
      exact (show ∀ x : F, x + x = 0 by decide) _
    · funext i; simp [omitFirst,a,b]

variable [Fintype ι]

theorem has_tests (Y : ι → Bits (j+1)) (hy : balanced Y)
    (hd : qr Y ≤ qr (cut Y) + d) :
    ∃ f : Tests j d, (fun i => letter (Y i 0)) ∈
      admissible (squares (cut Y)) (f.ker.map (forms (cut Y))) := by
  let z := fun i => letter (Y i 0)
  let T := (LinearMap.mulLeft F z).comp (forms (cut Y))
  have hh : T.range ≤ squares Y := by
    rintro _ ⟨u,rfl⟩
    apply cross_mem Y (x := forms (cut Y) u)
    rw [← forms_range]
    exact ⟨u,rfl⟩
  obtain ⟨f,hf⟩ := constraints (square_cut_le Y) hd T hh
  refine ⟨f,column_orth hy,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact hf u hu

end ExtentGap.Inc
