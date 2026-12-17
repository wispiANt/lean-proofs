module

public import Badea.Spectral

@[expose] public section

/-!
The optional minimality consequence for the Badea example.
The two sets of generators are (T x, C x) and (T x, -C x). The strong
approximation for CT ensures that every nonzero closed invariant space
contains a nonzero generator of one sign. Its real preimage then has to
be the whole space by real transitivity.
-/

open Filter Topology
namespace Badea

section
attribute [local instance] pairModule pairContinuous
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T C : H →L[ℝ] H) (U : H × H →L[ℂ] H × H)
    (hU : ∀ x y, U (x,y) = (T x,T y))

private theorem mulI (x y : H) : Complex.I • (x,y) = (-y,x) := by
  change (Complex.I.re • x - Complex.I.im • y, Complex.I.im • x + Complex.I.re • y) = _
  simp

private theorem mulReal (r : ℝ) (x y : H) : (r : ℂ) • (x,y) = (r • x,r • y) := by
  change ((r : ℂ).re • x - (r : ℂ).im • y, (r : ℂ).im • x + (r : ℂ).re • y) = _
  simp

private def family : Set (Submodule ℂ (H × H)) :=
  {W | IsClosed (W : Set (H × H)) ∧ (∀ z ∈ W, U z ∈ W) ∧ ∀ x, (T x, C x) ∈ W}

private noncomputable def generated : Submodule ℂ (H × H) := sInf (family T C U)

private theorem generated_mem : generated T C U ∈ family T C U := by
  refine ⟨?_, ?_, ?_⟩
  · rw [generated, Submodule.coe_sInf]
    exact isClosed_iInter fun W => isClosed_iInter fun h => h.1
  · intro z hz
    exact Submodule.mem_sInf.mpr fun W hw =>
      hw.2.1 z (Submodule.mem_sInf.mp hz W hw)
  · intro x
    exact Submodule.mem_sInf.mpr fun W hw => hw.2.2 x

private theorem generated_nonzero [Nontrivial H] (hi : Function.Injective T) :
    generated T C U ≠ ⊥ := by
  intro he
  obtain ⟨x,hx⟩ := exists_ne (0 : H)
  have h := (generated_mem T C U).2.2 x
  rw [he, Submodule.mem_bot] at h
  exact hx (hi ((congrArg Prod.fst h).trans (map_zero T).symm))

include hU in
private theorem absorbs
    (hc : Commute T C)
    (htr : ∀ V : Submodule ℝ H, IsClosed (V : Set H) →
      (∀ z ∈ V, T z ∈ V) → V = ⊥ ∨ V = ⊤)
    (W : Submodule ℂ (H × H)) (hcl : IsClosed (W : Set (H × H)))
    (hw : ∀ z ∈ W, U z ∈ W) (x : H) (hx : x ≠ 0) (hm : (T x,C x) ∈ W) :
    generated T C U ≤ W := by
  let V : Submodule ℝ H :=
    { carrier := {u | (T u,C u) ∈ W}
      zero_mem' := by simp; exact W.zero_mem
      add_mem' := by
        intro u v hu hv
        change (T (u+v),C (u+v)) ∈ W
        rw [map_add, map_add]
        exact W.add_mem hu hv
      smul_mem' := by
        intro r u hu
        change (T (r • u),C (r • u)) ∈ W
        rw [map_smul, map_smul, ← mulReal]
        exact W.smul_mem _ hu }
  have hv : IsClosed (V : Set H) := hcl.preimage (T.continuous.prodMk C.continuous)
  have hinv : ∀ u ∈ V, T u ∈ V := by
    intro u hu
    have h := hw (T u,C u) hu
    rw [hU] at h
    change (T (T u), (C*T) u) ∈ W
    rw [← hc.eq]
    exact h
  rcases htr V hv hinv with hbot|htop
  · have h : x ∈ V := hm
    rw [hbot, Submodule.mem_bot] at h
    exact (hx h).elim
  · apply sInf_le
    refine ⟨hcl,hw,fun u => ?_⟩
    change u ∈ V
    rw [htop]
    exact Submodule.mem_top

include hU in
private theorem preserves_CT {a : ℕ → ℝ} {k : ℕ → ℕ}
    (hlim : ∀ x, Tendsto (fun n : ℕ => a n • (T ^ k n) x) atTop (𝓝 ((C * T) x)))
    (W : Submodule ℂ (H × H)) (hcl : IsClosed (W : Set (H × H)))
    (hw : ∀ z ∈ W, U z ∈ W) (x y : H) (hxy : (x,y) ∈ W) :
    (C (T x), C (T y)) ∈ W := by
  have hpow : ∀ j : ℕ, ((T ^ j) x,(T ^ j) y) ∈ W := by
    intro j
    induction j with
    | zero => rw [pow_zero]; exact hxy
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← hU]
      exact hw _ ih
  refine hcl.mem_of_tendsto ((hlim x).prodMk_nhds (hlim y)) (Eventually.of_forall ?_)
  intro n
  have h := W.smul_mem (a n : ℂ) (hpow (k n))
  rw [mulReal] at h
  exact h

private theorem C_inj (hi : Function.Injective T) (hs : C*C = -(T*T)) :
    Function.Injective C := by
  intro x y h
  have h' : (C*C) x = (C*C) y := congrArg C h
  rw [hs, neg_apply, neg_apply, neg_inj] at h'
  exact hi (hi h')

include hU in
private theorem contains_generator {a : ℕ → ℝ} {k : ℕ → ℕ}
    (hi : Function.Injective T) (hc : Commute T C) (hs : C*C = -(T*T))
    (htr : ∀ V : Submodule ℝ H, IsClosed (V : Set H) →
      (∀ z ∈ V, T z ∈ V) → V = ⊥ ∨ V = ⊤)
    (hlim : ∀ x, Tendsto (fun n : ℕ => a n • (T ^ k n) x) atTop (𝓝 ((C * T) x)))
    (W : Submodule ℂ (H × H)) (hne : W ≠ ⊥) (hcl : IsClosed (W : Set (H × H)))
    (hw : ∀ z ∈ W, U z ∈ W) :
    generated T C U ≤ W ∨ generated T (-C) U ≤ W := by
  obtain ⟨⟨x,y⟩,hxy,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have htt := hw _ (hw _ hxy)
  rw [hU,hU] at htt
  have hiCT := W.smul_mem Complex.I (preserves_CT T C U hU hlim W hcl hw x y hxy)
  rw [mulI] at hiCT
  have hty : T (C y) = C (T y) := congrArg (fun A : H →L[ℝ] H => A y) hc.eq
  have hcy : C (C y) = -T (T y) := congrArg (fun A : H →L[ℝ] H => A y) hs
  by_cases hp : T x - C y = 0
  · have hn : T x + C y ≠ 0 := by
      intro hn
      have hx : T x = 0 := by
        rw [← sub_eq_zero.mp hp, ← two_smul ℝ] at hn
        exact (smul_eq_zero.mp hn).resolve_left (by norm_num)
      have hy := (sub_eq_zero.mp hp).symm.trans hx
      exact hne (Prod.ext (hi (hx.trans (map_zero T).symm))
        (C_inj T C hi hs (hy.trans (map_zero C).symm)))
    right
    apply absorbs T (-C) U hU hc.neg_right htr W hcl hw _ hn
    rw [map_add, hty, neg_apply, map_add, hcy, neg_add_rev, neg_neg, ← sub_eq_add_neg]
    have h := W.sub_mem htt hiCT
    change (T (T x) - -C (T y), T (T y) - C (T x)) ∈ W at h
    rw [sub_neg_eq_add] at h
    exact h
  · left
    apply absorbs T C U hU hc htr W hcl hw _ hp
    rw [map_sub, hty, map_sub, hcy, sub_neg_eq_add, add_comm (C (T x)), sub_eq_add_neg]
    exact W.add_mem htt hiCT

include hU in
private theorem not_opposite [Nontrivial H]
    (hi : Function.Injective T) (hc : Commute T C) (hs : C*C = -(T*T)) :
    ¬ generated T (-C) U ≤ generated T C U := by
  let W : Submodule ℂ (H × H) :=
    { carrier := {z | C z.1 = T z.2 ∧ C z.2 = -T z.1}
      zero_mem' := by simp
      add_mem' := by
        rintro ⟨x,y⟩ ⟨u,v⟩ ⟨hx,hy⟩ ⟨hu,hv⟩
        change C x = T y at hx
        change C y = -T x at hy
        change C u = T v at hu
        change C v = -T u at hv
        change C (x+u) = T (y+v) ∧ C (y+v) = -T (x+u)
        simp [hx,hy,hu,hv,add_comm]
      smul_mem' := by
        rintro r ⟨x,y⟩ ⟨hx,hy⟩
        change C x = T y at hx
        change C y = -T x at hy
        change C (r.re • x - r.im • y) = T (r.im • x + r.re • y) ∧
          C (r.im • x + r.re • y) = -T (r.re • x - r.im • y)
        simp only [map_add, map_sub, map_smul, hx, hy, smul_neg]
        constructor <;> abel }
  have hcomm (x : H) : C (T x) = T (C x) :=
    congrArg (fun A : H →L[ℝ] H => A x) hc.eq.symm
  have hsquare (x : H) : C (C x) = -T (T x) :=
    congrArg (fun A : H →L[ℝ] H => A x) hs
  have hg : generated T C U ≤ W := by
    apply sInf_le
    refine ⟨?_,?_,fun x => ⟨hcomm x, hsquare x⟩⟩
    · exact (isClosed_eq (C.continuous.comp continuous_fst)
          (T.continuous.comp continuous_snd)).inter
        (isClosed_eq (C.continuous.comp continuous_snd)
          (T.continuous.comp continuous_fst).neg)
    · rintro ⟨x,y⟩ ⟨hx,hy⟩
      change C x = T y at hx
      change C y = -T x at hy
      rw [hU]
      change C (T x) = T (T y) ∧ C (T y) = -T (T x)
      simp only [hcomm, hx, hy, map_neg, and_self]
  intro hle
  obtain ⟨x,hx⟩ := exists_ne (0 : H)
  have h : C (T x) = T ((-C) x) :=
    (hg (hle ((generated_mem T (-C) U).2.2 x))).1
  rw [hcomm, neg_apply, map_neg] at h
  have hzero : T (C x) = 0 := by
    have hz : (2:ℝ) • T (C x) = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  exact hx (C_inj T C hi hs ((hi (hzero.trans (map_zero T).symm)).trans (map_zero C).symm))

end

/-- For operators satisfying the tower conclusions there are exactly two
minimal nonzero closed invariant subspaces on the complexification.
This makes no assertion on minimality for arbitrary real operators. -/
theorem exactly_two_minimal {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Nontrivial H] {T C : H →L[ℝ] H} {a : ℕ → ℝ} {k : ℕ → ℕ}
    (hi : Function.Injective T) (hc : Commute T C) (hs : C*C = -(T*T))
    (htr : ∀ V : Submodule ℝ H, IsClosed (V : Set H) →
      (∀ z ∈ V, T z ∈ V) → V = ⊥ ∨ V = ⊤)
    (hlim : ∀ x, Tendsto (fun n : ℕ => a n • (T ^ k n) x) atTop (𝓝 ((C * T) x))) :
    letI := pairModule H
    letI := pairContinuous H
    ∀ U : H × H →L[ℂ] H × H, (∀ x y, U (x,y) = (T x,T y)) →
      ∃ P N : Submodule ℂ (H × H), P ≠ N ∧
        ∀ W, MinimalInvariant U W ↔ W = P ∨ W = N := by
  let _ := pairModule H
  let _ := pairContinuous H
  intro U hU
  have hnp := not_opposite T C U hU hi hc hs
  have hpn := not_opposite T (-C) U hU hi hc.neg_right (by rw [neg_mul_neg, hs])
  rw [neg_neg] at hpn
  have hp := generated_mem T C U
  have hn := generated_mem T (-C) U
  have hp0 := generated_nonzero T C U hi
  have hn0 := generated_nonzero T (-C) U hi
  have hgen := contains_generator T C U hU hi hc hs htr hlim
  refine ⟨generated T C U, generated T (-C) U, fun h => hpn h.le, fun W => ?_⟩
  constructor
  · rintro ⟨hne,hcl,hw,hmin⟩
    rcases hgen W hne hcl hw with h|h
    · exact Or.inl (hmin _ hp0 hp.1 hp.2.1 h).symm
    · exact Or.inr (hmin _ hn0 hn.1 hn.2.1 h).symm
  · rintro (rfl|rfl)
    · refine ⟨hp0,hp.1,hp.2.1,fun V hv hcl hw hle => ?_⟩
      rcases hgen V hv hcl hw with h|h
      · exact le_antisymm hle h
      · exact (hnp (h.trans hle)).elim
    · refine ⟨hn0,hn.1,hn.2.1,fun V hv hcl hw hle => ?_⟩
      rcases hgen V hv hcl hw with h|h
      · exact (hpn (h.trans hle)).elim
      · exact le_antisymm hle h

end Badea
