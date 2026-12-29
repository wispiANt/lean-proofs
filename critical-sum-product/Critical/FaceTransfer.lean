module
public import Critical.FreeLabels
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree Critical.Cert CrossMany
namespace Critical.Face
variable {s r t k d : ℕ} {e : Fin s ↪ Fin r} {p : Fin r → ℝ} {a : ℕ → Fin r → ℝ}
    {P : Data r} {X : ℕ → Data r}

theorem phase_depth (hp : Parameters p) (b : Phase p t d) : t ≤ d := by
  obtain ⟨F,g,w⟩ := Mn_realized hp t d
  have v := (G_pos p).trans_le (G_le_M hp t)
  rw [← phase_value hp b,← w] at v
  have f (i) : (F i).Nonempty := by
    by_contra! z
    have l := v.trans_le (prod_coord (x := fun j => μ (p j) (F j))
      (fun j => (mass_mem (hp.valid j) _).1) (fun j => (mass_mem (hp.valid j) _).2) i)
    simp [z,μ] at l
  choose A a using f
  exact (g A a).trans (card_finset_fin_le _)

theorem eventual_projection (h : Support e p) (ht : t ≤ d) :
    ∀ᶠ q in 𝓝 p, Parameters q → ∀ D ∈ Winners q t d, 0 < weight q D →
      (D ∘ e) ∈ Winners (p ∘ e) t d := by
  obtain ⟨F,b,w⟩ := canonical_opt h.rows ht
  have a : weight p (extend e F) = Mn (p ∘ e) t d := by
    rw [extension_value,poly,prod_eq_one (fun i hi => by rw [h.off i hi,one_pow]),mul_one]
    exact w
  have l (D : Fin r → Family d) : ∀ᶠ q in 𝓝 p, weight q (extend e F) ≤ weight (q ∘ e) (D ∘ e) →
      Mn (p ∘ e) t d ≤ weight (p ∘ e) (D ∘ e) := by
    by_cases g : Mn (p ∘ e) t d ≤ weight (p ∘ e) (D ∘ e)
    · exact Eventually.of_forall fun _ _ => g
    have u : Continuous (fun q : Fin r → ℝ => weight (q ∘ e) (D ∘ e)) := by
      unfold weight μ; simp only [Function.comp_apply]; fun_prop
    exact ((u.tendsto p).eventually_lt ((weights_cont (extend e F)).tendsto p)
      ((lt_of_not_ge g).trans_eq a.symm)).mono fun _ y v => (y.not_ge v).elim
  filter_upwards [eventually_all.mpr l] with q u hq D y z
  have f := projects hq ht y.1 z e
  refine ⟨f,le_antisymm (weight_le h.rows ht _ ((union_iff ht _).mp f.1)) (u D ?_)⟩
  refine (weight_le hq ht _ (extension_valid h ht b)).trans (y.2.ge.trans ?_)
  unfold weight
  rw [split_prod e]
  exact mul_le_of_le_one_right (prod_nonneg fun j _ => (mass_mem (hq.omit (e j)) _).1)
    (prod_le_one₀ (fun j _ => (mass_mem (hq.omit j) _).1) (fun j _ => (mass_mem (hq.omit j) _).2))

theorem face_polynomial (h : Support e p) (hs : 3 ≤ s) (b : Phase (p ∘ e) t d) :
    ∀ᶠ q in 𝓝 p, Parameters q → Phase q t d ∧
      IsGreatest ((fun F => poly e F q) '' Winners (p ∘ e) t d) (M q t) := by
  have ht := phase_depth h.rows b
  filter_upwards [persistence h hs b,eventual_projection h ht] with q v y hq
  have u := v hq
  have g := phase_value hq u
  obtain ⟨D,f,m⟩ := canonical_opt hq ht
  have a : weight q D = M q t := m.trans g
  have z := (G_pos q).trans_le ((G_le_M hq t).trans a.ge)
  have w := y hq D ⟨f,m⟩ z
  have l (F) (hF : F ∈ Winners (p ∘ e) t d) : poly e F q ≤ M q t := by
    rw [← extension_value]
    exact (weight_le hq ht _ (extension_valid h ht hF.1)).trans g.le
  refine ⟨u,⟨_,w,le_antisymm (l _ w) ?_⟩,?_⟩
  · have j : 0 < weight (p ∘ e) (D ∘ e) := by
      rw [w.2,phase_value h.rows b]; exact (G_pos _).trans_le (G_le_M h.rows _)
    have o (i) : ∅ ∈ D i := by
      have n : (D i).Nonempty := by
        by_contra! c
        have r' := z.trans_le (coord hq D i)
        simp [c,μ] at r'
      obtain ⟨A,r'⟩ := n
      exact f.2.1 i A r' _ (empty_subset _)
    change M q t ≤ poly e (D ∘ e) q
    rw [← extension_value,← a]
    exact prod_le_prod₀ (fun i _ => (mass_mem (hq.omit i) _).1)
      (fun i _ => mass_mono (hq.omit i) (forced h ht f w j o i))
  rintro _ ⟨F,hF,rfl⟩
  exact l _ hF
end Critical.Face
