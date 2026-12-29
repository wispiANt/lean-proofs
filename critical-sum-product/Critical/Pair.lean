module
public import Critical.Half
public import Critical.Unshifted
public import Critical.Large
public import Critical.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree CrossMany
namespace Critical.Pair
variable {r k n t : ℕ} {ε η δ : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

open Critical.One

theorem equal_sigma (hp : Parameters p) (s : ∀ i j, σ (p i) = σ (p j)) :
    G p = (1/2:ℝ)^r := by
  obtain ⟨c,hc,gc,u,_⟩ := (large p hp le_rfl).2.2.2.2
  have e (i j) : c i = c j := by
    let f := Equiv.swap i j
    have a : gaussian p (c ∘ f) = gaussian p c :=
      Fintype.prod_equiv f _ _ fun x => by rw [Function.comp_apply,normalMass,normalMass,s x (f x)]
    simpa [f] using (congrFun (u (c ∘ f) ((Equiv.sum_comp f c).trans hc) (a.trans gc)) i).symm
  have m (i) : c i = 0 := by
    have a : ∑ _j : Fin r, c i = 0 := (sum_congr rfl (fun j _ => e i j)).trans hc
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
    exact (mul_eq_zero.mp a).resolve_left (by have := hp.rows; positivity)
  rw [← gc]
  simp [gaussian,m,normalMass,Phi_half]

variable {a : Fin 2 → ℝ} {D : Fin 2 → Family n}

theorem bias (hp : Parameters a) : 1-a 1 = a 0 := by
  have e := hp.critical
  rw [Fin.sum_univ_two] at e
  linarith

theorem partner_sub (h : Cross 1 (fun i => dual (D i))) : D 1 ⊆ partner (D 0) := by
  intro X hx
  rw [partner,mem_dual,mem_compl]
  intro b
  let Y : Fin 2 → PointSet n := fun i => if i = 0 then X else Xᶜ
  have y := h Y (by rw [Fin.forall_fin_two]; simp [Y,b,hx])
  have e : (univ.filter fun x => ∀ i, x ∈ Y i) = ∅ := by
    ext x; simp [Fin.forall_fin_two,Y]
  rw [e,card_empty] at y; omega

theorem partition (hp : Parameters a) (h : Cross 1 (fun i => dual (D i))) :
    μ (1-a 0) (D 0) + μ (1-a 1) (D 1) ≤ 1 := by
  have e := mass_mono (hp.omit 1) (partner_sub h)
  rw [partner_mass,bias hp] at e
  rw [bias hp]
  linarith

theorem equality (hp : Parameters a) (h : Cross 1 (fun i => dual (D i))) :
    μ (1-a 0) (D 0) * μ (1-a 1) (D 1) = 1/4 ↔
      μ (1-a 0) (D 0) = 1/2 ∧ D 1 = partner (D 0) := by
  constructor
  · intro u
    have z := partition hp h
    have l := (mass_mem (hp.omit 0) (D 0)).1
    have m : μ (1-a 0) (D 0) = 1/2 := by
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      nlinarith [mul_le_mul_of_nonneg_left z l]
    refine ⟨m,?_⟩
    by_contra e
    have b := mass_strict (hp.omit 1) (ssubset_of_subset_of_ne (partner_sub h) e)
    rw [partner_mass,bias hp,m] at b
    rw [m,bias hp] at u
    linarith
  rintro ⟨m,b⟩
  rw [b,partner_mass,bias hp,m]
  norm_num

theorem quarter (hp : Parameters a) (ht : 1 ≤ t) : M a t = 1/4 := by
  have b : σ (a 0) = σ (a 1) := by rw [← bias hp,sigma_compl]
  have e : G a = 1/4 := by
    rw [equal_sigma hp (by simp [Fin.forall_fin_two,b])]
    norm_num
  refine le_antisymm ((M_anti hp ht).trans ?_) (e.ge.trans (G_le_M hp t))
  apply le_of_tendsto (Mn_limit hp 1)
  filter_upwards with n
  obtain ⟨F,h,u⟩ := Mn_realized hp 1 n
  let U := fun i => dual (F i)
  have l := partition (D:=U) hp (by simpa [U] using h)
  have m := (mass_mem (hp.omit 0) (U 0)).1
  rw [← u,score,Fin.prod_univ_two,← mass_dual (a 0),← mass_dual (a 1)]
  change μ (1-a 0) (U 0) * μ (1-a 1) (U 1) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left l m,sq_nonneg (μ (1-a 0) (U 0)-1/2)]

theorem attainment (hp : Parameters a) (hn : 1 ≤ n) :
    (Cross 1 (fun i => dual (D i)) ∧ productMass a D = M a 1) ↔
    (∀ i, Downward (D i)) ∧ D 1 = partner (D 0) ∧
      ∀ i, μ (1-a i) (D i) = 1/2 := by
  rw [quarter hp le_rfl]
  constructor
  · rintro ⟨h,e⟩
    have m : productMass a D = Mn a 1 n := by
      have v := score_le_Mn hp h
      unfold score at v
      simp only [← mass_dual (a _),dual_dual] at v
      exact le_antisymm v ((Mn_le_M hp 1 n).trans ((quarter hp le_rfl).trans e.symm).le)
    have b := positive_max_down hp hn h m (by rw [e]; norm_num)
    rw [productMass,Fin.prod_univ_two] at e
    obtain ⟨u,l⟩ := (equality hp h).mp e
    refine ⟨b,l,?_⟩
    rw [Fin.forall_fin_two]
    exact ⟨u,by rw [u] at e; linarith⟩
  rintro ⟨b,e,z⟩
  have f : D = paired 0 1 (D 0) := by
    funext i
    have u : ∀ j : Fin 2, D j = paired 0 1 (D 0) j := by
      rw [Fin.forall_fin_two]
      simp [paired,e]
    exact u i
  refine ⟨?_,by rw [productMass,Fin.prod_univ_two,z,z]; norm_num⟩
  rw [f]
  exact paired_cross (by decide) (b 0)
end Critical.Pair
