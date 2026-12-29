module
public import Critical.Stability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree CrossMany
namespace Critical.Tree
variable {r k n t : ℕ} {ε η δ : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

open Critical.Cert

def added (p : Fin r → ℝ) (D : Fin r → Family n) :=
  ∑ i, (μ (1-p i) (down (D i)) - μ (1-p i) (D i))

def productMass (p : Fin r → ℝ) (D : Fin r → Family n) :=
  ∏ i, μ (1-p i) (D i)

variable {D E : Fin r → Family n}

theorem closure_bounds (hp : Parameters p) {m : ℝ} (hm : 0 ≤ m)
    (u : m ≤ productMass p D) (a : Reachable (fun i => down (D i)) E) :
    0 ≤ added p D ∧
    m^(r-1)*added p D ≤ productMass p E - productMass p D ∧
    productMass p E - productMass p D ≤ added p D := by
  have e (i) := mass_mono (hp.omit i) (down_contains (D i))
  have l (i) := (mass_mem (hp.omit i) (D i)).1
  have b (i) := u.trans (prod_coord l (fun j => (mass_mem (hp.omit j) _).2) i)
  unfold productMass
  simp_rw [reach_mass a]
  refine ⟨sum_nonneg fun i _ => sub_nonneg.mpr (e i),?_,
    prod_loss l e (fun i => (mass_mem (hp.omit i) _).2) univ⟩
  simpa only [added,card_univ,Fintype.card_fin] using prod_gain hm b e univ

theorem closure_cross (hn : t ≤ n) (h : Cross t (fun i => dual (D i)))
    (a : Reachable (fun i => down (D i)) E) :
    Cross t (fun i => dual (E i)) ∧ ∀ i, Downward (E i) := by
  have w := (cross_iff hn _).mp h
  simp only [dual_dual] at w
  have b := a.invariants w.downward (fun i => down_closed _) (1:ℝ)
  exact ⟨(cross_iff hn _).mpr (by simpa only [dual_dual] using b.1),b.2.1⟩

theorem positive_max_down (hp : Parameters p) (hn : t ≤ n)
    (h : Cross t (fun i => dual (D i))) (e : productMass p D = Mn p t n)
    (g : 0 < productMass p D) : ∀ i, Downward (D i) := by
  have u : Reachable (fun i => down (D i)) (fun i => down (D i)) := .refl
  have a := score_le_Mn hp (closure_cross hn h u).1
  unfold score at a
  simp only [← mass_dual (p _),dual_dual] at a
  have b := (closure_bounds hp g.le le_rfl u).2.1
  rw [← e] at a
  intro i
  suffices w : D i = down (D i) by rw [w]; exact down_closed _
  by_contra l
  have s : 0 < added p D := sum_pos' (fun j _ =>
    sub_nonneg.mpr (mass_mono (hp.omit j) (down_contains _)))
    ⟨i,mem_univ _,sub_pos.mpr (mass_strict (hp.omit i) (ssubset_of_subset_of_ne (down_contains _) l))⟩
  exact (sub_nonpos.mpr a).not_gt ((mul_pos (pow_pos g _) s).trans_le b)

theorem unshifted_iff (hp : Parameters p) {N : ℕ → ℕ}
    {U V : ∀ j, Fin r → Family (N j)} (hn : ∀ j, t ≤ N j)
    (h : ∀ j, Cross t (fun i => dual (U j i)))
    (a : ∀ j, Reachable (fun i => down (U j i)) (V j)) (s : ∀ j i, Right (V j i)) :
    let X := fun j => fromLevel p (indicator (V j))
    Tendsto (fun j => productMass p (U j)) atTop (𝓝 (M p t)) ↔
      Tendsto (fun j => added p (U j)) atTop (𝓝 0) ∧
      ∀ (f : ℕ → ℕ), Tendsto f atTop atTop → ∀ Q, Tendsto (X ∘ f) atTop (𝓝 Q) →
        Admissible p t Q ∧ root Q = M p t := by
  intro X
  have v (j) : Admissible p t (X j) := by
    have w := closure_cross (hn j) (h j) (a j)
    exact (of_canonical (t:=t) (D:=V j) ⟨w.1,w.2,s j⟩ p).admissible hp
  rw [← approaching_iff v]
  have e (j) : root (X j) = productMass p (V j) := canonical_root p _
  have y (j) : root (X j) ≤ M p t := (v j).le_M hp
  have l (j) : productMass p (U j) ≤ root (X j) := by
    rw [e,productMass,productMass]
    simp_rw [reach_mass (a j)]
    exact prod_le_prod₀ (fun i _ => (mass_mem (hp.omit i) _).1)
      fun i _ => mass_mono (hp.omit i) (down_contains _)
  have w := (G_pos p).trans_le (G_le_M hp t)
  constructor
  · intro b
    refine ⟨?_,tendsto_of_tendsto_of_tendsto_of_le_of_le b tendsto_const_nhds l y⟩
    let m := M p t/2
    have u : 0 < m := half_pos w
    have z := (tendsto_const_nhds (x:=M p t) |>.sub b).div_const (m^(r-1))
    rw [sub_self,zero_div] at z
    refine squeeze_zero' ?_ ?_ z
    · filter_upwards [b.eventually (lt_mem_nhds (half_lt_self w))] with j c
      exact (closure_bounds hp u.le c.le (a j)).1
    filter_upwards [b.eventually (lt_mem_nhds (half_lt_self w))] with j c
    rw [le_div_iff₀ (by positivity : 0 < m^(r-1)),mul_comm]
    exact (closure_bounds hp u.le c.le (a j)).2.1.trans (sub_le_sub ((e j).ge.trans (y j)) le_rfl)
  rintro ⟨b,c⟩
  have z := c.sub b
  rw [sub_zero] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le z c (fun j => ?_) l
  rw [e,sub_le_comm]
  exact (closure_bounds hp le_rfl (prod_nonneg fun i _ => (mass_mem (hp.omit i) _).1)
    (a j)).2.2
end Critical.Tree
