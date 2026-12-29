module
public import Critical.Blocks
public import Critical.RankTheorem
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany Filter Topology
namespace Critical
variable {r n t : ℕ} {p : Fin r → ℝ}

/-- One-coordinate case of the companion package's cylinder construction. -/
def free (D : Family n) : Family (n+1) :=
  univ.filter fun X => (univ.filter fun i : Fin n => i.castSucc ∈ X) ∈ D

theorem free_mass (p : ℝ) (D : Family n) : μ p (free D) = μ p D := by
  have a : absent (free D) = D := by ext; simp [free]
  have b : present (free D) = D := by ext; simp [free,withLast,Fin.castSucc_ne_last]
  rw [mass_sections,a,b]
  ring

theorem free_cross {U : Fin r → Family n} (h : Cross t U) :
    Cross t (fun i => free (U i)) := by
  intro X hx
  let Y := fun i => univ.filter fun j : Fin n => j.castSucc ∈ X i
  have hy := h Y fun i => (mem_filter.mp (hx i)).2
  let S := univ.filter fun j => ∀ i, j ∈ Y i
  have sub : liftSet S ⊆ univ.filter (fun j => ∀ i, j ∈ X i) := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hj
    exact mem_filter.mpr ⟨mem_univ _,fun i => (mem_filter.mp ((mem_filter.mp hk).2 i)).2⟩
  exact hy.trans ((card_map Fin.castSuccEmb (s := S)).symm.le.trans (card_le_card sub))

theorem extend_cross {U : Fin r → Family n} (h : Cross t U) (p : Fin r → ℝ)
    {m : ℕ} (hm : n ≤ m) :
    ∃ V : Fin r → Family m, Cross t V ∧ ∀ i, μ (p i) (V i) = μ (p i) (U i) := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨U,h,fun i => rfl⟩
  | succ m _ ih =>
    obtain ⟨V,hv,e⟩ := ih
    exact ⟨_,free_cross hv,fun i => (free_mass _ _).trans (e i)⟩

theorem score_mem (hp : Parameters p) (U : Fin r → Family n) : score p U ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨prod_nonneg (fun i _ => (mass_mem (hp.valid i) _).1),
   prod_le_one₀ (fun i _ => (mass_mem (hp.valid i) _).1) (fun i _ => (mass_mem (hp.valid i) _).2)⟩

theorem score_le_Mn (hp : Parameters p) {U : Fin r → Family n} (h : Cross t U) :
    score p U ≤ Mn p t n := by
  apply le_csSup _ (show score p U ∈ {x | ∃ F : Fin r → Family n, Cross t F ∧ score p F = x}
    from ⟨U,h,rfl⟩)
  exact ⟨1,by rintro _ ⟨V,_,rfl⟩; exact (score_mem hp V).2⟩

theorem Mn_realized (hp : Parameters p) (t n : ℕ) :
    ∃ U : Fin r → Family n, Cross t U ∧ score p U = Mn p t n := by
  classical
  let S := univ.filter (Cross (n := n) (r := r) t)
  let i : Fin r := ⟨0,by have := hp.rows; omega⟩
  have ne : S.Nonempty :=
    ⟨fun _ => ∅,mem_filter.mpr ⟨mem_univ _,fun X h => (notMem_empty _ (h i)).elim⟩⟩
  obtain ⟨U,hU,he⟩ := exists_max_image S (score p) ne
  have h := (mem_filter.mp hU).2
  refine ⟨U,h,le_antisymm (score_le_Mn hp h) (csSup_le ⟨_,U,h,rfl⟩ ?_)⟩
  rintro _ ⟨V,hv,rfl⟩
  exact he V (mem_filter.mpr ⟨mem_univ _,hv⟩)

theorem Mn_mono (hp : Parameters p) (t : ℕ) : Monotone (Mn p t) := by
  intro n m h
  obtain ⟨U,hu,e⟩ := Mn_realized hp t n
  obtain ⟨V,hv,he⟩ := extend_cross hu p h
  have g := score_le_Mn hp hv
  rw [← e]
  simpa only [score,he] using g

theorem Mn_le_one (hp : Parameters p) (t n : ℕ) : Mn p t n ≤ 1 := by
  obtain ⟨U,_,e⟩ := Mn_realized hp t n
  exact e ▸ (score_mem hp U).2

theorem Mn_le_M (hp : Parameters p) (t n : ℕ) : Mn p t n ≤ M p t :=
  ((Mn_mono hp t) (Nat.le_add_right n t)).trans
    (le_ciSup (f := fun m => Mn p t (m+t))
      ⟨1,by rintro _ ⟨m,rfl⟩; exact Mn_le_one hp _ _⟩ n)

theorem Mn_limit (hp : Parameters p) (t : ℕ) : Tendsto (Mn p t) atTop (𝓝 (M p t)) := by
  have b : BddAbove (Set.range (Mn p t)) := ⟨1,by rintro _ ⟨m,rfl⟩; exact Mn_le_one hp _ _⟩
  have e : (⨆ n, Mn p t n) = M p t :=
    le_antisymm (ciSup_le (Mn_le_M hp t)) (ciSup_le fun m => le_ciSup b (m+t))
  rw [← e]
  exact tendsto_atTop_ciSup (Mn_mono hp t) b

theorem gaussian_le_M (hp : Parameters p) (t : ℕ) {c : Fin r → ℝ} (hc : ∑ i, c i = 0) :
    gaussian p c ≤ M p t := by
  obtain ⟨a,ha⟩ := rounded_exists hp hc t
  obtain ⟨h,l⟩ := rounded_limit hp ha
  exact le_of_tendsto l (h.mono fun n hn => (score_le_Mn hp hn).trans (Mn_le_M hp t n))

theorem G_le_M (hp : Parameters p) (t : ℕ) : G p ≤ M p t := by
  unfold G
  refine csSup_le ⟨_,fun _ => 0,by simp,rfl⟩ ?_
  rintro _ ⟨c,hc,rfl⟩
  exact gaussian_le_M hp t hc

end Critical
