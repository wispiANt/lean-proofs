module

public import Strong.Moment
public import Mathlib.Data.Fintype.Pi

@[expose] public section

open EF Finset
noncomputable section
namespace Tokushige
variable {n t : ℕ} {p : ℝ}

def upward (A : Family n) : Family n :=
  univ.filter fun X => ∃ Y ∈ A, Y ⊆ X

theorem upward_up (A : Family n) : Up (upward A) := by
  intro X Y hx h
  obtain ⟨Z,hz,s⟩ := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _,Z,hz,s.trans h⟩

theorem upward_sub (A : Family n) : A ⊆ upward A :=
  fun X h => mem_filter.mpr ⟨mem_univ _,X,h,Subset.rfl⟩

theorem upward_cross {F : Fin 3 → Family n} (hf : Cross t F) :
    Cross t (fun i => upward (F i)) := by
  intro X hx
  choose Y hy hs using fun i => (mem_filter.mp (hx i)).2
  refine (hf Y hy).trans (card_le_card ?_)
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,fun i => hs i ((mem_filter.mp hz).2 i)⟩

def Good (t : ℕ) (p δ : ℝ) (n : ℕ) :=
  ∀ F : Fin 3 → Family n, Cross t F → (p^t)^3 - δ < ∏ i, μ p (F i) → Inside t p F

theorem gap (ht : 4 ≤ t) (hp : 0 < p) (hu : p ≤ p₀ t) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n ≤ N, t ≤ n → Good t p δ n := by
  classical
  have one (k : ℕ) : ∃ d : ℝ, 0 < d ∧ (t ≤ k → Good t p d k) := by
    let f := fun F : Fin 3 → Family k => (p^t)^3 - ∏ i, μ p (F i)
    let g := fun F => if 0 < f F then f F else 1
    have pos (F) : 0 < g F := by unfold g; split <;> first | assumption | norm_num
    obtain ⟨G,_,hG⟩ := exists_min_image univ g univ_nonempty
    refine ⟨g G,pos G,?_⟩
    intro hn F hf h
    apply exact_case ht hn hp hu hf
    by_contra! lt
    have e := hG F (mem_univ _)
    have eq : g F = f F := if_pos (sub_pos.mpr lt)
    rw [eq] at e
    unfold f at e
    linarith
  choose d hd hg using one
  obtain ⟨k,_,hk⟩ := exists_min_image (range (N+1)) d ⟨0,by simp⟩
  refine ⟨d k,hd k,?_⟩
  intro m hm hn F hf h
  exact hg m hn F hf ((sub_le_sub_left (hk m (mem_range.mpr (by omega))) _).trans_lt h)

theorem triple : Triple := by
  intro t ht p hp hu
  have hh := hu.trans (half ht)
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (cutoff p t ^ 2 * (p*(1-p))))
  obtain ⟨d,hd,base⟩ := gap ht hp hu (N+t)
  let δ := min d (min ((p^t)^3/2) ((p^t)^2 * (p^(t+3)/4)))
  have δ₁ : δ ≤ d := min_le_left _ _
  have δ₂ : δ ≤ (p^t)^3/2 := (min_le_right _ _).trans (min_le_left _ _)
  have δ₃ : δ ≤ (p^t)^2 * (p^(t+3)/4) := (min_le_right _ _).trans (min_le_right _ _)
  have step (n : ℕ) (hn : t ≤ n) (F : Fin 3 → Family n) (up : ∀ i, Up (F i))
      (hf : Cross t F) (h : (p^t)^3 - δ < ∏ i, μ p (F i)) : Inside t p F := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases e : n+1 ≤ N+t
      · exact base _ e hn F hf ((sub_le_sub_left δ₁ _).trans_lt h)
      have big : (p^t)^3/2 < ∏ i, μ p (F i) := by linarith only [δ₂,h]
      obtain ⟨x,hx⟩ := small_exists hp hh up big
        (hN.trans_le (by exact_mod_cast (show N ≤ n+1 by omega)))
      obtain ⟨j,hj⟩ := improve ht hp hh x up (lt_trans (by positivity) big) hx
      have cross := cross_rows x hf j
      have near := h.trans_le hj
      exact restore ht hp hu x up hf hx j ((sub_le_sub_left δ₃ _).trans_lt near)
        (ih (by omega) _ (up_rows x up j) cross near)
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro n hn F hf h
  have he := prod_le_prod₀ (s := univ) (fun i _ => mass_nn hp hh (F i))
    (fun i _ => mono_mass hp hh (upward_sub (F i)))
  obtain ⟨C,a,ha,hs⟩ := step n hn _ (fun i => upward_up (F i)) (upward_cross hf) (h.trans_le he)
  have sub (i) := (upward_sub (F i)).trans (hs i)
  rcases ha with ⟨rfl,hc⟩|⟨rfl,hc,e⟩
  · exact .inl ⟨C,hc,sub⟩
  exact .inr ⟨e,C,hc,sub⟩

theorem stability : Stability := by
  intro t ht p hp hu
  obtain ⟨δ,hd,h⟩ := triple t ht p hp hu
  refine ⟨min (p^t) (δ/3),by positivity,?_⟩
  intro n hn A hf hA
  have hh := hu.trans (half ht)
  have e : (p^t)^3 - δ < (μ p A)^3 := by
    have m := mass_nn hp hh A
    have M := mass_le hp hh A
    have a : 0 ≤ p^t := by positivity
    have b : p^t ≤ 1 := pow_le_one₀ hp.le (by linarith)
    rcases le_total (p^t) (μ p A) with l|l
    · exact (sub_lt_self _ hd).trans_le (pow_le_pow_left₀ a l 3)
    have u : (p^t)^2+p^t*μ p A+(μ p A)^2 ≤ 3 := by nlinarith
    have v := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr l)
    linarith only [v,hA,min_le_right (p^t) (δ/3)]
  rcases h n hn _ hf (by simpa using e) with ⟨C,hc,hs⟩|⟨ep,C,hc,hs⟩
  · exact .inl ⟨C,hc,hs 0⟩
  exact .inr ⟨ep,C,hc,hs 0⟩

theorem strict : Strict := by
  intro t ht p hp hu
  obtain ⟨ε,he,h⟩ := stability t ht p hp hu.le
  exact ⟨ε,he,fun n hn A hf hA => (h n hn A hf hA).resolve_right fun e => hu.ne e.1⟩
end Tokushige
