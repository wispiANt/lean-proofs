module

public import EvenHulls.CloneGap
public import EvenHulls.Normalize

@[expose] public section
noncomputable section
namespace EvenHulls
open Finset Real
variable {m n a b c : ℕ} {ι : Type*}

private lemma three_sum (hab : a < b) (hbc : b < c) (g : ℕ → ℝ)
    (hg : ∀ i, i ≠ a → i ≠ b → i ≠ c → g i = 0) :
    (∑ i ∈ range n, g i) = (if a < n then g a else 0) +
    (if b < n then g b else 0) + (if c < n then g c else 0) := by
  have h : ∀ i, g i = (if i = a then g a else 0) +
      (if i = b then g b else 0) + (if i = c then g c else 0) := by
    intro i
    split_ifs <;> first | omega | exact (hg i (by omega) (by omega) (by omega)).trans (by ring) | (subst_vars; ring)
  calc
    _ = ∑ i ∈ range n, ((if i = a then g a else 0) +
      (if i = b then g b else 0) + (if i = c then g c else 0)) := sum_congr rfl (fun i _ => h i)
    _ = _ := by simp [sum_add_distrib]

private theorem triple_eval (hab : a < b) (hbc : b < c) (hc : c < n)
    (B : Point → ℝ) (hB : B 0 = 0) (u : ℕ → Point) (x y z : Point)
    (ha' : u a = x-y) (hb' : u b = y-z) (hc' : u c = z-x)
    (hzero : ∀ i, i ≠ a → i ≠ b → i ≠ c → u i = 0) :
    gapObjective n B u = det (x-y) (y-z)/2 + B (x-y) + B (y-z) + B (z-x) := by
  have hb := hbc.trans hc
  have ha := hab.trans hb
  have h : ∀ i, ∑ j ∈ range i, det (u j) (u i) =
      (if a < i then det (u a) (u i) else 0) + (if b < i then det (u b) (u i) else 0) +
      (if c < i then det (u c) (u i) else 0) :=
    fun i => three_sum hab hbc _ (fun j h₁ h₂ h₃ => by simp [hzero j h₁ h₂ h₃, det])
  unfold gapObjective gapCross
  rw [three_sum hab hbc (fun i => B (u i)) (fun i h₁ h₂ h₃ => by rw [hzero i h₁ h₂ h₃,hB]),
    three_sum hab hbc (fun i => ∑ j ∈ range i, det (u j) (u i))
      (fun i h₁ h₂ h₃ => by simp [hzero i h₁ h₂ h₃,det])]
  simp only [ite_eq_left ha, ite_eq_left hb, ite_eq_left hc, h]
  simp [ha', hb', hc', hab, hbc, hab.trans hbc, not_lt.mpr hab.le,
    not_lt.mpr hbc.le, not_lt.mpr (hab.trans hbc).le, det]
  ring

theorem gap_triple (hm : 4 ≤ m) {B : Point → ℝ} (hB : B 0 = 0)
    {a b : ι → ℕ} {v : ι → Point} {T : Finset ι} {d : ι → ℕ}
    (hab : ∀ i, a i ≤ b i ∧ b i < n)
    (hv : ∀ i, v i ∈ grid m 0 0)
    (ht : ∀ i ∈ T, a i < b i ∧ 0 < d i)
    {i j k : ι} (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T)
    (h₁ : a i = a j) (h₂ : b i = a k) (h₃ : b j = b k)
    (he : ∀ x ∈ T, x = i ∨ x = j ∨ x = k) :
    ∃ p q r : ℕ, 0 < p ∧ 0 < q ∧ 0 < r ∧ p+q+r = ∑ l ∈ T, d l ∧
    ∃ u ∈ grid m 0 0, ∃ w ∈ grid m 0 0, ∃ t ∈ grid m 0 0,
      let x := (p : ℝ) • u
      let y := (q : ℝ) • w
      let z := (r : ℝ) • t
      gapObjective n B (gapTotal T d (fun i => gapAtom (a i) (b i) (v i))) =
        det (x-y) (y-z)/2 + B (x-y) + B (y-z) + B (z-x) := by
  classical
  have hA := (ht i hi).1
  have hC := (ht k hk).1
  have hD : b i < b j := by omega
  have hij : i ≠ j := fun h => hD.ne (congrArg b h)
  have hik : i ≠ k := fun h => hA.ne ((congrArg a h).trans h₂.symm)
  have hjk : j ≠ k := fun h => hA.ne (h₁.trans ((congrArg a h).trans h₂.symm))
  have hT : T = {j,i,k} := by
    ext l
    simp only [mem_insert,mem_singleton]
    constructor
    · intro h; rcases he l h with rfl|rfl|rfl <;> simp
    · rintro (rfl|rfl|rfl) <;> assumption
  have hn (l : ι) : -v l ∈ grid m 0 0 := by
    obtain ⟨u, hu, h⟩ := hv l
    rw [← h, ← grid_shift hm 0 0 m]
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    exact ⟨u,hu,by simp only [zero_add, add_zero, mul_div_cancel₀ _ hm', add_comm π, unit_pi]⟩
  refine ⟨d j,d i,d k,(ht j hj).2,(ht i hi).2,(ht k hk).2,?_,v j,hv j,-v i,hn i,-v k,hn k,?_⟩
  · simp [hT,hij.symm,hjk,hik,add_assoc]
  dsimp only
  apply triple_eval hA hD (hab j).2 B hB
  · simp [gapTotal,hT,hij.symm,hjk,hik,gapAtom,← h₁,← h₂,← h₃,hA.ne,(hA.trans hD).ne,
      sub_eq_add_neg]
  · simp [gapTotal,hT,hij.symm,hjk,hik,gapAtom,← h₁,← h₂,← h₃,hA.ne',hD.ne,
      sub_eq_add_neg]
  · simp [gapTotal,hT,hij.symm,hjk,hik,gapAtom,← h₁,← h₂,← h₃,hD.ne',(hA.trans hD).ne',
      sub_eq_add_neg,add_comm]
  · intro l h₁' h₂' h₃'
    simp [gapTotal,hT,hij.symm,hjk,hik,gapAtom,← h₁,← h₂,← h₃,h₁',h₂',h₃']

end EvenHulls
