module

public import Strong.Challenge
public import EF

@[expose] public section

open EF EF.Weighted Finset
noncomputable section
namespace Tokushige
variable {n t : ℕ} {p : ℝ}

theorem half (ht : 4 ≤ t) : p₀ t ≤ 1/2 := by
  have h : (4:ℝ) ≤ t := by exact_mod_cast ht
  have e : (5:ℝ) ≤ Real.sqrt (4*t+9) := Real.le_sqrt_of_sq_le (by linarith)
  unfold p₀
  exact (div_le_iff₀ (by linarith)).2 (by linarith)

theorem transition (ht : 4 ≤ t) (hp : 0 < p) (hu : p ≤ p₀ t) :
    (t : ℝ) ≤ threshold p 3 ∧ ((t : ℝ) = threshold p 3 ↔ p = p₀ t) := by
  have hw := odds_ge_one hp (hu.trans (half ht))
  have hq : 0 < odds p := by linarith
  have H : threshold p 3 = (1/p)^2 + 1/p - 2 := by
    have e : 1/p = odds p + 1 := by unfold odds; field_simp; ring
    unfold threshold
    rw [e]
    norm_num
    field_simp
    ring
  have h : (4:ℝ) ≤ t := by exact_mod_cast ht
  have e : (5:ℝ) ≤ Real.sqrt (4*t+9) := Real.le_sqrt_of_sq_le (by linarith)
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 4*t+9 by positivity)
  have he : 1 / p₀ t = (Real.sqrt (4*t+9)-1)/2 := by
    unfold p₀
    field_simp [show Real.sqrt (4*t+9)-1 ≠ 0 by linarith]
  have he' : (1/p₀ t)^2 + 1/p₀ t - 2 = (t:ℝ) := by rw [he]; nlinarith
  rw [H]
  rcases hu.eq_or_lt with rfl|hlt
  · exact ⟨he'.ge,iff_of_true he'.symm rfl⟩
  have hh := one_div_lt_one_div_of_lt hp hlt
  have hpos : 0 < 1 / p₀ t := by rw [he]; linarith
  have hh' : (t:ℝ) < (1/p)^2 + 1/p - 2 := by nlinarith
  exact ⟨hh'.le,iff_of_false hh'.ne hlt.ne⟩

def Allowed (t : ℕ) (p : ℝ) (C : PointSet n) (a : ℕ) : Prop :=
  (a = 0 ∧ C.card = t) ∨ (a = 1 ∧ C.card = t+3 ∧ p = p₀ t)

def Inside (t : ℕ) (p : ℝ) (F : Fin 3 → Family n) : Prop :=
  ∃ C a, Allowed t p C a ∧ ∀ i, F i ⊆ omissions C a

theorem star_value (hn : t ≤ n) (hp : 0 < p) :
    p^n * single (odds p) 3 n t 0 = p^t := by
  have e : 1 + odds p = 1/p := by unfold odds; field_simp; ring
  simp [single,S,e]
  rw [← Nat.add_sub_of_le hn, pow_add]
  simp [hp.ne']

theorem model_mass (ht : 4 ≤ t) (hp : 0 < p) (hu : p ≤ p₀ t)
    {C : PointSet n} {a : ℕ} (ha : Allowed t p C a) :
    μ p (omissions C a) = p^t := by
  have hc := card_finset_fin_le C
  have hs : Shape 3 t a (omissions C a) :=
    ⟨C,by rcases ha with h|h <;> omega,rfl⟩
  rw [hs.measure hp]
  rcases ha with ⟨rfl,h⟩|⟨rfl,h,e⟩
  · exact star_value (by omega) hp
  have hn : t ≤ n := by omega
  have H := (optimizers 3 n t le_rfl (by omega) hn p hp
    (hu.trans (half ht))).2.2.2 (by omega)
  have E : peaks ((n-t)/3) (single (odds p) 3 n t) = {0,1} := (H.2.2.2.1 ((transition ht hp hu).2.mpr e)).2
  have h0 := mem_filter.mp (E.symm ▸ (show 0 ∈ ({0,1} : Finset ℕ) by simp) :
    0 ∈ peaks ((n-t)/3) (single (odds p) 3 n t))
  have h1 := mem_filter.mp (E.symm ▸ (show 1 ∈ ({0,1} : Finset ℕ) by simp) :
    1 ∈ peaks ((n-t)/3) (single (odds p) 3 n t))
  rw [h1.2, ← h0.2, star_value hn hp]

theorem peak_cases (ht : 4 ≤ t) (hn : t ≤ n) (hp : 0 < p) (hu : p ≤ p₀ t)
    {l : ℕ} (hl : l ∈ peaks (n-t) (score (odds p) 3 n t)) :
    l = n-t ∨ (3 ≤ n-t ∧ l = n-t-3 ∧ p = p₀ t) := by
  have hh := hu.trans (half ht)
  have hw := odds_ge_one hp hh
  have H := transition ht hp hu
  by_cases hd : 3 ≤ n-t
  · have h := (optimizers 3 n t le_rfl (by omega) hn p hp hh).2.2.2 hd
    unfold peaks at hl
    rcases H.1.eq_or_lt with he|he
    · rw [(h.2.2.2.1 he).1, mem_insert, mem_singleton] at hl
      exact hl.imp_right fun e => ⟨hd,e,H.2.mp he⟩
    rw [(h.2.2.1 he).1,mem_singleton] at hl
    exact .inl hl
  left
  rcases classify le_rfl (by omega : 1 ≤ t) hn hw hl with ⟨_,_,h⟩|⟨a,ha,e⟩
  · rw [show (n-t)/3 = 0 by omega,diff_zero le_rfl (by linarith)] at h
    exact False.elim ((sub_nonpos.mpr H.1).not_gt h)
  have := (peak_iff.mp ha).1
  omega

theorem exact_case (ht : 4 ≤ t) (hn : t ≤ n) (hp : 0 < p) (hu : p ≤ p₀ t)
    {F : Fin 3 → Family n} (hf : Cross t F) (hm : (p^t)^3 ≤ ∏ i, μ p (F i)) :
    Inside t p F := by
  let B := p^(n*3) * best (n-t) (score (odds p) 3 n t)
  have H := (biased_theorem 3 n t le_rfl (by omega) hn p hp (hu.trans (half ht))).1
  have eq (G : Fin 3 → Family n) (hg : Cross t G) (e : (∏ i, μ p (G i)) = B) :
      ∃ C a, Allowed t p C a ∧ ∀ i, G i = omissions C a := by
    obtain ⟨l,hl,he,C,hc,b,hb,hg'⟩ := (H G hg).2.mp e
    have hc' := peak_cases ht hn hp hu (l := l)
      (mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩)
    obtain ⟨D,hd,hh⟩ := hb.describe (by decide)
    have hzero : D = ∅ := card_eq_zero.mp (by rcases hc' with h|h <;> omega)
    refine ⟨C,(n-t-l)/3,?_,fun i => by rw [hg',hh]; simp [hzero]⟩
    rcases hc' with h|⟨h,e,ep⟩
    · exact Or.inl ⟨by omega,by omega⟩
    exact Or.inr ⟨by omega,by omega,ep⟩
  obtain ⟨G,hg,e⟩ := biased_attainment (r := 3) (by decide) hn hp
  obtain ⟨C,a,hc,he⟩ := eq G hg e
  simp_rw [he, model_mass ht hp hu hc] at e
  simp only [prod_const,card_univ,Fintype.card_fin] at e
  obtain ⟨D,b,hd,h⟩ := eq F hf ((H F hf).1.antisymm (e.ge.trans hm))
  exact ⟨D,b,hd,fun i => (h i).subset⟩
end Tokushige
