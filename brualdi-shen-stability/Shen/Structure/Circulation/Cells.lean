module

public import Shen.Structure.Circulation.Words
public import Shen.Structure.Circulation.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace BrualdiShen.Crossing
open Finset Staircase
open scoped Classical
variable {r c k s d : ℕ} {A : Board r c} {γ : ℝ}

/-- Rows in the cells equal or adjacent to U. -/
def around (cell : Fin r → Word s d) (U : Word s d) : Finset (Fin r) :=
  univ.filter fun i => Near U (cell i)

/-- Rows grouped by cell, restricted to the cells near U. -/
theorem sum_around {M : Type*} [AddCommMonoid M] (cell : Fin r → Word s d) (U : Word s d)
    (f : Fin r → M) :
    ∑ i ∈ around cell U, f i =
      ∑ V ∈ univ.filter (fun V => Near U V), ∑ i ∈ cellOf cell V, f i := by
  rw [← sum_fiberwise_of_maps_to (s := around cell U) (t := univ.filter fun V => Near U V)
    (g := cell) (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)]
  refine sum_congr rfl fun V hV => sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [around,cellOf,mem_filter,mem_univ,true_and]
  exact ⟨fun h => h.2,fun h => ⟨h ▸ (mem_filter.mp hV).2,h⟩⟩

theorem sum_cells {M : Type*} [AddCommMonoid M] (cell : Fin r → Word s d) (f : Fin r → M) :
    ∑ U, ∑ i ∈ cellOf cell U, f i = ∑ i, f i := sum_fiberwise _ _ _

theorem Cells.around_card (C : Cells A γ k s d) (hs : 0 < s) (hk : 1 ≤ k) (U : Word s d) :
    ((around C.cell U).card : ℝ) ≤ 2 * (1 + s*(d-1) : ℕ) * k := by
  have h : (around C.cell U).card ≤ (1 + s*(d-1)) * (k+1) := by
    rw [card_eq_sum_ones,sum_around]
    simp only [← card_eq_sum_ones]
    refine (sum_le_sum fun V _ => C.upper V).trans ?_
    rw [sum_const,near_card hs,smul_eq_mul]
  have h' : (1 + s*(d-1)) * (k+1) ≤ 2 * (1 + s*(d-1)) * k := by nlinarith
  exact_mod_cast h.trans h'

/-- Pair a bounded balanced demand with any row function. The function is
compared only with constants on the neighbourhoods of cells. -/
theorem Cells.demand (C : Cells A γ k s d) (hs : 0 < s) (hd : 0 < d) (hk : 1 ≤ k)
    {e : ℝ} (he : 0 ≤ e)
    (β ψ : Fin r → ℝ) (hb : ∀ i, |β i| ≤ e) (hz : ∑ i, β i = 0) (h : Word s d → ℝ) :
    ∑ i, β i * ψ i ≤ 5 * e * (1 + s*(d-1) : ℕ) *
      ∑ U, ∑ i ∈ around C.cell U, |ψ i - h U| := by
  set L : ℝ := ((1 + s*(d-1) : ℕ) : ℝ) with hL
  have L1 : 1 ≤ L := by rw [hL]; exact_mod_cast Nat.le_add_right 1 _
  set Q := ∑ U, ∑ i ∈ around C.cell U, |ψ i - h U| with hQ
  have inside (U : Word s d) : ∑ i ∈ cellOf C.cell U, |ψ i - h U| ≤
      ∑ i ∈ around C.cell U, |ψ i - h U| := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [(mem_filter.mp hi).2]
    exact near_self hs _
  have own : ∑ i, |ψ i - h (C.cell i)| ≤ Q := by
    rw [← sum_cells C.cell]
    refine sum_le_sum fun U _ => ?_
    refine (sum_congr rfl fun i hi => ?_).trans_le (inside U)
    rw [(mem_filter.mp hi).2]
  have nQ : 0 ≤ Q := (sum_nonneg fun _ _ => abs_nonneg _).trans own
  obtain ⟨H,hH⟩ := poincare hd h
  have edges : (k:ℝ) * ∑ U, ∑ V ∈ univ.filter (fun V => Near U V), |h U - h V| ≤ (1 + L) * Q := by
    have one (U V : Word s d) : (k:ℝ) * |h U - h V| ≤
        (∑ i ∈ cellOf C.cell V, |ψ i - h U|) + ∑ i ∈ cellOf C.cell V, |ψ i - h V| := by
      have hc : (k:ℝ) ≤ (cellOf C.cell V).card := by exact_mod_cast C.lower V
      refine (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans ?_
      rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have := abs_sub_le (h U) (ψ i) (h V)
      rwa [abs_sub_comm (h U) (ψ i)] at this
    have second : ∑ U, ∑ V ∈ univ.filter (fun V => Near U V),
        ∑ i ∈ cellOf C.cell V, |ψ i - h V| ≤ L * Q := by
      simp only [sum_filter]
      rw [sum_comm]
      rw [hQ,mul_sum]
      refine sum_le_sum fun V _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      have : (univ.filter fun U => Near U V).card = 1 + s*(d-1) := by
        rw [← near_card hs V]
        congr 1
        ext U
        simp [near_comm (U := U)]
      rw [this]
      exact mul_le_mul_of_nonneg_left (inside V) (Nat.cast_nonneg _)
    rw [mul_sum]
    calc
      _ ≤ ∑ U, ∑ V ∈ univ.filter (fun V => Near U V),
          ((∑ i ∈ cellOf C.cell V, |ψ i - h U|) + ∑ i ∈ cellOf C.cell V, |ψ i - h V|) := by
        refine sum_le_sum fun U _ => ?_
        rw [mul_sum]
        exact sum_le_sum fun V _ => one U V
      _ = Q + ∑ U, ∑ V ∈ univ.filter (fun V => Near U V),
          ∑ i ∈ cellOf C.cell V, |ψ i - h V| := by
        simp only [sum_add_distrib]
        congr 1
        rw [hQ]
        exact sum_congr rfl fun U _ => (sum_around _ _ _).symm
      _ ≤ _ := by linarith
  have far : ∑ i, |h (C.cell i) - H| ≤ 2 * ((1 + L) * Q) := by
    rw [← sum_cells C.cell]
    have step (U : Word s d) : ∑ i ∈ cellOf C.cell U, |h (C.cell i) - H| ≤ 2 * k * |h U - H| := by
      have e : ∑ i ∈ cellOf C.cell U, |h (C.cell i) - H| = ∑ _i ∈ cellOf C.cell U, |h U - H| :=
        sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
      rw [e,sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have := C.upper U
      have : (cellOf C.cell U).card ≤ 2*k := by omega
      exact_mod_cast this
    refine (sum_le_sum fun U _ => step U).trans ?_
    rw [← mul_sum,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (mul_le_mul_of_nonneg_left (hH.trans (variation_le hs h)) (Nat.cast_nonneg _)).trans edges
  have rew : ∑ i, β i * ψ i =
      ∑ i, β i * (ψ i - h (C.cell i)) + ∑ i, β i * (h (C.cell i) - H) := by
    rw [← sum_add_distrib]
    have : ∑ i, β i * ψ i = ∑ i, (β i * ψ i - β i * H) := by
      rw [sum_sub_distrib,← sum_mul,hz,zero_mul,sub_zero]
    rw [this]
    exact sum_congr rfl fun i _ => by ring
  have bd (g : Fin r → ℝ) : ∑ i, β i * g i ≤ e * ∑ i, |g i| := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _)
  rw [rew]
  have b1 := (bd fun i => ψ i - h (C.cell i)).trans (mul_le_mul_of_nonneg_left own he)
  have b2 := (bd fun i => h (C.cell i) - H).trans (mul_le_mul_of_nonneg_left far he)
  have nn : 0 ≤ e * Q := mul_nonneg he nQ
  nlinarith [mul_nonneg nn (sub_nonneg.mpr L1)]

variable {φ : Fin c → Fin r → ℝ} {g : Fin r → Fin r → ℝ}

/-- Defects at the row l over the edges into nearby cells. -/
def incident (A : Board r c) (φ : Fin c → Fin r → ℝ) (g : Fin r → Fin r → ℝ)
    (cell : Fin r → Word s d) (u : Fin c) (l : Fin r) : ℝ :=
  ∑ i ∈ around cell (cell l), defect A φ g u i l

theorem Cells.rich (C : Cells A γ k s d) (hr : 0 < r) (hk : 1 ≤ k)
    (hsmall : 1/(d:ℝ)^25 ≤ γ/16) (U : Word s d) {x y z : Fin c} {u v w : ℤ}
    (h : γ/8 * r ≤ (pat A x y z u v w).card) :
    k*γ/16 ≤ (univ.filter fun i => C.cell i = U ∧ A i x = u ∧ A i y = v ∧ A i z = w).card := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h1 := (abs_le.mp (C.pattern U x y z u v w)).1
  have h2 : (k:ℝ)/r * (γ/8*r) ≤ (k:ℝ)/r * (pat A x y z u v w).card :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have h3 : (k:ℝ)/r * (γ/8*r) = k*γ/8 := by field_simp
  have h4 : (k:ℝ)/(d:ℝ)^25 ≤ k*γ/16 := by
    have := mul_le_mul_of_nonneg_left hsmall hk'.le
    rw [mul_one_div] at this
    linarith
  rw [h3] at h2
  unfold pat at h2
  linarith

/-- Near one cell the gap to the reference column is close to a constant,
in total over the neighbouring rows. -/
theorem Cells.local_gap (C : Cells A γ k s d) (hA : Balanced A) (hs : 0 < s)
    (hr : 0 < r) (hk : 1 ≤ k) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hsmall : 1/(d:ℝ)^25 ≤ γ/16)
    (hg : ∀ i j, g j i = -g i j) {x a b f : Fin c} (rob : robust A γ a b f) (U : Word s d) :
    ∃ h : ℝ, ∑ i ∈ around C.cell U, |gap φ x a i - h| ≤
      (42240 * 2^32) * (1 + s*(d-1) : ℕ) / (k*γ^2) *
        ∑ l ∈ cellOf C.cell U, (incident A φ g C.cell x l + incident A φ g C.cell a l +
          incident A φ g C.cell b l + incident A φ g C.cell f l) := by
  set L : ℝ := ((1 + s*(d-1) : ℕ) : ℝ) with hL
  have L1 : 1 ≤ L := by rw [hL]; exact_mod_cast Nat.le_add_right 1 _
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let W := around C.cell U
  let sq : Fin r → Fin r → ℝ := fun i l =>
    defect A φ g x i l + defect A φ g a i l + defect A φ g b i l + defect A φ g f i l
  have sq0 (i l) : 0 ≤ sq i l := by
    have := defect_nonneg (A := A) (φ := φ) (g := g) x i l
    have := defect_nonneg (A := A) (φ := φ) (g := g) a i l
    have := defect_nonneg (A := A) (φ := φ) (g := g) b i l
    have := defect_nonneg (A := A) (φ := φ) (g := g) f i l
    simp only [sq]; linarith
  have sqs (i l) : sq i l = sq l i := by
    simp only [sq,defect_symm hg _ l i]
  have sqz (l) : sq l l = 0 := by simp [sq,defect]
  let N : ℝ := W.card
  have hN : N ≤ 2*L*k := C.around_card hs hk U
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  let F : Fin r → ℝ := fun l => ∑ i ∈ W, sq i l
  have F0 (l) : 0 ≤ F l := sum_nonneg fun i _ => sq0 i l
  let ρ : ℝ := k*γ/16
  have hρ : 0 < ρ := by positivity
  let sg : Finset ℤ := {1,-1}
  have msg (z : ℤ) : z ∈ sg ↔ IsSign z := by simp [sg,IsSign]
  let J : Finset ((Fin c × Fin c × Fin c) × (ℤ × ℤ × ℤ)) :=
    (({(a,b,f),(x,a,b),(x,b,f),(x,f,a)} : Finset (Fin c × Fin c × Fin c)) ×ˢ (sg ×ˢ sg ×ˢ sg)).filter
      fun t => γ/8 * r ≤ (pat A t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2).card
  have hJ : J.card ≤ 32 := by
    refine (card_filter_le _ _).trans ?_
    rw [card_product]
    have h1 : ({(a,b,f),(x,a,b),(x,b,f),(x,f,a)} : Finset (Fin c × Fin c × Fin c)).card ≤ 4 :=
      card_le_four
    have h2 : (sg ×ˢ sg ×ˢ sg).card = 8 := by simp [sg,card_product]
    rw [h2]
    omega
  let S : ((Fin c × Fin c × Fin c) × (ℤ × ℤ × ℤ)) → Finset (Fin r) := fun t =>
    univ.filter fun i => C.cell i = U ∧ A i t.1.1 = t.2.1 ∧ A i t.1.2.1 = t.2.2.1 ∧
      A i t.1.2.2 = t.2.2.2
  obtain ⟨R,hR,hit,h1,h2⟩ := choose_reps (cellOf C.cell U) J S F (fun l m => N * sq l m) hρ F0
    (fun l m => mul_nonneg hN0 (sq0 l m)) (fun l m => by rw [sqs]) (fun l => by rw [sqz,mul_zero])
    (fun t ht => by
      obtain ⟨_,ht⟩ := mem_filter.mp ht
      exact ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩,C.rich hr hk hsmall U ht⟩)
  set V := (∑ l ∈ cellOf C.cell U, (F l + (∑ m ∈ cellOf C.cell U, N * sq l m) / ρ)) / ρ with hV
  set FU := ∑ l ∈ cellOf C.cell U, F l with hFU
  have FU0 : 0 ≤ FU := sum_nonneg fun l _ => F0 l
  have inW : cellOf C.cell U ⊆ W := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [(mem_filter.mp hi).2]
    exact near_self hs _
  -- total cost at the averaging scale
  have hVb : V ≤ 528 * L/(k*γ^2) * FU := by
    have inner : ∑ l ∈ cellOf C.cell U, (∑ m ∈ cellOf C.cell U, N * sq l m) / ρ ≤ N/ρ * FU := by
      rw [hFU,mul_sum]
      refine sum_le_sum fun l _ => ?_
      rw [← mul_sum,mul_div_right_comm]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hN0 hρ.le)
      simp only [F,sqs _ l]
      exact sum_le_sum_of_subset_of_nonneg inW fun m _ _ => sq0 _ _
    have ratio : N/ρ ≤ 32*L/γ := by
      rw [div_le_iff₀ hρ]
      refine hN.trans (le_of_eq ?_)
      simp only [ρ]; field_simp; ring
    have up : 1 + N/ρ ≤ 33*L/γ := by
      have : 1 ≤ L/γ := (one_le_div hγ).mpr (hγ1.trans L1)
      have e1 : 32*L/γ = 32*(L/γ) := by ring
      have e2 : 33*L/γ = 33*(L/γ) := by ring
      rw [e1] at ratio
      rw [e2]
      linarith
    calc
      V ≤ ((1 + N/ρ) * FU)/ρ := by
        rw [hV,sum_add_distrib]
        refine div_le_div_of_nonneg_right ?_ hρ.le
        linarith
      _ ≤ (33*L/γ*FU)/ρ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right up FU0) hρ.le
      _ = _ := by simp only [ρ]; field_simp; ring
  have V0 : 0 ≤ V := div_nonneg (sum_nonneg fun l _ => add_nonneg (F0 l)
    (div_nonneg (sum_nonneg fun m _ => mul_nonneg hN0 (sq0 l m)) hρ.le)) hρ.le
  have p32 : (2:ℝ)^J.card ≤ 2^32 := pow_le_pow_right₀ (by norm_num) hJ
  have pV : (2:ℝ)^J.card * V ≤ 2^32 * V := mul_le_mul_of_nonneg_right p32 V0
  have sumF : ∑ l ∈ R, F l ≤ 2^32 * V := by
    refine (sum_le_sum fun l _ => le_add_of_nonneg_right ?_).trans (h1.trans ?_)
    · exact div_nonneg (sum_nonneg fun m _ => mul_nonneg hN0 (sq0 l m)) hρ.le
    · linarith
  have cov (y₁ y₂ y₃ : Fin c)
      (hy : (y₁,y₂,y₃) ∈ ({(a,b,f),(x,a,b),(x,b,f),(x,f,a)} : Finset (Fin c × Fin c × Fin c))) :
      Covers A γ R y₁ y₂ y₃ := by
    intro u v w hu hv hw hp
    obtain ⟨l,hl,hm⟩ := hit ((y₁,y₂,y₃),(u,v,w)) (mem_filter.mpr ⟨mem_product.mpr
      ⟨hy,mem_product.mpr ⟨(msg _).mpr hu,mem_product.mpr ⟨(msg _).mpr hv,(msg _).mpr hw⟩⟩⟩,hp⟩)
    exact ⟨l,hl,(mem_filter.mp hm).2.2⟩
  have c0 := cov a b f (by simp)
  obtain ⟨l₀,hl₀,_⟩ := exists_quad hA hγ.le rob c0
  refine ⟨gap φ x a l₀,?_⟩
  by_cases hW : W = ∅
  · change ∑ i ∈ W, _ ≤ _
    rw [hW,sum_empty]
    refine mul_nonneg (by positivity) (sum_nonneg fun l _ => ?_)
    have nn (u : Fin c) : 0 ≤ incident A φ g C.cell u l := sum_nonneg fun i _ => defect_nonneg u i l
    linarith [nn x,nn a,nn b,nn f]
  have Npos : 0 < N := by
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hW)
    simp only [N]; exact_mod_cast this
  let m₀ := 2^32 * V / N
  have point (i : Fin r) : |gap φ x a i - gap φ x a l₀| ≤ 40 * ((∑ l ∈ R, sq i l) + m₀) := by
    have each (u) (hu : u = x ∨ u = a ∨ u = b ∨ u = f) (i l) : defect A φ g u i l ≤ sq i l := by
      have h1 := defect_nonneg (A := A) (φ := φ) (g := g) x i l
      have h2 := defect_nonneg (A := A) (φ := φ) (g := g) a i l
      have h3 := defect_nonneg (A := A) (φ := φ) (g := g) b i l
      have h4 := defect_nonneg (A := A) (φ := φ) (g := g) f i l
      simp only [sq]
      rcases hu with rfl|rfl|rfl|rfl <;> linarith
    have sm : Small A φ g (fun u => u = x ∨ u = a ∨ u = b ∨ u = f) R
        ((∑ l ∈ R, sq i l) + m₀) i := by
      constructor
      · intro u hu l hl
        refine (each u hu i l).trans (le_add_of_le_of_nonneg
          (single_le_sum (f := fun l => sq i l) (fun l _ => sq0 i l) hl) ?_)
        exact div_nonneg (by positivity) hN0
      · intro u hu l hl m hm
        refine (each u hu l m).trans (le_add_of_nonneg_of_le (sum_nonneg fun l _ => sq0 i l) ?_)
        rw [le_div_iff₀ Npos,mul_comm]
        exact (h2 l hl m hm).trans pV
    exact sm.reference hA hg hγ.le rob c0 (cov x a b (by simp)) (cov x b f (by simp))
      (cov x f a (by simp)) hl₀
  calc
    _ ≤ ∑ i ∈ W, 40 * ((∑ l ∈ R, sq i l) + m₀) := sum_le_sum fun i _ => point i
    _ = 40 * ((∑ l ∈ R, F l) + N * m₀) := by
      rw [← mul_sum,sum_add_distrib,sum_comm,sum_const,nsmul_eq_mul]
    _ = 40 * ((∑ l ∈ R, F l) + 2^32 * V) := by
      simp only [m₀]; rw [mul_div_cancel₀ _ Npos.ne']
    _ ≤ 40 * (2 * 2^32 * V) := by linarith
    _ ≤ 40 * (2 * 2^32 * (528 * L/(k*γ^2) * FU)) := by
      have : 2 * 2^32 * V ≤ 2 * 2^32 * (528 * L/(k*γ^2) * FU) :=
        mul_le_mul_of_nonneg_left hVb (by norm_num)
      linarith
    _ = (42240 * 2^32) * L/(k*γ^2) * FU := by ring
    _ = _ := by
      congr 1
      refine sum_congr rfl fun l hl => ?_
      have e : around C.cell (C.cell l) = W := by rw [(mem_filter.mp hl).2]
      simp only [F,incident,sq,e,sum_add_distrib]

end BrualdiShen.Crossing
