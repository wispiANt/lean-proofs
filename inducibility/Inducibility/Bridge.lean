module

public import Inducibility.Tuples
public import Inducibility.Statement
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
namespace Inducibility
open Finset Filter Topology
open scoped Classical
variable {n t : ℕ}

def host (G : SimpleGraph (Fin n)) (hn : 0 < n) : Model (Fin n) where
  w _ := (n : ℝ)⁻¹
  pos _ := by positivity
  total := by simp [mul_inv_cancel₀ (show (n : ℝ) ≠ 0 by positivity)]
  rel i j := ¬ G.Adj i j
  refl i := G.loopless.irrefl i
  symm h e := h e.symm

theorem fiber_count (s : Finset (Fin n)) (hs : s.card = t) :
    (univ.filter (fun x : Fin t → Fin n => univ.image x = s)).card = t.factorial := by
  have h := Fintype.card_equiv (equivFinOfCardEq hs).symm
  rw [Fintype.card_fin] at h
  rw [← h, ← card_univ]
  symm
  apply card_bij (fun (e : Fin t ≃ ↥s) _ => fun i => (e i).val)
  · intro e _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    ext a
    constructor
    · intro ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact (e i).property
    · intro ha
      obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  · intro e _ f _ he
    apply Equiv.ext; intro i; apply Subtype.ext
    exact congrFun he i
  · intro x hx
    have hx' := (mem_filter.mp hx).2
    let f : Fin t → ↥s := fun i => ⟨x i, hx' ▸ mem_image_of_mem x (mem_univ i)⟩
    have hf : Function.Bijective f := by
      refine (Fintype.bijective_iff_surjective_and_card f).mpr ⟨?_, by simp [hs]⟩
      intro a
      obtain ⟨i,_,hi⟩ := mem_image.mp (show a.val ∈ univ.image x by rw [hx']; exact a.property)
      exact ⟨i,Subtype.ext hi⟩
    exact ⟨Equiv.ofBijective f hf, mem_univ _, rfl⟩

theorem family_count (L : Finset (Finset (Fin n))) (hl : ∀ s ∈ L, s.card = t) :
    (univ.filter (fun x : Fin t → Fin n => univ.image x ∈ L)).card = L.card * t.factorial := by
  rw [card_eq_sum_card_fiberwise (f := fun x : Fin t → Fin n => univ.image x)
    (t := L) (by intro x hx; exact (mem_filter.mp hx).2)]
  trans ∑ _s ∈ L, t.factorial
  · apply sum_congr rfl
    intro s hs
    rw [← fiber_count s (hl s hs)]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp (fun h => h.symm ▸ hs)
  · simp

theorem host_pairs (G : SimpleGraph (Fin n)) (hn : 0 < n) (x : Fin t → Fin n)
    (hx : (univ.image x).card = t) :
    ((host G hn).pairs x).card = (missing G (univ.image x)).card := by
  have hi : Function.Injective x := by
    have hi := card_image_iff.mp (show (univ.image x).card = univ.card by simpa using hx)
    exact fun _ _ => hi (mem_univ _) (mem_univ _)
  let e : Fin t ↪ Fin n := ⟨x,hi⟩
  have h := congrArg card ((host G hn).pairs_map id e)
  rw [card_map, map_eq_image] at h
  refine h.trans ?_
  unfold missing
  congr 1
  apply filter_congr
  intro s _
  rfl


def distinctMass (t n : ℕ) : ℝ := (n.descFactorial t : ℝ) / (n : ℝ)^t

theorem host_S (G : SimpleGraph (Fin n)) (hn : 0 < n) (t : ℕ) :
    (host G hn).S t =
      ((univ.filter fun x : Fin t → Fin n => ((host G hn).pairs x).card = 1).card : ℝ) /
      (n : ℝ)^t := by
  have h (a : ℕ) : (Z a).2 = if a = 1 then 1 else 0 := by
    match a with
    | 0 | 1 | _+2 => simp [Z]
  simp only [Model.S, Model.H, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, h]
  simp only [Model.mass, host, prod_const, card_univ, Fintype.card_fin, ← mul_sum]
  simp [div_eq_mul_inv, mul_comm]
  left
  exact Finset.sum_boole _ _

theorem host_bounds (G : SimpleGraph (Fin n)) (hn : 0 < n) (t : ℕ) :
    density t G * distinctMass t n ≤ (host G hn).S t ∧
    (host G hn).S t ≤ density t G * distinctMass t n + (1 - distinctMass t n) := by
  let L := (univ.powersetCard t).filter fun s => (missing G s).card = 1
  let T := univ.filter fun x : Fin t → Fin n => ((host G hn).pairs x).card = 1
  let U := univ.filter fun x : Fin t → Fin n => univ.image x ∈ univ.powersetCard t
  have hu : U.card = n.descFactorial t := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    unfold U
    rw [family_count _ (fun _ h => (mem_powersetCard.mp h).2)]
    simp
  have hi : (T ∩ U).card = L.card * t.factorial := by
    rw [← family_count L (fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2)]
    congr 1
    ext x
    simp only [T,U,L,mem_inter,mem_filter,mem_powersetCard,subset_univ,mem_univ,true_and]
    by_cases hx : (univ.image x).card = t
    · simp [host_pairs G hn x hx, hx]
    · simp [hx]
  have h1 : (L.card : ℝ) * t.factorial ≤ T.card := by
    exact_mod_cast hi ▸ (show (T ∩ U).card ≤ T.card from card_le_card inter_subset_left)
  have h2 : (T.card : ℝ) + n.descFactorial t ≤ (n : ℝ)^t + L.card * (t.factorial : ℝ) := by
    have h := card_union_add_card_inter T U
    have l := card_le_univ (T ∪ U)
    rw [hi,hu] at h
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at l
    exact_mod_cast (show T.card + n.descFactorial t ≤ n^t + L.card * t.factorial by omega)
  have hd : density t G * distinctMass t n = L.card * (t.factorial : ℝ) / (n : ℝ)^t := by
    change ((L.card : ℝ) / n.choose t) * _ = _
    rw [distinctMass, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    by_cases h : n.choose t = 0
    · have hl : L.card ≤ n.choose t := by
        simpa using (card_filter_le ((univ : Finset (Fin n)).powersetCard t)
          (fun s => (missing G s).card = 1))
      have hl' : L.card = 0 := by omega
      simp [h,hl']
    · have hc : (n.choose t : ℝ) ≠ 0 := by exact_mod_cast h
      field_simp
  rw [hd,host_S]
  change _ ≤ (T.card : ℝ) / _ ∧ (T.card : ℝ) / _ ≤ _
  unfold distinctMass
  constructor
  · exact div_le_div_of_nonneg_right h1 (by positivity)
  · field_simp
    linarith

theorem distinct_limit (t : ℕ) : Tendsto (distinctMass t) atTop (𝓝 1) := by
  induction t with
  | zero => exact (tendsto_const_nhds (x := (1 : ℝ))).congr (fun n => by simp [distinctMass])
  | succ t ih =>
    have h := (tendsto_const_nhds (x := (t : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hl := ih.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h)
    rw [sub_zero, one_mul] at hl
    apply hl.congr'
    filter_upwards [eventually_ge_atTop (t+1)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [distinctMass, Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub (show t ≤ n by omega), pow_succ]
    field_simp

theorem host_limit {N : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (N i)))
    (hn : ∀ i, 0 < N i) (hN : Tendsto N atTop atTop)
    {y : ℝ} (hy : Tendsto (fun i => density t (G i)) atTop (𝓝 y)) :
    Tendsto (fun i => (host (G i) (hn i)).S t) atTop (𝓝 y) := by
  have hd := (distinct_limit t).comp hN
  have hl := hy.mul hd
  rw [mul_one] at hl
  have hu := hl.add ((tendsto_const_nhds (x := (1 : ℝ))).sub hd)
  rw [sub_self, add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun i => (host_bounds (G i) (hn i) t).1) (fun i => (host_bounds (G i) (hn i) t).2)

end Inducibility
