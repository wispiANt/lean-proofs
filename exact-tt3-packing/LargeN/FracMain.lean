module

public import LargeN.FracDefs2

@[expose] public section

/-! # Theorem 3.2 from its parts -/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type}

/-- Theorem 3.2 for a finite type, with `ρ = δ / 2000` and `θ = ρ²`. -/
theorem frac_univ (hLP : LPStmt) (h2 : TwoLevelStmt) (hG : GoodPathStmt) (hS : StructureStmt)
    [Fintype V] {adj G : V → V → Prop} {K k₀ ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2000)
    (hT : IsTour adj) (hs : ∀ x y, G x y → G y x) (hi : ∀ x, ¬ G x x)
    (hD : ¬ DistLT adj univ (2000 * ρ * Fintype.card V ^ 2)) (hK : 3 ≤ K) (hk : 0 < k₀)
    (hkK : k₀ ≤ (ρ ^ 2) ^ 2 / 102400 * K)
    (hH : ∀ v, (#{u | u ≠ v ∧ ¬ G v u} : ℝ) ≤ (ρ ^ 2) ^ 2 / 102400 * Fintype.card V)
    (hsp : SparseH G ((ρ ^ 2) ^ 2 / 102400) k₀) :
    ∃ x : Finset V → ℝ, (∀ T, 0 ≤ x T ∧ x T ≤ 3 / K) ∧ (∀ T, x T ≠ 0 → T ∈ trG adj G) ∧
      (∀ u v, G u v → load x u v ≤ 1) ∧
      ∀ v, ∑ u with G v u, (1 - load x v u) ≤ (16 + 4 * (8 / ρ ^ 2)) * K := by
  have hK0 : 0 < K := by linarith
  have hθ : 0 < ρ ^ 2 := by positivity
  have hθ' : ρ ^ 2 ≤ 1 / 100 := by nlinarith
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  by_cases hKn : K ≤ ρ ^ 2 * Fintype.card V / 9
  swap
  · refine ⟨fun _ => 0, fun _ => ⟨le_rfl, by positivity⟩, fun _ h => absurd rfl h,
      fun u v _ => by simp [load], fun v => ?_⟩
    have h1 : (#{u | G v u} : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
    have h3 : (Fintype.card V : ℝ) ≤ 9 / ρ ^ 2 * K := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hθ]; linarith
    have h4 : (9 : ℝ) / ρ ^ 2 * K ≤ (16 + 4 * (8 / ρ ^ 2)) * K := by
      have : 0 < 1 / ρ ^ 2 := by positivity
      refine mul_le_mul_of_nonneg_right ?_ hK0.le
      rw [div_eq_mul_one_div 9, div_eq_mul_one_div 8]; linarith
    simp only [load, sum_const_zero, sub_zero, sum_const, nsmul_eq_mul, mul_one]
    linarith
  refine hLP V adj G K _ hT hs hi hK0 (by positivity) fun a z ha hz hza => ?_
  by_contra hc
  obtain ⟨P, Q, lam, ν, μ, hL⟩ := h2 V adj G K ((ρ ^ 2) ^ 2 / 102400) k₀ ((ρ ^ 2) ^ 2 / 200)
    (8 / ρ ^ 2) a z hT hs hi hK (by positivity) hk hkK hsp (by positivity) (by nlinarith)
    (by linarith) (by positivity) ha hz hza (not_le.1 hc)
  obtain ⟨x₁, x₂, x₃, g1, g2, g3, a1, a2⟩ := hG V adj G P Q K _ k₀ (ρ ^ 2) a z lam ν μ hT hs hi hθ
    hθ' hK hKn (by positivity) hk hkK hsp (by linarith) hH ha hz hza hL
  obtain ⟨c, hc1, hc2⟩ := hS V adj G Q K ρ z lam μ x₁ x₂ x₃ hT hs hi
    (fun x y h => by rw [hL.hQ] at h; exact ⟨h.1, h.2.1⟩) hρ hρ' hK hKn
    (fun v => (hH v).trans (by
      rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right (by nlinarith) hn))
    hz hL.lam_pos (by linarith [hL.μ_lo, hL.lam_pos]) hL.μ_hi g1 g2 g3 a1 a2
  exact hD ⟨c, hc1, hc2.trans_le (by nlinarith [mul_nonneg hρ.le (sq_nonneg (Fintype.card V : ℝ))])⟩

/-- Counting in `S` and in the subtype. -/
lemma card_sub (S : Finset V) (p : V → Prop) [DecidablePred p]
    [DecidablePred fun v : ↥S => p v] : #{v ∈ S | p v} = #{v : ↥S | p v} := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1; ext v; simp [and_comm]

/-- Counting pairs in `S` and in the subtype. -/
lemma card_sub_prod (S : Finset V) (X Z : Finset ↥S) (p : V → V → Prop)
    [DecidablePred fun q : V × V => p q.1 q.2] [DecidablePred fun q : ↥S × ↥S => p q.1 q.2] :
    #{q ∈ X.map (.subtype _) ×ˢ Z.map (.subtype _) | p q.1 q.2} =
      #{q ∈ X ×ˢ Z | p q.1 q.2} := by
  rw [← card_map ((Function.Embedding.subtype _).prodMap (Function.Embedding.subtype _))]
  congr 1; ext ⟨u, v⟩
  simp only [mem_filter, mem_product, mem_map, Function.Embedding.coe_subtype,
    Function.Embedding.coe_prodMap, Prod.exists, Prod.map_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨a, ha, rfl⟩, b, hb, rfl⟩, h⟩; exact ⟨a, b, ⟨⟨ha, hb⟩, h⟩, rfl, rfl⟩
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, h⟩, rfl, rfl⟩; exact ⟨⟨⟨a, ha, rfl⟩, b, hb, rfl⟩, h⟩

/-- `DistLT` passes from the subtype to `S`. -/
lemma distLT_of_sub {adj : V → V → Prop} {S : Finset V} {d : ℝ}
    (h : DistLT (fun x y : ↥S => adj x y) univ d) : DistLT adj S d := by
  obtain ⟨c, h1, h2⟩ := h
  let c' : V → Fin 3 := fun v => if hv : v ∈ S then c ⟨v, hv⟩ else 0
  have hc : ∀ v : ↥S, c' v = c v := fun v => by simp [c']
  refine ⟨c', fun i j => ?_, ?_⟩
  · rw [card_sub S fun v => c' v = i, card_sub S fun v => c' v = j]
    simp only [hc]; convert h1 i j
  · have e : #(defects adj S c') = #(defects (fun x y : ↥S => adj x y) univ c) := by
      have := card_sub_prod S univ univ fun u v => c' u = c' v + 1 ∧ adj u v
      simp only [hc] at this
      rw [defects, defects, ← this]
      congr 3 <;> (ext v; simp)
    rw [e]; exact h2

/-- A weight on the subsets of the subtype, as a weight on the subsets of `V`. -/
def liftW (S : Finset V) (x : Finset ↥S → ℝ) (T : Finset V) : ℝ :=
  if T ⊆ S then x (T.subtype (· ∈ S)) else 0

lemma load_lift (S : Finset V) (x : Finset ↥S → ℝ) (u v : ↥S) :
    ∑ T ∈ S.powerset with (u : V) ∈ T ∧ (v : V) ∈ T, liftW S x T = load x u v := by
  refine sum_nbij' (fun T => T.subtype (· ∈ S)) (fun T => T.map (.subtype _)) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    refine (@mem_filter _ _ (_) _ _).2 ⟨mem_univ _, ?_⟩
    simpa using (mem_filter.1 hT).2
  · intro T hT
    have := ((@mem_filter _ _ (_) _ _).1 hT).2
    refine mem_filter.2 ⟨mem_powerset.2 fun w hw => ?_, ?_⟩
    · obtain ⟨w, -, rfl⟩ := mem_map.1 hw; exact w.2
    · simpa using this
  · intro T hT
    exact subtype_map_of_mem fun w hw => mem_powerset.1 (mem_filter.1 hT).1 hw
  · intro T _; ext w; simp
  · intro T hT; rw [liftW, if_pos (mem_powerset.1 (mem_filter.1 hT).1)]

/-- Theorem 3.2 from the linear program and 3.3 to 3.5. -/
theorem frac_of (hLP : LPStmt) (h2 : TwoLevelStmt) (hG : GoodPathStmt) (hS : StructureStmt) :
    FracStmt := by
  intro δ h0 h1
  have hρ : 0 < δ / 2000 := by positivity
  refine ⟨((δ / 2000) ^ 2) ^ 2 / 102400, 16 + 4 * (8 / (δ / 2000) ^ 2), by positivity,
    by positivity, ?_⟩
  intro V adj G S K k₀ hT hs hGS hD hK hk hkK hH hsp
  have hK0 : 0 < K := by linarith
  have hcard : Fintype.card ↥S = #S := Fintype.card_coe S
  obtain ⟨x, x1, x2, x3, x4⟩ := frac_univ (V := ↥S) (adj := fun x y => adj x y)
    (G := fun x y => G x y) (K := K) (k₀ := k₀) hLP h2 hG hS hρ (by linarith) (hT.sub _)
    (fun x y h => hs _ _ h) (fun x h => (hGS _ _ h).2.2 rfl)
    (fun h => hD (distLT_of_sub (by
      rw [hcard] at h; convert h using 2; ring))) hK hk hkK
    (fun v => by
      rw [hcard]; refine le_of_eq_of_le ?_ (hH v v.2)
      rw [card_sub S fun u => u ≠ v ∧ ¬ G v u]; simp only [ne_eq, Subtype.ext_iff])
    (fun X Z hX hZ => by
      have sub : ∀ X : Finset ↥S, X.map (.subtype _) ⊆ S := fun X w hw => by
        obtain ⟨w, -, rfl⟩ := mem_map.1 hw; exact w.2
      have := hsp _ (sub X) _ (sub Z) (by rwa [card_map]) (by rwa [card_map])
      rw [card_map, card_map] at this
      refine le_of_eq_of_le ?_ this
      have e := card_sub_prod S X Z fun u v => u ≠ v ∧ ¬ G u v
      simp only [ne_eq, Subtype.ext_iff] at e ⊢
      exact_mod_cast e.symm)
  refine ⟨liftW S x, fun T => ?_, fun T hx => ?_, fun u v h => ?_, fun v hv => ?_⟩
  · unfold liftW; split_ifs
    · exact x1 _
    · exact ⟨le_rfl, by positivity⟩
  · have hTS : T ⊆ S := by by_contra h; exact hx (if_neg h)
    rw [liftW, if_pos hTS] at hx
    obtain ⟨⟨a, b, c, h1, h2, h3, e⟩, h4⟩ := ((@mem_filter _ _ (_) _ _).1 (x2 _ hx)).2
    refine ⟨hTS, ⟨a, b, c, h1, h2, h3, ?_⟩, fun u hu v hv n => ?_⟩
    · rw [← subtype_map_of_mem (p := (· ∈ S)) (s := T) fun w hw => hTS hw, e]
      simp [map_insert]
    · exact h4 ⟨u, hTS hu⟩ (by simpa using hu) ⟨v, hTS hv⟩ (by simpa using hv)
        fun e => n (congrArg Subtype.val e)
  · obtain ⟨hu, hv, -⟩ := hGS _ _ h
    exact (load_lift S x ⟨u, hu⟩ ⟨v, hv⟩).trans_le (x3 _ _ h)
  · refine le_of_eq_of_le ?_ (x4 ⟨v, hv⟩)
    rw [sum_filter, ← sum_coe_sort, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    rw [← load_lift S x ⟨v, hv⟩ u]


end LargeN
