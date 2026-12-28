module

public import Joined.NodeShortRead
public import Joined.Short.StripAsym

@[expose] public section

open WindowShort WindowRanks
open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open Filter Topology in
theorem node_short_inputs {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K)
    {p : (i : ℕ) → PrecisionScore (s.params i).n} (hp : PrecisionBound s K p)
    (hS : ∀ᶠ i in atTop, (Split.pure (s.params i) (K i)).P ^ (99/100:ℝ) ≤ (p i).scale) :
    ∃ A₀ H₁ : ℝ, 1 ≤ A₀ ∧ 0 ≤ H₁ ∧
    ∀ q : ℕ, 0 < q → ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ᶠ i in atTop,
    let a := s.params i
    let b := Split.pure a (K i)
    let I := initialSegment a.n b.m
    let P := b.P
    let c := (p i).coeff
    let h₀ := (p i).intercept
    let S := (p i).scale
    let B := s.family i
    let L := ⌊P^(11/10:ℝ)⌋₊
    let H := 10*q*L
    let ε := δ/(100*q)
    ∃ (φ : Fin b.m ↪ Fin a.n) (ψ : Fin b.N ↪ Fin a.n),
      univ.map φ = I ∧ univ.map ψ = Iᶜ ∧ StrictMono φ ∧ StrictMono ψ ∧
    (∀ j ∈ Ioc (-(L:ℤ)) L,
      let k := ((b.K:ℤ)+j).toNat;
      let l := ((b.g:ℤ)-j).toNat;
      density (productSlice b.m b.N k l)
        (· ∈ nodeStrip φ ψ I c b.K k l h₀ (δ*P/(20*q)) (4*P) B) ≤
        (A₀*q^2/δ^2*(p i).budget b)/P*Real.exp (6*(j/P)^2)) ∧
    ∀ (A' : Row b.m) (B' : Row b.N), A'.card = b.K → B'.card = b.g →
    ∀ Z : (Equiv.Perm (Fin b.m) × Equiv.Perm (Fin b.N)) → ℤ,
      (∀ x, Z x ∈ Icc (-(H:ℤ)) L ∧ ∀ j ∈ Ioc (-(H:ℤ)) L,
        j ≤ Z x ↔ embedParts φ ψ (trialRead A' B' true b.m b.N x j) ∈
          modifiedRows I c b.K h₀ δ ε P B) →
      (𝔼 x, ((Z x).natAbs:ℝ)^16) ≤ H₁*S^16 ∧ (𝔼 x, ((Z x).natAbs:ℝ)^32) ≤ H₁*S^32 := by
  obtain ⟨C,hC,hstrip⟩ := lemma_29_1 hs hCase hLoc hp
  obtain ⟨U,hU,h16⟩ := lemma_30_1_a hs hCase hLoc hp hS (k:=16) (by decide) (by decide)
  obtain ⟨V,hV,h32⟩ := lemma_30_1_a hs hCase hLoc hp hS (k:=32) (by decide) (by decide)
  refine ⟨max 1 (400*C),max U V,le_max_left _ _,hU.le.trans (le_max_left _ _),?_⟩
  intro q hq δ hδ hd
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hx : δ/(20*q) ≤ 1 := by rw [div_le_iff₀ (by positivity)];linarith
  filter_upwards [hstrip,h16 q hq δ hδ hd,h32 q hq δ hδ hd,location_feasible hs hCase hLoc,
    eventually_power_gap (location_scale_tendsto hs hCase hLoc)
      (show (11/10:ℝ) < 23/20 by norm_num) 2] with i hstrip' hu hv hf hgap
  intro a b I P c h₀ S B L H ε
  obtain ⟨hm,hK,hP,_,_,_,hfeas⟩ := hf
  refine ⟨insideLabel hm,outsideLabel hm,map_insideLabel_univ hm,map_outsideLabel_univ hm,
    fun _ _ h => h,fun _ _ h => Nat.add_lt_add_left h _,?_,?_⟩
  · intro j hj k l
    have hpos : 0 < P := zero_lt_one.trans_le hP
    have hL : (L:ℝ) ≤ P^(11/10:ℝ) := Nat.floor_le (by positivity)
    have hj' : |(j:ℝ)| ≤ L := by
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hj
      exact abs_le.mpr ⟨by exact_mod_cast h₁.le,by exact_mod_cast h₂⟩
    have hj₀ : |(j:ℝ)| ≤ P^(23/20:ℝ)/2 := by
      change 2*P^(11/10:ℝ) ≤ P^(23/20:ℝ) at hgap
      linarith only [hj',hL,hgap]
    obtain ⟨h₁,_,h₃,_⟩ := hfeas j (hj₀.trans (half_le_self (by positivity)))
    have hk : (k:ℤ) = b.K+j := Int.toNat_of_nonneg h₁
    have hl : (l:ℤ) = b.g-j := Int.toNat_of_nonneg h₃
    have hgd : b.g = a.d-b.K := rfl
    change b.K ≤ a.d at hK
    have hkl : k+l = a.d := by omega
    have hjk : (k:ℤ)-b.K = j := by omega
    have heq : δ*P/(20*q) = δ/(20*q)*P := by ring
    rw [short_density hm (p i) B _ _ k l hkl,hjk,heq]
    refine (hstrip' _ j (by positivity : 0 < δ/(20*q)) hx hj₀).trans ?_
    have hbudget : 0 ≤ (p i).budget b := zero_le_one.trans
      (budget_ge_one b (p i) (by unfold Parameters.lam; positivity))
    calc
      _ = (400*C*q^2/δ^2*(p i).budget b)/P*Real.exp (6*(j/P)^2) := by
        change C * (p i).budget b * Real.exp (6*(j:ℝ)^2/P^2) / ((δ/(20*q))^2*P) = _
        rw [show 6*((j:ℝ)/P)^2 = 6*(j:ℝ)^2/P^2 by ring]
        field_simp
        <;> ring
      _ ≤ _ := by gcongr;exact le_max_right _ _
  · intro A' B' ha hb Z hz
    rw [short_moment hm (p i) B q δ A' B' ha hb Z hz 16,
      short_moment hm (p i) B q δ A' B' ha hb Z hz 32]
    exact ⟨hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      hv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end Window.Pairs
