module

public import Joined.FiniteNodeCap
public import Joined.NodeEvalChildren
public import Joined.NodeGreedyBounds

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem artificial_local_cap (h : ℝ) (hh : 2 < h) (hhp : h < 256/127) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {m N n r a b : ℕ} (A : ArtificialOrder m N n)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : A.Valid) (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (R S : Row n) (hfree : Disjoint (univ.map A.inside ∪ univ.map A.outside) (R∪S))
    (ha : 0 < a) (hb : 0 < b) (hK : 0 < A.K) (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hlarge : 8000 ≤ (a+b)*A.K)
    (hrg : 8 ≤ r*A.g) (hR : 4*R.card ≤ a*A.g) (hS : 4*S.card ≤ b*A.g)
    (q : ℕ) (hM : 0 < A.M) (cap₁ cap₂ : AdjacentRankCap),
    (2+(A.M:ℝ)+A.L)/A.K ≤ ε →
    let Ω := GreedyOrderPair m N
    let W := pairedCapWeight (m := m) (N := N) cap₁.weight cap₂.weight
    let G := nodeGreedy A R S a b cap₁ cap₂
    let J (x : Ω) := nodeRaw A (R ∪ S) (a+b) x.2
    let V (x : Ω) := nodeReplace A q (a+b) (J x) (G x)
    let bottom := ∑ x, W x*((G x:ℝ)-V x)
    let rank := ∑ i ∈ Ioc (A.lo (a+b)) (A.hi (a+b)), ∑ x,
      if J x < i ∧ i ≤ V x then W x else 0
    let μ := nodeEval A R a cap₁
    let ν := nodeEval A S b cap₂
    let E := rankEnergy μ h + rankEnergy ν h
    let C := 130*completedMergerMeanError 2300000 h
    let idR := fun i : ℤ => (i:ℝ)
    0 ≤ bottom ∧ 0 ≤ rank ∧ ∃ cap : AdjacentRankCap,
      let law := nodeEval A (R ∪ S) (a+b) cap
      μ idR + ν idR ≤ law idR + (bottom+rank) + C/A.K*(E/((a+b:ℕ):ℝ)) ∧
      rankEnergy law h ≤ (3/2:ℝ)*E +
        (92/3:ℝ)*((2*((a+b:ℕ):ℝ)*A.M)^(h-1)*(bottom+rank))^(2/h) := by
  obtain ⟨ε,hε,merge⟩ := artificial_wide_merger h hh hhp
  refine ⟨ε,hε,?_⟩
  intro m N n r a b A hd hsep hD hσ hτ R S hfree ha hb hK hab hba hrows hLM hMK hMg
    hI hO hlarge hrg hR hS q hM p t hwidth Ω W G J V bottom rank μ ν E C idR
  obtain ⟨hw,hu,hmean,henergy⟩ := merge A hd hsep hD hσ hτ R S hfree ha hb hK hab hba
    hrows hLM hMK hMg hI hO hlarge hrg hR hS p t hwidth
  have bound := node_greedy_bounds A R S a b q p t
  have hm : 0 ≤ bottom := sum_nonneg fun x _ =>
    mul_nonneg (hw x) (sub_nonneg.mpr (Int.cast_le.mpr (bound x).2.2.1))
  have hr : 0 ≤ rank := sum_nonneg fun i _ => sum_nonneg fun x _ => by
    split
    · exact hw x
    · exact le_rfl
  refine ⟨hm,hr,?_⟩
  let X (x : Ω) := artificialCappedBlock A R a p x.1.1 x.2 0 0
  let Z (x : Ω) := artificialCappedBlock A S b t x.1.2 x.2 0 0
  obtain ⟨hx,hz⟩ := node_eval_children A R S a b p t
  have he : finiteEnergy univ W (fun x => (G x:ℝ)) h (1/260) ≤ (13/10:ℝ)*E := by
    unfold E
    rw [← rank_energy_eq W X μ h hx,← rank_energy_eq W Z ν h hz]
    exact henergy
  have hwd : (A.hi (a+b):ℝ) - A.lo (a+b) ≤ 2*((a+b:ℕ):ℝ)*A.M := by
    unfold ArtificialOrder.hi ArtificialOrder.lo
    push_cast
    have ht : (A.L:ℝ) ≤ A.M := by exact_mod_cast hLM
    nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (a:ℝ)+b)]
  obtain ⟨k,hk,θ,hθ,_,_,hcap,hinc⟩ := finite_node_cap W G V J (A.lo (a+b)) (A.hi (a+b))
    (artificial_clip_ordered A _) hw hu (fun x => (bound x).1) (fun x => (bound x).2.1)
    (fun x => (bound x).2.2) (2*((a+b:ℕ):ℝ)*A.M) h (1/260) (rankEnergy μ h) (rankEnergy ν h)
    (by positivity) hwd hh.le (by norm_num) (by norm_num) he
  let cap : AdjacentRankCap := ⟨(k-A.lo (a+b)).toNat,θ,hθ⟩
  have hp := node_eval_parent A (R ∪ S) (a+b) p t k (mem_Icc.mp hk).1 θ hθ
  refine ⟨cap,?_⟩
  intro law
  constructor
  · have heq : law idR = (∑ x, W x*(G x:ℝ)) - (bottom+rank) := (hp idR).symm.trans hcap
    rw [heq,sub_add_cancel]
    unfold E
    rw [← rank_energy_eq W X μ h hx,← rank_energy_eq W Z ν h hz]
    unfold μ ν
    rw [← hx idR,← hz idR]
    exact hmean
  · rw [← rank_energy_eq _ _ law h hp]
    exact hinc

end Window.Pairs
