module
public import Critical.StrongCost
public import Critical.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Cert Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η : ℝ}

structure Estimates (α ε η : ℝ) (p : Fin r → ℝ) (i j : Fin r) (P : Data r) (k : ℕ) : Prop where
  pos : 1/8 ≤ root P
  failure : emptyLoss (One.rest i j) (P 0) ≤ 4*(ε*scale ε)
  sum : P 0 i ∅+P 0 j ∅-1 ≤ η*(ε*scale ε)
  gap : emptyLoss (One.rest i j) (P 0)+(P 0 i ∅-P 0 j ∅)^2+
    (1-(P 0 i ∅+P 0 j ∅)) ≤ ε*length (1-p i) ε+η*(ε*scale ε)
  diff : emptyLoss (One.rest i j) (P 0)+(P 0 i ∅-P 0 j ∅)^2 ≤
    ε*length (1-p i) ε+η*(ε*scale ε)
  size : (k:ℝ) ≤ 10*scale ε
  lower : k*ε ≤ emptyLoss (One.rest i j) (P 0)+η*(ε*scale ε)
  cells : ∀ A, cost ε (P k i A)/(2*gapFactor r α) ≤
    1-P k i A-P k j Aᶜ+η*emptyLoss (One.rest i j) (P k)
  tests : ∀ A a m, m ∈ One.rest i j → testCost (2/α^2*ε) (P k) i j A a m

theorem actual_estimates (hr : 3 ≤ r) (ha : 0 < α) (a : α ≤ 1/2) (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {p : Fin r → ℝ} {i j : Fin r} {P : Data r},
      Parameters p → i ≠ j → p j = 1-p i+ε → 1-p i ∈ Set.Icc α (1/2:ℝ) →
      Actual p 1 P → M p 1-ε ≤ root P → ∃ k, Estimates α ε η p i j P k := by
  have y : Tendsto (fun ε : ℝ => 2/α^2*ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).const_mul (2/α^2)
  filter_upwards [small_eventually ha,near_budget r ha a v,head_size ha v,head_gap hr ha v,
    y.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/3)),
    beta_log.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with ε s b z g t w
  intro p i j P hp ne e hx h m
  have u := (h.admissible hp).law
  obtain ⟨n,D,c,f⟩ := h
  obtain ⟨E,d,l⟩ := extend_actual c p (n+1) (by omega)
  rw [← f] at l
  have aux (n : ℕ) (E : Fin r → Family n) (hn : 1 ≤ n) (d : Canonical 1 E)
      (l : P n = indicator E) : ∃ k, Estimates α ε η p i j P k := by
    have q : (headSet p (One.rest i j) ε E).card ≤ n := by
      simpa using card_le_univ (headSet p (One.rest i j) ε E)
    generalize hk : (headSet p (One.rest i j) ε E).card = k at q
    obtain ⟨l',rfl⟩ := Nat.exists_eq_add_of_le q
    have o : Avoid E := by
      have z := (cross_iff hn _).mp d.1
      simp only [dual_dual] at z
      intro X H R
      specialize z X H
      rw [R,card_univ,Fintype.card_fin] at z
      omega
    have I := indicator_base u l
    have R : root P = Face.weight p E := by simp only [root,Face.weight,I]
    rw [R] at m
    have B := b hp ne e hx o m
    have F : emptyLoss (One.rest i j) (P 0) = failures p (One.rest i j) E := by
      simp only [emptyLoss,failures,I]
    have Y := rest_share hp ne e
    obtain ⟨Y₁,Y₂⟩ := z hp Y B.failure
    rw [hk] at Y₁ Y₂
    have ep := s.pos
    have L : 1 ≤ scale ε := by linarith [s.low]
    have W : √ε ≤ β ε := sqrt_le_sqrt (le_mul_of_one_le_right ep.le L)
    have T : 4*(ε*scale ε) ≤ √ε := by
      nlinarith only [mul_le_mul_of_nonneg_left (show √ε*scale ε ≤ 1/4 from
        (mul_le_mul_of_nonneg_right W (by linarith)).trans w.le) (sqrt_nonneg ε),
        congrArg (fun x => x*scale ε) (sq_sqrt ep.le)]
    have C := indicator_cond u l
    refine ⟨k, R.symm ▸ B.pos, F.symm ▸ B.failure, ?_, ?_, ?_, Y₁, ?_, ?_, ?_⟩
    · rw [I,I]; exact B.sum
    · rw [F,I,I]; exact B.gap
    · rw [F,I,I]; exact B.diff
    · rwa [F]
    · rw [C]; exact g hp ne e hx o d.2.2 d.2.1 (B.failure.trans T) hk
    rw [C]
    exact head_test hp ne ha (by linarith [hx.2]) (by linarith [hx.1])
      (by rw [Y]; nlinarith [s.root,sq_sqrt ep.le,sqrt_nonneg ε]) (by positivity) t.le
      (by rw [Y]; field_simp; exact le_rfl) o
  exact aux _ E (by omega) d l
end Critical.TwoRow
