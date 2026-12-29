module
public import Critical.HeadData
public import Critical.Density
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

theorem cost_limit {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a))
    (b : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) (ε : ℝ) :
    Tendsto (fun n => cost ε (f n)) atTop (𝓝 (cost ε a)) := by
  have v : Tendsto (fun n => minor (f n)) atTop (𝓝 (minor a)) :=
    h.min (tendsto_const_nhds.sub h)
  unfold cost
  apply Tendsto.const_mul
  by_cases e : minor a = 0
  · rw [e] at v ⊢
    have w := v.const_mul (√(1+scale ε))
    rw [mul_zero] at w
    rw [show H (scale ε) 0 = 0 by simp [H,J]]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds w
      (fun n => H_nonneg (minor_mem (b n)).1) (fun n => min_le_right _ _)
  exact (v.mul (tendsto_const_nhds.sub (v.log e)).sqrt).min (v.const_mul _)

theorem estimates_limit {X : ℕ → Data r} (h : Tendsto X atTop (𝓝 P))
    (b : ∀ n, X n ∈ Set.Icc 0 1) (u : ∀ n, Estimates α ε η p i j (X n) k) :
    Estimates α ε η p i j P k := by
  have pass (f g : Data r → ℝ) (a : Continuous f) (c : Continuous g)
      (e : ∀ n, f (X n) ≤ g (X n)) : f P ≤ g P :=
    le_of_tendsto_of_tendsto ((a.tendsto _).comp h) ((c.tendsto _).comp h)
      (Eventually.of_forall e)
  refine ⟨?_,?_,?_,?_,?_,(u 0).size,?_,?_,?_⟩
  · exact ge_of_tendsto ((root_cont r).tendsto P |>.comp h) (Eventually.of_forall fun n => (u n).pos)
  · exact pass (fun Q => emptyLoss (One.rest i j) (Q 0)) (fun _ => _)
      (by unfold emptyLoss; fun_prop) continuous_const (fun n => (u n).failure)
  · exact pass (fun Q => Q 0 i ∅+Q 0 j ∅-1) (fun _ => _) (by fun_prop)
      continuous_const (fun n => (u n).sum)
  · exact pass (fun Q => emptyLoss (One.rest i j) (Q 0)+(Q 0 i ∅-Q 0 j ∅)^2+
      (1-(Q 0 i ∅+Q 0 j ∅))) (fun _ => _) (by unfold emptyLoss; fun_prop)
      continuous_const (fun n => (u n).gap)
  · exact pass (fun Q => emptyLoss (One.rest i j) (Q 0)+(Q 0 i ∅-Q 0 j ∅)^2)
      (fun _ => _) (by unfold emptyLoss; fun_prop) continuous_const (fun n => (u n).diff)
  · exact pass (fun _ => _) (fun Q => emptyLoss (One.rest i j) (Q 0)+η*(ε*scale ε))
      continuous_const (by unfold emptyLoss; fun_prop) (fun n => (u n).lower)
  · intro A
    have f : Continuous (fun Q : Data r => 1-Q k i A-Q k j Aᶜ+η*emptyLoss (One.rest i j) (Q k)) :=
      by unfold emptyLoss; fun_prop
    have e : Tendsto (fun n => X n k i A) atTop (𝓝 (P k i A)) :=
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h k) i) A
    exact le_of_tendsto_of_tendsto ((cost_limit e (fun n =>
      ⟨(b n).1 k i A,(b n).2 k i A⟩) ε).div_const _) ((f.tendsto P).comp h)
      (Eventually.of_forall fun n => (u n).cells A)
  intro A a m hm
  exact pass (fun Q => (max (Q k i A+Q k j (insert a A)ᶜ-1) 0)^2*
      (Q k m {a}-emptyLoss (One.rest i j) (Q k)))
    (fun Q => 120*(2/α^2*ε)*(minor (Q k i A)+minor (Q k j (insert a A)ᶜ)))
    (by unfold emptyLoss; fun_prop) (by unfold minor; fun_prop) (fun n => (u n).tests A a m hm)

theorem profile_estimates (hr : 3 ≤ r) (ha : 0 < α) (a : α ≤ 1/2) (v : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {p : Fin r → ℝ} {i j : Fin r} {P : Data r},
      Parameters p → i ≠ j → p j = 1-p i+ε → 1-p i ∈ Set.Icc α (1/2:ℝ) →
      Admissible p 1 P → root P = M p 1 → ∃ k, Estimates α ε η p i j P k := by
  filter_upwards [actual_estimates hr ha a v,self_mem_nhdsWithin] with ε g ep
  intro p i j P hp ne e hx h m
  obtain ⟨X,b,t⟩ := (limits hp 1 P).mp h
  have y := ((root_cont r).tendsto P |>.comp t).eventually
    (lt_mem_nhds (show M p 1-ε < root P by rw [m]; exact sub_lt_self _ ep))
  let K := Fin (⌊10*scale ε⌋₊+1)
  have l : ∃ k : K, ∃ᶠ n in atTop, Estimates α ε η p i j (X n) k.val := by
    by_contra! w
    obtain ⟨n,z,f⟩ := (y.and (eventually_all.mpr w)).exists
    obtain ⟨k,u⟩ := g hp ne e hx (b n) z.le
    exact f ⟨k,Nat.lt_succ_of_le (Nat.le_floor u.size)⟩ u
  obtain ⟨k,u⟩ := l
  obtain ⟨f,z,w⟩ := exists_seq_forall_of_frequently u
  exact ⟨k.val,estimates_limit (t.comp z) (fun n => ((b (f n)).admissible hp).cube) w⟩
end Critical.TwoRow
