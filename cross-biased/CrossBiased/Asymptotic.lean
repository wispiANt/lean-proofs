module

public import CrossBiased.Optimize
public import CrossBiased.Main

@[expose] public section

open Filter Topology Real
namespace CrossBiased

theorem optimal_choice {t : ℕ} (ht : 2 ≤ t) :
    ∃ l r s : ℕ → ℕ, ∀ m, t+1 ≤ m → m%2 = (t-1)%2 →
      Eligible t l r s m ∧
      IsGreatest (unrestricted t (leftBias t m) (rightBias t m)) (prodAt t l r s m) := by
  have e (m : ℕ) : ∃ i j : ℕ, t+1 ≤ m →
      IsGreatest (unrestricted t (leftBias t m) (rightBias t m))
        (bp t (leftBias t m) (rightBias t m) i j) := by
    by_cases h : t+1 ≤ m
    · obtain ⟨a,b,c⟩ := bias_order ht (show t ≤ m by omega)
      obtain ⟨w,g⟩ := unrestricted_maximum ⟨a,a.trans b,b.trans c,c⟩ t
      obtain ⟨i,j,rfl⟩ := g.1
      exact ⟨i,j,fun _ => g⟩
    exact ⟨0,0,fun x => (h x).elim⟩
  choose i j hij using e
  refine ⟨fun m => t+i m+j m,fun m => t+j m,fun m => t+i m,?_⟩
  intro m hm hp
  have a := hij m hm
  have g : IsGreatest (unrestricted t (leftBias t m) (rightBias t m))
      (tail (t+i m+j m) (leftBias t m) (t+j m)*tail (t+i m+j m) (rightBias t m) (t+i m)) := by
    rw [tail_H _ _ _ (by omega),tail_H _ _ _ (by omega),
      show t+i m+j m-(t+j m) = i m by omega,show t+i m+j m-(t+i m) = j m by omega]
    exact a
  exact ⟨⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,g.2 (benchmark_mem ht hm hp)⟩,g⟩

theorem asymptotic_example : AsymptoticExample := by
  intro t ht ε hε
  obtain ⟨l,r,s,h⟩ := optimal_choice ht
  let P (m : ℕ) := m%2 = (t-1)%2 →
    let p := leftBias t m
    let q := rightBias t m
    let W := score p q (witness m t)
    Domain (m+2) t p q ∧ Cross t (witness m t) ∧
    ∃ b, IsGreatest (unrestricted t p q) b ∧ b < W ∧ |(m:ℝ)*(W-b)-1/(8*π)| < ε
  suffices ∀ᶠ m in atTop, P m from eventually_atTop.1 this
  by_contra hn
  haveI := frequently_iff_neBot.mp (not_eventually.mp hn)
  let U := Ultrafilter.of (atTop ⊓ 𝓟 {m | ¬P m})
  have hu : (U : Filter ℕ) ≤ atTop ⊓ 𝓟 {m | ¬P m} := Ultrafilter.of_le _
  have hm : Tendsto id (U : Filter ℕ) atTop := tendsto_id.mono_right (hu.trans inf_le_left)
  have bad : ∀ᶠ m in U, ¬P m := le_principal_iff.mp (hu.trans inf_le_right)
  have hp : ∀ᶠ m in U, m%2 = (t-1)%2 :=
    bad.mono fun _ a => by by_contra b; exact a (fun c => (b c).elim)
  have eh : ∀ᶠ m in U, t+1 ≤ m := hm.eventually (eventually_ge_atTop _)
  have he : ∀ᶠ m in U, Eligible t l r s m :=
    (eh.and hp).mono fun m e => (h m e.1 e.2).1
  have lim : Tendsto (fun m : ℕ =>
      (m:ℝ)*(score (leftBias t m) (rightBias t m) (witness m t)-prodAt t l r s m))
      U (𝓝 (1/(8*π))) := by
    have e := ((benchmark_gap ht).comp hm).sub (optimal_limit ht hm hp he)
    rw [sub_zero] at e
    refine e.congr' (Eventually.of_forall fun m => ?_)
    simp only [Function.comp_apply,id_eq]
    ring
  obtain ⟨m,⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := ((((eh.and hp).and bad).and
    (lim.eventually (lt_mem_nhds (by positivity : (0:ℝ)<1/(8*π))))).and
    (Metric.tendsto_nhds.mp lim ε hε)).exists
  apply c
  intro _
  refine ⟨bias_domain ht (by omega),witness_cross m t (by omega) b,
    prodAt t l r s m,(h m a b).2,?_,?_⟩
  · exact sub_pos.mp (pos_of_mul_pos_right d (Nat.cast_nonneg _))
  · rwa [Real.dist_eq] at e

end CrossBiased
