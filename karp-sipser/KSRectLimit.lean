module

public import KSRectRare
public import KSApprox

@[expose] public section

/-! Rarity in either orientation, and the event reduction needed for
the final concentration argument. -/
namespace KSRect
open KS KSScalar KSRandom KSAttachment KSLocal Filter
open scoped Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {c δ ε : ℝ} {K t n : ℕ}

def trans (V : Type) : (V × V) ↪ (V × V) :=
  ⟨Prod.swap,Prod.swap_injective⟩

theorem transpose (p : ℝ) (P : (V → V → Prop) → Prop) :
    mass p (fun z => P (rev (edges z))) = mass p (fun z => P (edges z)) := by
  have h (s : Finset (V × V)) : rev (edges s) = edges (proj (trans V) s) := by
    funext i j
    unfold rev edges proj
    rw [Finset.mem_filter]
    exact propext ⟨fun e => ⟨Finset.mem_univ _,e⟩,fun h => h.2⟩
  rw [← avg_ind,← avg_ind]
  simp_rw [h]
  exact proj_avg p (trans V) (fun s => ind (P (edges s)))

/-- The count comparisons required to exclude one branch. -/
def branch (c δ ε : ℝ) (n K t u : ℕ) (E : V → V → Prop) :=
  (alpha c - δ)*n ≤ (good E K t).card ∧
  (beta c - δ)*n ≤ (D (rev E)).card ∧
  ((D E).card : ℝ) - (senders E u).card ≤ ε*n

theorem failure_rare {u : ℕ} {E : V → V → Prop}
    (hv : Fintype.card V = n)
    (fail : nu E ≠ n - max (iso E) (iso (rev E)))
    (hb : branch c δ ε n K t u E ∨ branch c δ ε n K t u (rev E)) :
    rare c δ ε n K t E ∨ rare c δ ε n K t (rev E) := by
  rw [← hv] at fail
  obtain ⟨l,r⟩ := failure_forces_both E rfl fail
  rcases hb with ⟨a,b,g⟩ | ⟨a,b,g⟩
  · exact .inl (obstruction_rare l a b g)
  · exact .inr (obstruction_rare r a b g)

theorem failure_bound {u : ℕ} (hn : 0 < n) (hc : 0 ≤ c) (hcn : c < n) (hδ : 0 < δ)
    (rate : ratio c δ < 1) (se : Small c δ ε (volume K (2*t+1)))
    (hv : Fintype.card V = n) :
    mass (c/n) (fun z : Finset (V × V) =>
      nu (edges z) ≠ n - max (iso (edges z)) (iso (rev (edges z))) ∧
      (branch c δ ε n K t u (edges z) ∨ branch c δ ε n K t u (rev (edges z)))) ≤
        2 * ((2 / n * Real.exp (c*alpha c)) * moment (ratio c δ)) := by
  have hp : 0 ≤ c/n := by positivity
  have hq : c/(n:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hcn.le
  let P := rare (V := V) c δ ε n K t
  refine (cover hp hq (B := fun z => P (edges z)) ({()} : Finset Unit)
    (fun _ z => P (rev (edges z))) ?_).trans ?_
  · rintro z ⟨fail,hb⟩
    exact (failure_rare hv fail hb).imp_right fun h => ⟨(),by simp,h⟩
  rw [Finset.sum_singleton,transpose,two_mul]
  have b := rare_bound hn hc hcn hδ rate se hv
  exact add_le_add b b

theorem rare_tendsto (hc : 0 ≤ c) (hδ : 0 < δ)
    (rate : ratio c δ < 1) (se : Small c δ ε (volume K (2*t+1))) :
    Tendsto (fun n : ℕ => mass (c/n) (fun z : Finset (Fin n × Fin n) =>
      rare c δ ε n K t (edges z))) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (2/n * Real.exp (c*alpha c)) * moment (ratio c δ))
      atTop (𝓝 0) := by
    simpa using ((KSApprox.tendsto_rate 2).mul_const (Real.exp (c*alpha c))).mul_const
      (moment (ratio c δ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
  · filter_upwards [KSApprox.eventually_valid c] with n hn
    apply nonneg_mass_local
    · positivity
    · exact (div_le_one (Nat.cast_pos.mpr hn.1)).mpr hn.2
  · filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop c)] with n hn hcn
    exact rare_bound hn hc hcn hδ rate se (Fintype.card_fin n)
where
  nonneg_mass_local {W : Type} [Fintype W] [DecidableEq W] {p : ℝ}
      (hp : 0 ≤ p) (hq : p ≤ 1) {P : Finset W → Prop} : 0 ≤ mass p P := by
    rw [← avg_ind]
    simpa only [avg_const] using avg_mono hp hq (f := fun _ => 0)
      (g := fun z => ind (P z)) (fun z => (ind_bounds _).1)

#print axioms failure_bound
#print axioms rare_tendsto
end
end KSRect
