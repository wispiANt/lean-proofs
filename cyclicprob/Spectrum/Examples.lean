module
public import Spectrum.Interface
public import Spectrum.Family

@[expose] public section
namespace Spectrum
open CyclicProbability Filter Topology

theorem positive : ∀ x ∈ values, 0 < x := by
  rintro _ ⟨G, g, f, rfl⟩
  exact_mod_cast cyclicProb_pos G

def abelian (m : ℕ) : Set ℝ := {x | ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G),
    m.Coprime (Fintype.card G) ∧ (cyclicProb G : ℝ) = x}

theorem rich_of_subset {k : ℕ} {S T : Set ℝ} (h : Rich k S) (hst : S ⊆ T) : Rich k T := by
  induction k generalizing S T with
  | zero =>
    obtain ⟨x,hx,hp⟩ := h
    exact ⟨x,hst hx,hp⟩
  | succ k ih =>
    obtain ⟨f,b,hb,hf,ht,hr⟩ := h
    exact ⟨f,b,hb,hf,ht,ih hr fun _ hx i => hst (hx i)⟩

theorem rich_abelian (k m : ℕ) (hm : 0 < m) : Rich k (abelian m) := by
  induction k generalizing m with
  | zero =>
    refine ⟨_, ⟨Multiplicative (ZMod 1), inferInstance, inferInstance, by simp, rfl⟩, ?_⟩
    exact_mod_cast cyclicProb_pos _
  | succ k ih =>
    obtain ⟨p,hmp,hp⟩ := Nat.exists_infinite_primes (m+1)
    have : NeZero p := ⟨hp.ne_zero⟩
    have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have hp0 : (0:ℝ) < p := by positivity
    have hc := (hp.coprime_iff_not_dvd.mpr (show ¬p ∣ m from
      fun h => by have := Nat.le_of_dvd hm h; omega))
    let f := fun a : ℕ => 1 / (p : ℝ) + (p - 1 : ℝ) / (p : ℝ)^(2*a+1)
    refine ⟨f,1 / p, by positivity, ?_, ?_, rich_of_subset (ih (m*p) (Nat.mul_pos hm hp.pos)) ?_⟩
    · intro i j hij
      exact add_lt_add_right (div_lt_div_of_pos_left (by linarith) (by positivity)
        (pow_lt_pow_right₀ hp1 (show 2*i+1 < 2*j+1 by omega))) _
    · have hl := (tendsto_pow_atTop_atTop_of_one_lt hp1).comp
        (show Tendsto (fun i : ℕ => 2*i+1) atTop atTop from
          tendsto_atTop_mono (fun i => by dsimp; omega) tendsto_id)
      simpa [f, Function.comp_def] using
        (tendsto_const_nhds (x := 1 / (p:ℝ))).add (hl.const_div_atTop (p-1 : ℝ))
    · rintro _ ⟨G,g,fg,hG,rfl⟩ i
      let A := Multiplicative (ZMod (p^i))
      let B := Multiplicative (ZMod p)
      have ha : Fintype.card A = p^i := by simp [A]
      have hb : Fintype.card B = p := by simp [B]
      obtain ⟨hmG,hpG⟩ := Nat.coprime_mul_iff_left.mp hG
      refine ⟨(A × B) × G, inferInstance, inferInstance, ?_, ?_⟩
      · rw [Fintype.card_prod, Fintype.card_prod, ha, hb]
        exact ((hc.symm.pow_right i).mul_right hc.symm).mul_right hmG
      · have hcG : (Fintype.card (A × B)).Coprime (Fintype.card G) := by
          rw [Fintype.card_prod, ha, hb]
          exact (hpG.pow_left i).mul_left hpG
        rw [cyclicProb_prod_of_coprime hcG, Rat.cast_mul, family hp i A B ha hb]

theorem rich (k : ℕ) : Rich k values := by
  apply rich_of_subset (rich_abelian k 1 one_pos)
  rintro _ ⟨G,g,f,_,rfl⟩
  exact ⟨G,inferInstance,f,rfl⟩

end Spectrum
