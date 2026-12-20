module
public import Multipartite.Integration
@[expose] public section
namespace Gap.Construction
open Finset Real Law Inner Outer
open scoped Classical
noncomputable section

def count (K P m N : ℕ) := K * P.choose m * N
def subsets (P Q : ℕ) := 2^(P*(Q*Q))

theorem card_supp (P m : ℕ) : Fintype.card (Supports (Fin P) m) = P.choose m := by
  simp [Supports]

theorem card_index (K P m N : ℕ) :
    Fintype.card (Index (Fin K) (Fin P) m N) = count K P m N := by
  simp [Index,count]

theorem card_subsets (P Q : ℕ) [Fact Q.Prime] :
    Fintype.card (Finset (Point (Fin P) (ZMod Q))) = subsets P Q := by
  simp [Point,subsets,ZMod.card]

theorem card_nonzero {A : Type} [Field A] [Fintype A] :
    Fintype.card {a : A // a ≠ 0} = Fintype.card A-1 := by
  rw [Fintype.card_subtype_compl (fun a : A => a = 0)]
  simp



/-- Finite lower bound with only arithmetic hypotheses. -/
theorem numeric {K P Q B m N L T k r n t a c s g : ℕ} [Fact T.Prime] [Fact Q.Prime]
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : 0 < n) (hc : 0 < c) (slack : t+L < T)
    (parts : k ≤ K + 1) (colors : B*T^2 + (P*Q)*3 ≤ r)
    (hN : 0 < N) (hm : m ≤ P) (hB : 0 < B)
    {e z q p u v R : ℝ} (he : 0 < e) (he' : e < 1/2) (hq : 1 ≤ e*Q)
    (floor : (P : ℝ) ≤ (2-e)*m)
    (floor' : (2-e)*m < (P : ℝ)+1)
    (hcut : e*m/2 ≤ c) (hmark : (s : ℝ) ≤ 3*e*m/4)
    (hsize : (g : ℝ) ≤ (2-4*e)*m*Q)
    (hz : 0 ≤ z)
    (dirs : (K : ℝ) * exp ((P : ℝ) / ((Q-1 : ℕ) : ℝ) * (exp z - 1) - z*(e*m/4)) < 1)
    (hq' : 0 ≤ q)
    (rare : exp ((2*m : ℝ) / Q * (exp q - 1) - q*(e*m/2)) ≤ p)
    (samples : ((K * P.choose m * subsets P Q : ℕ) : ℝ) * exp (-(N * e^P)) +
      subsets P Q * ((count K P m N : ℝ)^L * p^L) < 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v)
    (mean : ((m * Q : ℕ) : ℝ) / B ≤ (1-u)*t)
    (lossW : ((m * Q : ℕ) : ℝ) * (4*a / (B : ℝ)) * (exp v-1) - v*(e*m*Q) ≤ -R)
    (lossM : (s : ℝ) * (4*a / (B : ℝ)) * (exp v-1) - v*(s-(c : ℝ)) ≤ -R)
    (bucket : ((count K P m N + Q : ℕ) : ℝ) *
        ((2:ℝ)^B * exp (-(u^2*((t:ℝ)*a))/2)) +
      ((count K P m N + count K P m N * (count K P m N + Q) : ℕ) : ℝ) *
        ((2:ℝ)^B * exp (-R)) < 1)
    {τ η h : ℝ} (hτ : 0 < τ) (hη : 0 ≤ η) (hη' : η ≤ 1) (hτ' : τ ≤ T)
    (hh : h + τ + L ≤ T) (hh' : 0 ≤ h) (hg : 0 < g)
    (meanB : ∀ j : ℕ, h < j → t * (((j : ℝ)+L)/τ) ≤ (1-η)*j)
    (round : ((n : ℝ) / τ) / g + ((count K P m N + Q : ℕ) : ℝ) *
      (2^B * (((T : ℝ)+1) * exp (-(η^2*h)/2))^(a+1)) < 1) :
    ∃ G : Graph k r, G.Spanning ∧ n ≤ G.cost := by
  let : Nonempty (Fin B) := ⟨⟨0,hB⟩⟩
  refine construct (I := Fin K) (P := Fin P) (F := ZMod Q) (B := Fin B)
    (g := g) (m := m) (a := a) (p := p) (R := R) hk hr hn hc slack ?_ ?_ hN ?_
    he he' ?_ ?_ ?_ hcut hmark ?_ hz ?_ hq' ?_ ?_ hu hu' hv ?_ ?_ ?_ ?_ ?_
  · simpa using parts
  · simpa [ZMod.card] using colors
  · simpa using hm
  · simpa [ZMod.card] using hq
  · simpa using floor
  · simpa using floor'
  · simpa [ZMod.card] using hsize
  · simpa only [Fintype.card_fin,card_nonzero,ZMod.card] using dirs
  · simpa [ZMod.card] using rare
  · rw [Fintype.card_prod, Fintype.card_prod, card_supp,card_subsets,card_index,
      Fintype.card_fin,Fintype.card_fin]
    exact samples
  · simpa [ZMod.card] using mean
  · simpa [ZMod.card] using lossW
  · simpa using lossM
  · simp only [Checks,Fintype.card_sum,card_supp,Fintype.card_prod,ZMod.card,Fintype.card_fin]
    exact bucket
  · apply rounding hτ hη hη' hτ' hh hh' (by omega) hg meanB
    rw [Fintype.card_sum,card_index,ZMod.card,Fintype.card_fin]
    exact round

end
end Gap.Construction
