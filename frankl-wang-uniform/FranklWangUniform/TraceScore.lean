module

public import FranklWangUniform.CliqueShift
public import FranklWangUniform.MiddleEstimate

@[expose] public section

namespace FranklWangUniform.Local
open Finset Deletion
noncomputable section
variable {n : ℕ} {F : Family n} {Q : Finset (Fin n)} {p : EndpointParameters}

/-- Contribution of one winning trace on m coordinates. -/
def wt (p : EndpointParameters) (m j r : ℕ) : ℚ :=
  (weight (p.q-m) j r : ℚ) / p.q.choose j

def mass (p : EndpointParameters) (m j : ℕ) (F : Family n) :=
  ∑ A ∈ F, wt p m j A.card

def coeff (p : EndpointParameters) := 1 + (↑(p.d-1 : ℕ) : ℚ)/p.l

def score (p : EndpointParameters) (m : ℕ) (F : Family n) :=
  coeff p * mass p m p.l F + mass p m (p.l+1) (robust F) -
    ∑ j ∈ penaltyRanks p, penalty p j * mass p m j F

theorem full_mass (hq : Q.card = p.q) (hf : F ⊆ Q.powerset) (j : ℕ) :
    mass p Q.card j F = density Q j F := by
  have he (A : Finset (Fin n)) :
      (weight 0 j A.card : ℚ) = if A.card = j then 1 else 0 := by
    unfold weight
    by_cases h : A.card = j
    · simp [h]
    by_cases le : A.card ≤ j
    · rw [ite_eq_left le,Nat.choose_eq_zero_of_lt (by omega : 0 < j-A.card),ite_eq_right h]
      simp
    simp [le,h]
  have e : F.filter (fun A => A.card = j) = F ∩ Q.powersetCard j := by
    ext A
    simp only [mem_filter,mem_inter,mem_powersetCard]
    exact ⟨fun ⟨ha,hc⟩ => ⟨ha,mem_powerset.mp (hf ha),hc⟩,fun ⟨ha,_,hc⟩ => ⟨ha,hc⟩⟩
  simp only [mass,wt,density,hq,Nat.sub_self,he,← sum_div,sum_boole,e]

theorem full_score (hq : Q.card = p.q) (hf : F ⊆ Q.powerset) (hm : IncreasingOn Q F) :
    score p Q.card F = localScore p Q F := by
  have sub : robust F ⊆ F := filter_subset _ _
  have e : robust F ∩ Q.powersetCard (p.l+1) = cliqueLayer Q p.l F := by
    ext A
    simp only [robust,cliqueLayer,mem_filter,mem_inter]
    constructor
    · exact fun ⟨⟨_,hd⟩,ha⟩ => ⟨ha,hd⟩
    rintro ⟨ha,hd⟩
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < A.card by omega)
    exact ⟨⟨hm _ (hd v hv) _ hs (erase_subset _ _),hd⟩,ha⟩
  have eq : mass p Q.card (p.l+1) (robust F) = density Q (p.l+1) (cliqueLayer Q p.l F) := by
    rw [full_mass hq (sub.trans hf),density,e,density,inter_eq_left.mpr]
    exact filter_subset _ _
  simp only [score,eq,localScore,coeff,full_mass hq hf]

theorem reshift_score (p : EndpointParameters) (hf : F ⊆ Q.powerset)
    (hi : PairwiseIntersecting 1 F) (hm : IncreasingOn Q F) :
    ∃ G : Family n, G ⊆ Q.powerset ∧ PairwiseIntersecting 1 G ∧ IncreasingOn Q G ∧
      ShiftedIn Q G ∧ score p Q.card F ≤ score p Q.card G ∧
      (∀ a, Shifts.fixedRank Q F a → ∀ A : Finset (Fin n), A.card = a → (A ∈ G ↔ A ∈ F)) := by
  obtain ⟨G,hg,hi',hm',hs,hw,hc,hfix⟩ := Shifts.reshift_cliques hf hi hm
  refine ⟨G,hg,hi',hm',hs,?_,hfix⟩
  have he (j) : mass p Q.card j G = mass p Q.card j F := by
    simp only [mass,wt,← sum_div,← Nat.cast_sum,hw (weight (p.q-Q.card) j)]
  simp only [score,he,sub_le_sub_iff_right,add_le_add_iff_left]
  simp only [mass,wt,← sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc (weight (p.q-Q.card) (p.l+1))) (by positivity)

def portion (p : EndpointParameters) (m j r : ℕ) : ℚ :=
  (promotionCount j r (p.q-m) : ℚ) / (↑(p.q-m : ℕ) : ℚ)

theorem wt_split {m : ℕ} (hm : m < p.q) (j r : ℕ) :
    wt p (m+1) j r + wt p (m+1) j (r+1) = wt p m j r := by
  rw [wt,wt,wt,← add_div,← Nat.cast_add,show p.q-(m+1) = p.q-m-1 by omega,
    weight_split _ _ _ (by omega)]

theorem wt_present {m : ℕ} (hm : m < p.q) (j r : ℕ) :
    wt p (m+1) j (r+1) = wt p m j r * portion p m j r := by
  have hb : (↑(p.q-m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p.q-m ≠ 0)
  rw [wt,wt,portion,show p.q-(m+1) = p.q-m-1 by omega,
    ← mul_div_assoc,eq_div_iff hb,div_mul_eq_mul_div,div_mul_eq_mul_div]
  congr 1
  rw [mul_comm,mul_comm _ (↑(promotionCount _ _ _) : ℚ)]
  exact_mod_cast weight_present _ _ _ (by omega : 0 < p.q-m)

end
end FranklWangUniform.Local
