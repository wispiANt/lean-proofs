module
public import PFlow
public import KarpSipserParity
@[expose] public section
namespace Joint
open KSRandom KSAttachment Par Finset
noncomputable section
variable {n b : ℕ} {M : Type} {p a L K D : ℝ}
theorem joint_bias (F : Flow n M p 3) (hp : 0 ≤ p) (hq : p ≤ 1)
    (hb : b < 2) (A bad : Board n → Prop) (ha : 0 < a) (hk : 0 ≤ K)
    (cap : ∀ s, F.rate s ≤ L*a)
    (good : ∀ s, ¬ bad s → a ≤ F.rate s ∧ ∃ S ⊆ F.marks s,
      (F.rate s - p^3*S.card)*(2/a) + p^3*S.card*(D/a^2) ≤ K ∧
      ∀ m ∈ S, (A (F.go s m) ↔ A s) ∧
        big (U.net (F.go s m)) = big (U.net s) + 1 ∧
        |F.rate (F.go s m) - F.rate s| ≤ D) :
    |mass p (fun s => A s ∧ big (U.net s) % 2 = b) - mass p A / 2| ≤
      (avg p (fun s => |F.gap s|) * (1/a) + K + (4+2*L) * mass p bad) / 4 := by
  let f := fun (s : Board n) => 2 * ind (A s ∧ big (U.net s) % 2 = b) - ind (A s)
  have val (s : Board n) : f s = ind (A s) * bit b s := by
    by_cases h : A s <;> simp [f,bit,ind,h]
  have hf (s : Board n) : |f s| ≤ 1 := by
    rw [val,abs_mul,abs_of_nonneg (ind_bounds _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ind_bounds _).2).trans (bit_le b s)
  have est (s) (h : ¬ bad s) : a ≤ F.rate s ∧ |F.both f a s| ≤ K := by
    obtain ⟨low,S,sub,r,ok⟩ := good s h
    refine ⟨low,le_trans (F.both_est (pow_nonneg hp 3) f hf ha s S sub ?_ (fun m hm => (ok m hm).2.2)) r⟩
    intro m hm
    obtain ⟨same,step,_⟩ := ok m hm
    rw [val,val,propext same,bit,bit,step]
    by_cases be : big (U.net s) % 2 = b
    · rw [ind_yes be,ind_no (show ¬ (big (U.net s) + 1) % 2 = b by omega)]; ring
    · rw [ind_no be,ind_yes (show (big (U.net s) + 1) % 2 = b by omega)]; ring
  have e := F.cancel hp hq f hf ha bad hk cap est
  unfold f at e
  rw [avg_sub,avg_mul,avg_ind,avg_ind,abs_le] at e
  rw [abs_le]
  constructor <;> linarith
#print axioms joint_bias
end
end Joint
