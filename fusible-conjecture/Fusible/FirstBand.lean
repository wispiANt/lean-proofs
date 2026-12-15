module

public import Fusible.IntBaseProof

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- Every fusible strictly below the first nonintegral base above 2,
translated by 1, satisfies the membership and exact height statements. -/
theorem good_first_band : ∀ s : {q : ℚ // IsFusible q}, s.val < 3073/1024 → Good s.val := by
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro lt
    have ih : IH s.val := fun t ht tl => rec ⟨t,ht⟩ tl (tl.trans lt)
    by_cases s3 : s.val < 3
    · exact (Band.below3_inv s s3).1
    have h3 : 3 ≤ s.val := le_of_not_gt s3
    have q1 : 1 ≤ s.val := by linarith
    have iv := strip_spec q1
    have b2 := Band.base_ge_two iv h3
    have fb := iv.1
    have snext : S (2:ℚ) = 2049/1024 := Theorem6.LemmaT.S_two
    have small : base s.val < S 2 := by linarith [Band.base_add_one_le iv]
    have base2 : base s.val = 2 := by
      rcases b2.eq_or_lt with eq | ge
      · exact eq.symm
      · exact ((succ_eq Band.two_limit'.1).2 _ fb ⟨ge,small⟩).elim
    by_cases sc : IsSucc s.val
    · obtain ⟨p,fp,e⟩ := sc
      have e' : s.val = S p := e
      rw [e'] at ih q1 base2 ⊢
      exact good_succ fp q1 (by rw [base2]; norm_num) ih
    · have lim : Limit s.val := ⟨s.property,by linarith,sc⟩
      apply good_of_upper s.property q1 ih
      rw [base2] at iv
      obtain ⟨a,b,split,low⟩ := IB.intBase_holds 2 s.val (idx s.val) le_rfl lim iv ih
      exact upper_of_nonHigh lim h3 ih split (by rwa [base2])

/-- The catalog membership conclusion includes the endpoint. Membership at
the endpoint uses only the already proved exact identities strictly below it. -/
theorem conj_7_1_first_band (x y q : ℚ) (n : ℕ)
    (fus_x : IsFusible x) (fus_y : IsFusible y) (lt : x < y)
    (nmem_Ioo : ∀ z, IsFusible z → z ∉ Set.Ioo x y) (bound : q ≤ 3073/1024) :
    let m := y-x
    let ℓ (n : ℕ) := y+1-m/2^n
    IsFusible q → q ∈ Set.Ico (ℓ n) (ℓ (n+1)) → IsFusible (2*q-1-x-(2-1/2^n)*m) := by
  intro m ℓ fq win
  have iv : InIv x y q n := ⟨fus_x,fus_y,lt,nmem_Ioo,win⟩
  exact membership fq iv (fun t ft tq => good_first_band ⟨t,ft⟩ (tq.trans_le bound))

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.good_first_band
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.conj_7_1_first_band
