module
public import AsymmetricCovering.LiuKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite binary outer codes from the syndrome count. -/
@[expose] public section
namespace AsymmetricCovering.Liu
open Finset Module
open scoped Classical
noncomputable section
variable {G D : Type} [AddCommGroup G] [Fintype G] [Fintype D] [DecidableEq D]

theorem outer_one [DecidableEq G] (h2 : ∀ g : G, g + g = 0) :
    ∃ A : Finset (Finset G), A.card * Fintype.card G = 2 ^ Fintype.card G ∧
      ∀ x, ¬missed A 1 x := by
  have hall (g : G) : represented 1 id g := ⟨{g},by simp,by simp⟩
  have large : Fintype.card G < 2 * (univ.filter (represented 1 (id : G → G))).card := by
    rw [filter_true_of_mem (fun g _ => hall g),card_univ]
    have := Fintype.card_pos (α := G)
    omega
  exact ⟨code (id : G → G),(code_counts id h2 1 large).1,fun x =>
    fun hm => (missed_iff id h2 1 x).mp hm (hall _)⟩

theorem outer_from_columns (h2 : ∀ g : G, g + g = 0) (v : D → G)
    (R q : ℕ) (hq : 4 ≤ q)
    (hm : (univ.filter (fun g => ¬represented R v g)).card * q * (q-1) ≤
      Fintype.card G * (q+1)) :
    (code v).card * Fintype.card G = 2 ^ Fintype.card D ∧
      (univ.filter (missed (code v) R)).card * q * (q-1) ≤
        2 ^ Fintype.card D * (q+1) := by
  have hq' : 2*(q+1) < q*(q-1) := by
    have h : q*(q-1) + q = q*q := by rw [← Nat.mul_succ]; congr 1; omega
    nlinarith
  have large : Fintype.card G < 2 * (univ.filter (represented R v)).card := by
    have hc := card_filter_add_card_filter_not (s := univ) (represented R v)
    rw [card_univ] at hc
    by_contra! h
    have ha : Fintype.card G ≤ 2 * (univ.filter (fun g => ¬represented R v g)).card := by omega
    have he := Nat.mul_le_mul_right (q*(q-1)) ha
    have ht := Nat.mul_lt_mul_of_pos_left hq' (Fintype.card_pos (α := G))
    nlinarith
  obtain ⟨h1,h2'⟩ := code_counts v h2 R large
  refine ⟨h1,?_⟩
  rw [h2',← h1,mul_comm _ (code v).card,mul_assoc,mul_assoc,mul_assoc]
  rw [mul_assoc] at hm
  exact Nat.mul_le_mul_left _ hm

variable {K I H W : Type} [Field K] [Fintype I] [AddCommGroup H] [Fintype H] [Fintype K]
    [AddCommGroup W] [Module K W] [Fintype W] [Module.Finite K W]

theorem outer_matching (S : H → Option K → Finset I)
    (a : I → H) (ha : ∀ y j, ∑ i : S y j, a i = y)
    (hd : ∀ z j k i, i ∈ S z j → i ∈ S z k → j = k)
    {R : ℕ} (hr : 0 < R) (hc : ∀ y j, (S y j).card = R)
    (hw : finrank K W = (R - 1) * (Fintype.card H * 2) + 1)
    (hq : 4 ≤ Fintype.card K) (hk : ∀ k : K, k+k = 0) (hh : ∀ h : H, h+h = 0) :
    ∃ A : Finset (Finset (I × (H → K × K))),
      A.card * Fintype.card (H × (H → K × K) × W) =
        2 ^ Fintype.card (I × (H → K × K)) ∧
      (univ.filter (missed A R)).card * Fintype.card K * (Fintype.card K - 1) ≤
        2 ^ Fintype.card (I × (H → K × K)) * (Fintype.card K + 1) := by
  obtain ⟨v,hv⟩ := syndrome_bound S a ha hd hr hc hw
  have h2 : ∀ g : H × (H → K × K) × W, g+g = 0 := by
    rintro ⟨h,f,x⟩
    have hx : x+x = 0 := by simpa only [add_smul,one_smul,zero_smul] using congrArg (fun k : K => k • x) (hk 1)
    exact Prod.ext (hh h) (Prod.ext (funext fun i => Prod.ext (hk _) (hk _)) hx)
  exact ⟨code v,outer_from_columns h2 v R _ hq hv⟩

end
end AsymmetricCovering.Liu
