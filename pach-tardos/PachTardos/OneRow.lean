module

public import PachTardos.FreeBits

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}
variable {J E F : Finset (Fin n)} {u w : Word b} {r s : ℕ}

def Round (t : ℕ) (A : Row b) :=
  ∃ r I z, wins (prob b) t r ∧ best (prob b) I (t+2*r) ∧ A = ball I z r

lemma stable_round (hb : valid b) (ht : 2 ≤ t) (hw : wins (prob b) t s)
    (h : agree t A A) (hs : Stable z A) :
    (A.card : ℝ) ≤ Q b * G (prob b) t s ∧
      ((A.card : ℝ) = Q b * G (prob b) t s → Round t A) := by
  have hc := records_cross hs h
  have hp := prob_capped hb
  have hq := q_pos hb.2
  have h1 : (A.card : ℝ) ≤ (lift z (records z A)).card := by exact_mod_cast card_le_card sub_lift
  have h2 := mul_le_mul_of_nonneg_left (single_bound hp ht hw hc) hq.le
  rw [← card_lift hb.2 z] at h2
  refine ⟨h1.trans h2,fun he => ?_⟩
  have hv := le_antisymm h2 (he.ge.trans h1)
  have ha : A = lift z (records z A) :=
    eq_of_subset_of_card_le sub_lift (by exact_mod_cast (hv.trans he.symm).le)
  rw [card_lift hb.2 z] at hv
  obtain ⟨r,I,hr,hI,he'⟩ := single_model hp ht hw hc (mul_left_cancel₀ hq.ne' hv)
  exact ⟨r,I,z,hr,hI,by rw [ball_eq,ha,he']⟩

lemma rounds (hb : valid b) (ht : 2 ≤ t) (hw : wins (prob b) t s) (h : agree t A A) :
    (A.card : ℝ) ≤ Q b * G (prob b) t s ∧
      ((A.card : ℝ) = Q b * G (prob b) t s → Round t A) := by
  refine W.induction (center hb.2)
    (fun X Y => X = Y → (X.card : ℝ) ≤ Q b * G (prob b) t s ∧
      ((X.card : ℝ) = Q b * G (prob b) t s → Round t X)) ?_ ?_ h rfl
  · rintro X _ hc hs _ rfl
    exact stable_round hb ht hw hc hs
  rintro X _ hc i a _ ih rfl
  specialize ih rfl
  rw [card_compress] at ih
  refine ⟨ih.1,fun he => ?_⟩
  obtain ⟨r,I,z,hr,hI,hx⟩ := ih.2 he
  obtain ⟨v,hv⟩ := reverse_same hb ht hr hI hc hx
  exact ⟨r,I,v,hr,hI,hv⟩

lemma round_value (hb : valid b) (hw : wins (prob b) t s) (ha : Round t A) :
    agree t A A ∧ (A.card : ℝ) = Q b * G (prob b) t s := by
  obtain ⟨r,I,z,hr,hI,rfl⟩ := ha
  obtain ⟨hc,he⟩ := single_cut (A := cut I r) (prob_capped hb) hw ⟨r,I,hr,hI,rfl⟩
  rw [ball_eq,card_lift hb.2,he]
  exact ⟨lift_agree hc z,rfl⟩

lemma one_row_star (hb : valid b) (hi : top (prob b) i) (X : Row b) :
    (agree 1 X X ∧ (X.card : ℝ) = Q b * prob b i) ↔ wordOne X X := by
  have he := (word_one hb hi).2 X X
  rw [← he]
  have hv : Q b ^ 2 / (b i : ℝ)^2 = (Q b * prob b i)^2 := by
    rw [mul_pow,prob,div_pow,one_pow,mul_one_div]
  rw [hv]
  have hp := mul_pos (q_pos hb.2) ((prob_capped hb).2 i).1
  have hn : 0 ≤ (X.card : ℝ) := Nat.cast_nonneg _
  exact and_congr_right fun _ => ⟨by intro h; rw [h,sq],fun h => by nlinarith⟩
end PT.W

namespace PT
open W
theorem oneRow_proof : OneRow := by
  intro n b t hb ht hn
  have hp := prob_capped hb
  refine ⟨wins_exists _ hn,fun s hw => ?_⟩
  dsimp only
  rcases ht.eq_or_lt with e | ht
  · subst t
    obtain ⟨j,hj⟩ := top_exists hp hn
    have hv := ((oneFamily_proof _ 1 hp le_rfl hn).2.1 _ hw).2.2 rfl j hj
    simp only [hv,if_true]
    refine ⟨⟨?_,?_⟩,one_row_star hb hj⟩
    · have hh := round_value hb hw (A := ball _ (center hb.2) s)
        ⟨s,_,_,hw,first_best hp.1 hw.1,rfl⟩
      rw [hv] at hh
      exact ⟨_,hh⟩
    rintro v ⟨X,hX,rfl⟩
    have hh := one_bound hb hj hX
    unfold value at hh
    rw [← mul_pow] at hh
    nlinarith [mul_pos (q_pos hb.2) (hp.2 j).1]
  simp only [if_neg (show t ≠ 1 by omega)]
  refine ⟨⟨⟨_,round_value hb hw ⟨s,_,center hb.2,hw,first_best hp.1 hw.1,rfl⟩⟩,?_⟩,
    fun X => ⟨fun h => (rounds hb ht hw h.1).2 h.2,round_value hb hw⟩⟩
  rintro v ⟨X,hX,rfl⟩
  exact (rounds hb ht hw hX).1
end PT
