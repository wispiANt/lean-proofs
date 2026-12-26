module

public import LST.FiniteOdd

@[expose] public section

namespace LST
open Finset
variable {n t i j : ℕ} {p z v : ℝ} {A B : Family n}

theorem Entry.symm (h : Entry t p v A B) : Entry t p v B A := by
  rcases h with ⟨k,e,I,g,a,b⟩|⟨k,hk,hn,ev,he⟩
  · exact .inl ⟨k,e,I,g,b,a⟩
  · exact .inr ⟨k,hk,hn,ev,he.symm⟩

theorem Bound.symm (h : Bound t p v A B) : Bound t p v B A := by
  unfold Bound
  rw [mul_comm]
  exact ⟨h.1,fun e => (h.2 e).symm⟩

theorem D_mass (p : ℝ) (hi : i ≤ n) : μ p (D n i) = H p n i := threshold_mass p hi

theorem D_cross (hn : n = t+i+j) : Cross t (D n i) (D n j) := by
  intro a ha b hb
  have h1 := mem_threshold.mp (show a ∈ threshold n (n-i) from ha)
  have h2 := mem_threshold.mp (show b ∈ threshold n (n-j) from hb)
  have h3 : (a ∪ b).card ≤ n := by simpa using (a ∪ b).card_le_univ
  have := card_union_add_card_inter a b
  omega

theorem block_exists (hn : t+2*i ≤ n) : ∃ I : Point n, I.card = t+2*i := by
  obtain ⟨I,_,_,e⟩ := exists_subsuperset_card_eq (empty_subset (univ : Point n))
    (show (∅ : Point n).card ≤ t+2*i by simp) (by simpa)
  exact ⟨I,e⟩

theorem Listed.realize (h : Listed n t p v) : ∃ A B : Family n, Cross t A B ∧ μ p A * μ p B = v := by
  rcases h with ⟨i,hi,rfl⟩|⟨i,hi,hn,rfl⟩
  · obtain ⟨I,hI⟩ := block_exists hi
    exact ⟨_,_,block_cross hI,by rw [block_measure p hI,sq]⟩
  · exact ⟨_,_,D_cross (by omega : n = t+(i-1)+i),by rw [D_mass p (by omega),D_mass p (by omega)]⟩

theorem Listed.pos (h : Listed n t p v) (hp : 0 < p) (hq : p < 1) : 0 < v := by
  rcases h with ⟨i,_,rfl⟩|⟨i,hi,hn,rfl⟩
  · exact pow_pos (G_pos hp hq t i) _
  · exact mul_pos (H_pos hp hq (by omega : i-1 ≤ n)) (H_pos hp hq (by omega : i ≤ n))

theorem Entry.value (h : Entry t p v A B) : μ p A * μ p B = v := by
  rcases h with ⟨i,rfl,I,hI,rfl,rfl⟩|⟨i,hi,hn,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · rw [block_measure p hI,sq]
  · rw [D_mass p (by omega),D_mass p (by omega)]
  · rw [D_mass p (by omega),D_mass p (by omega),mul_comm]

namespace Law
variable (h : Law t p z)
include h

theorem winner (hi : z < eta t i) : p < 1/2 ∧ ∃ j ≤ i, Wins p t j := by
  have ht := h.size
  have hz : z < 1 := hi.trans (h.eu _)
  have hq : p < 1/2 := by linarith only [h.odds,mul_lt_mul_of_pos_right hz (sub_pos.mpr h.unit)]
  have e (k : ℕ) : z < eta t k ↔ p*(t+2*(k:ℝ)+1) < k+1 := by
    have ht' : 0 < (t:ℝ) := zero_lt_one.trans h.tp
    rw [eta,lt_div_iff₀ (by positivity),← mul_lt_mul_iff_right₀ (sub_pos.mpr h.unit)]
    constructor <;> intro f <;> linarith only [f,congrArg (fun x => x*((t:ℝ)+k)) h.odds]
  refine ⟨hq,?_⟩
  induction i with
  | zero =>
    refine ⟨0,le_rfl,?_,((e _).mp hi).le⟩
    simp
    exact mul_nonneg h.pos.le (by linarith [h.tp])
  | succ i ih =>
    by_cases he : z < eta t i
    · obtain ⟨j,hj,hj'⟩ := ih he
      exact ⟨j,by omega,hj'⟩
    rw [e,not_lt] at he
    refine ⟨i+1,le_rfl,?_,((e _).mp hi).le⟩
    push_cast
    linarith

theorem select (hn : t ≤ n) :
    ∃ v, Listed n t p v ∧ ∀ A B : Family n, Partners t A B → μ p A ≤ μ p B → Bound t p v A B := by
  have ht := h.size
  let i := (n-t)/2
  have hm : n = t+2*i ∨ n = t+2*i+1 := by unfold i;omega
  rcases lt_or_ge z (eta t i) with hi|hi
  · obtain ⟨hq,j,hj,hw⟩ := h.winner hi
    refine ⟨G p t j^2,.inl ⟨j,by omega,rfl⟩,fun A B hc _ => ?_⟩
    have e := lee_siggers_tokushige_proof.1 n t j p (by omega) h.pos hq hw A B hc.cross
    refine ⟨e.1,fun eq => ?_⟩
    obtain ⟨k,hk,ek⟩ := e.2.mp eq
    exact .inl ⟨k,by rw [(wins_eq h.pos hq (by omega) hw).mpr hk],ek⟩
  rcases hm with hm|hm
  · refine ⟨G p t i^2,.inl ⟨i,by omega,rfl⟩,fun A B hc ho => ?_⟩
    have e := h.even_product hm hi hc ho
    exact ⟨e.1,fun eq => .inl ⟨i,rfl,e.2 eq⟩⟩
  · refine ⟨oddValue p t n i,?_,fun _ _ hc ho => h.odd_product hm hi hc ho⟩
    unfold oddValue
    rcases le_total (H p n i * H p n (i+1)) (G p t i ^2) with e|e
    · exact .inl ⟨i,by omega,max_eq_right e⟩
    · exact .inr ⟨i+1,by omega,by omega,max_eq_left e⟩
end Law
end LST
