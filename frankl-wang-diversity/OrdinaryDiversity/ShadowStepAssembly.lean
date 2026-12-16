module

public import OrdinaryDiversity.ShadowStepPoints
public import OrdinaryDiversity.ShadowStepSpectrum
public import OrdinaryDiversity.IncGram
public import OrdinaryDiversity.MachineInput

@[expose] public section

open Finset Matrix
namespace FranklWang.Slice
variable {α : Type} [DecidableEq α] [Fintype α] {k m : ℕ} {f : ℕ → Vec α k} {v : Vec α k}
variable {b δ R : ℝ} {h : α → ℝ}

theorem point_total (v : Vec α k) :
    ∑ i, v ⬝ᵥ point k i = (k:ℝ)*∑ A, v A := by
  unfold dotProduct
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro A _
  rw [← mul_sum]
  have e : ∑ i, point k i A = (k:ℝ) := by
    simp [point,containsVec_apply]
  rw [e,mul_comm]

theorem centered_total (hm : Fintype.card α = m)
    (hk : 1 ≤ k) (hn : k < m)
    (hv : ∑ A, v A = b*m.choose k)
    (hh : ∀ i, v ⬝ᵥ point k i = (b+(1-(k:ℝ)/m)*h i)*(m-1).choose (k-1)) :
    ∑ i, h i = 0 := by
  have e := point_total v
  simp_rw [hh] at e
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,hm,← mul_sum,hv,
    choose_one hk hn.le] at e
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hn' : (k:ℝ) < m := by exact_mod_cast hn
  have hm' := hk'.trans hn'
  have hc : 0 < (m.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hn.le
  have he : 0 < 1-(k:ℝ)/m := sub_pos.mpr ((div_lt_one hm').mpr hn')
  apply mul_left_cancel₀ (show (1-(k:ℝ)/m) * ((k:ℝ)/m*m.choose k) ≠ 0 by positivity)
  have eq : (m:ℝ)*b*((k:ℝ)/m*m.choose k) = k*(b*m.choose k) := by field_simp
  linarith only [e,eq]

theorem layer_energy (hm : Fintype.card α = m) (hk : 4 ≤ k) (hn : 2*k ≤ m)
    (hv : ∑ A, v A = b*m.choose k)
    (hh : ∀ i, v ⬝ᵥ point k i = (b+(1-(k:ℝ)/m)*h i)*(m-1).choose (k-1))
    (hv' : ∀ A, v A = 0 ∨ v A = 1)
    (hd : ∀ A B : Rank α k, Disjoint A.val B.val → v A * v B = 0)
    (hlap : moment v v - moment (avg (k+1) v) (avg (k+1) v) = δ-R) :
    ShadowStep.energy (((m:ℝ)-k-1)*(m-k-2)/(k:ℝ)^2)
      (((k:ℝ)-1)*(3*m-k-4)/(k*((m:ℝ)-k))) b ≤
    ((k:ℝ)^2-1)/k*(δ-R)+((m:ℝ)-1)*(m-2)*(m-3)/(m:ℝ)^3*∑ i, (h i)^2 := by
  obtain ⟨f,hf,hs⟩ := decompose v
  have hh0 := centered_total hm (by omega) (by omega) hv hh
  have hw := weight_one hm (by omega) (by omega) hf hs hv hh hh0
  have cp : 0 < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hvv : v ⬝ᵥ v = b*m.choose k := by
    rw [← hv,dotProduct]
    apply sum_congr rfl
    intro A _
    rcases hv' A with h|h <;> simp [h]
  have lap' := lap hf hs (by omega) (by omega)
  rw [hm,hlap] at lap'
  apply ShadowStep.spectral_estimate hk hn (fun j _ => weight_nonneg f j) _ hw _ _ lap'
  · rw [weight_zero hf hs (by omega),hm,hv,mul_div_cancel_right₀ _ cp.ne']
  · rw [weights_sum hf hs,hm,hvv,mul_div_cancel_right₀ _ cp.ne']
  · simpa only [hm] using disjoint_sum hf hs hd

variable {g : Vec α (k+1)} {c : ℝ}

theorem insert_bound (hv : ∀ A, v A = 0 ∨ v A = 1)
    (hg : ∀ B, g B = 0 ∨ g B = 1) (hvg : ∀ A B, A.val ⊆ B.val → v A ≤ g B) (i : α) :
    (∑ A, v A) - v ⬝ᵥ point k i ≤ g ⬝ᵥ point (k+1) i := by
  let L := univ.filter (fun A : Rank α k => v A = 1 ∧ i ∉ A.val)
  let U := univ.filter (fun B : Rank α (k+1) => g B = 1 ∧ i ∈ B.val)
  have hl : (∑ A, v A) - v ⬝ᵥ point k i = (#L : ℝ) := by
    rw [dotProduct,← sum_sub_distrib]
    unfold L
    rw [← sum_boole]
    apply sum_congr rfl
    intro A _
    rcases hv A with h|h <;> by_cases a : i ∈ A.val <;> simp [point,containsVec_apply,h,a]
  have hu : g ⬝ᵥ point (k+1) i = (#U : ℝ) := by
    rw [dotProduct]
    unfold U
    rw [← sum_boole]
    apply sum_congr rfl
    intro B _
    rcases hg B with h|h <;> by_cases a : i ∈ B.val <;> simp [point,containsVec_apply,h,a]
  have inc (A : Rank α k) (h : A ∈ L) : #(insert i A.val) = k+1 := by
    rw [card_insert_of_notMem (mem_filter.mp h).2.2,A.property]
  have le : #L ≤ #U := by
    let J : L → Rank α (k+1) := fun A => ⟨insert i A.val.val,inc A.val A.property⟩
    rw [← card_attach (s := L)]
    apply card_le_card_of_injOn J
    · intro A _
      have h := hvg A.val (J A) (subset_insert i _)
      have e := (mem_filter.mp A.property).2.1
      exact mem_filter.mpr ⟨mem_univ _,(hg (J A)).resolve_left (by linarith),mem_insert_self _ _⟩
    intro A _ B _ eq
    have h := congrArg (fun C : Rank α (k+1) => C.val.erase i) eq
    apply Subtype.ext
    apply Subtype.ext
    simpa [J,erase_insert (mem_filter.mp A.property).2.2,
      erase_insert (mem_filter.mp B.property).2.2] using h
  rw [hl,hu]; exact_mod_cast le

noncomputable def extension (g : Vec α (k+1)) (h : α → ℝ) (m : ℕ) (b : ℝ) (i : α) :=
  (g ⬝ᵥ point (k+1) i)/((m-1).choose k : ℝ) - (b-(k:ℝ)/m*h i)

theorem extension_nonneg (hk : 2 ≤ k) (hn : k < m)
    (hv : ∀ A, v A = 0 ∨ v A = 1) (hg : ∀ B, g B = 0 ∨ g B = 1)
    (hvg : ∀ A B, A.val ⊆ B.val → v A ≤ g B)
    (he : ∑ A, v A = b*m.choose k)
    (hh : ∀ i, v ⬝ᵥ point k i = (b+(1-(k:ℝ)/m)*h i)*(m-1).choose (k-1))
    (i : α) : 0 ≤ extension g h m b i := by
  have hle := insert_bound hv hg hvg i
  rw [he,hh,choose_one (by omega) hn.le] at hle
  have cp : 0 < ((m-1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have bin : ((m-1).choose k : ℝ) + ((m-1).choose (k-1) : ℝ) = m.choose k := by
    have e := Nat.choose_succ_succ (m-1) (k-1)
    simp only [Nat.succ_eq_add_one] at e
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega),Nat.sub_add_cancel (show 1 ≤ k by omega)] at e
    rw [add_comm]
    exact_mod_cast e.symm
  rw [choose_one (by omega) hn.le] at bin
  unfold extension
  rw [sub_nonneg,le_div_iff₀ cp]
  rw [show ((m-1).choose k:ℝ) = (m.choose k:ℝ) - k/(m:ℝ)*m.choose k from
    eq_sub_of_add_eq bin]
  linarith only [hle]

theorem extension_total (hm : Fintype.card α = m) (hn : k < m)
    (hg : ∑ A, g A = c*m.choose (k+1)) (hh : ∑ i, h i = 0) :
    ∑ i, extension g h m b i = (m:ℝ)*(c-b) := by
  unfold extension
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,hh,sum_const,nsmul_eq_mul,card_univ,hm]
  simp only [div_eq_mul_inv,← sum_mul,point_total,hg,mul_zero,sub_zero]
  have e := Nat.add_one_mul_choose_eq (m-1) k
  rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at e
  have g : (m:ℝ)*((m-1).choose k:ℝ) = (m.choose (k+1):ℝ)*(k+1:ℝ) := by exact_mod_cast e
  have cp : 0 < ((m-1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  push_cast
  field_simp
  linarith only [congrArg (fun t : ℝ => t*c) g]

open ShadowStep

omit [DecidableEq α] in
theorem pair_moment (f g : Vec α k) :
    pair univ (fun _ => 1/((Fintype.card α).choose k:ℝ)) f g = moment f g := by
  rw [pair,← mul_sum,moment,dotProduct]
  ring

omit [DecidableEq α] in
theorem self_indicator (hk : k ≤ Fintype.card α)
    (hv : ∀ A, v A = 0 ∨ v A = 1) (he : ∑ A, v A = b*(Fintype.card α).choose k) :
    moment v v = b := by
  rw [moment,div_eq_iff (by exact_mod_cast (Nat.choose_pos hk).ne'),← he,dotProduct]
  apply sum_congr rfl
  intro A _
  rcases hv A with h|h <;> simp [h]

theorem next_point (hm : Fintype.card α = m) (hn : k < m)
    (g : Vec α (k+1)) (h : α → ℝ) (b : ℝ) (i : α) :
    moment g (point (k+1) i) =
      Replay.nextProb m k * (b-Replay.prob m k*h i+extension g h m b i) := by
  have cp : 0 < ((m-1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have ct : 0 < (m.choose (k+1) : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have eq := choose_one (show 1 ≤ k+1 by omega) hn
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at eq
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  unfold moment extension Replay.prob Replay.nextProb
  rw [hm,eq]
  field_simp
  ring

end FranklWang.Slice
