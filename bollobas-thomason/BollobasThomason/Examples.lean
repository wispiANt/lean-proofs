module

public import BollobasThomason.Main

@[expose] public section
noncomputable section
open Finset
namespace BollobasThomason
variable {V : Type*} [DecidableEq V] [Fintype V]

omit [Fintype V] in
lemma through (S : Finset V) (x : V) (hx : x ∈ S) (r : ℕ) :
    ((S.powersetCard (r+1)).filter (x ∈ ·)).card = (S.card - 1).choose r := by
  rw [← card_erase_of_mem hx, ← card_powersetCard]
  refine card_bij' (fun a _ => a.erase x) (fun a _ => insert x a) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter,mem_powersetCard] at ha
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ ha.1.1,
      by rw [card_erase_of_mem ha.2, ha.1.2]; simp⟩
  · intro a ha
    obtain ⟨sub,eq⟩ := mem_powersetCard.mp ha
    have n : x ∉ a := fun h => notMem_erase _ _ (sub h)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hx (sub.trans (erase_subset _ _)), by rw [card_insert_of_notMem n,eq]⟩,
      mem_insert_self _ _⟩
  · exact fun a ha => insert_erase (mem_filter.mp ha).2
  · intro a ha
    exact erase_insert (fun h => notMem_erase _ _ ((mem_powersetCard.mp ha).1 h))

omit [Fintype V] in
lemma simple_count (K : Finset (Finset V)) (B : Finset V) :
    count (fun i : ↥K => i.val) B = (K.filter (fun a => ¬Disjoint a B)).card := by
  unfold count
  rw [card_filter, card_filter]
  exact (sum_subtype K (fun _ => Iff.rfl) (fun a => if ¬Disjoint a B then 1 else 0)).symm

lemma small_part {r : ℕ} (c : V → Fin r) (S : Finset V) (h : S.card < 2*r) :
    ∃ j, (S ∩ part c j).card ≤ 1 := by
  by_contra! hn
  have t := sum_le_sum (s := univ) (fun j (_ : j ∈ univ) =>
    show 2 ≤ (S.filter fun x => c x = j).card from by
      have e : S ∩ part c j = S.filter fun x => c x = j := by ext; simp [part]
      rw [← e]; exact hn j)
  rw [sum_card_fiberwise_eq_card_filter] at t
  simp at t
  omega

theorem sharpness : Sharpness := by
  intro r hr K
  have sz : K.card = (2*r-1).choose r := by simp [K,complete]
  have hp : 0 < K.card := sz.symm ▸ Nat.choose_pos (by omega)
  refine ⟨sz,hp,by simpa using conjecture r (fun i : ↥K => i.val) hr (by simpa using hp) (fun i => (mem_powersetCard.mp i.property).2), ?_⟩
  intro c
  obtain ⟨j,hj⟩ := small_part c univ (by simp; omega)
  rw [univ_inter] at hj
  refine ⟨j,?_⟩
  rw [simple_count,sz]
  rcases (part c j).eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  have eq : part c j = {x} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
    (by simpa using hj) |>.symm
  rw [eq]
  simp only [disjoint_singleton_right, not_not]
  have a := through univ x (mem_univ _) (r-1)
  rw [Nat.sub_add_cancel hr,card_univ,Fintype.card_fin] at a
  change (2*r-1) * ((univ.powersetCard r).filter (x ∈ ·)).card ≤ _
  rw [a]
  have b := Nat.add_one_mul_choose_eq (2*r-1-1) (r-1)
  rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel hr,mul_comm (Nat.choose _ _) r] at b
  exact b.le

lemma star_size (N : ℕ) : (star N).card = N.choose 2 := by
  simpa [star] using through univ (none : Option (Fin N)) (mem_univ _) 2

lemma missed {N : ℕ} (B : Finset (Option (Fin N))) (hn : none ∉ B) :
    count (fun e : ↥(star N) => e.val) B + (N - B.card).choose 2 = (star N).card := by
  have eq : ((star N).filter (fun a => Disjoint a B)) =
      (((univ \ B).powersetCard 3).filter (none ∈ ·)) := by
    ext a
    simp [star, mem_powersetCard, subset_sdiff, and_assoc, and_comm]
  have h := through (univ \ B) none (by simp [hn]) 2
  rw [card_sdiff_of_subset (subset_univ B),card_univ,Fintype.card_option,Fintype.card_fin,
    show N + 1 - B.card - 1 = N - B.card by omega] at h
  rw [simple_count, ← h, ← eq, add_comm]
  exact card_filter_add_card_filter_not _

lemma choose_cast {n : ℕ} (h : 1 ≤ n) :
    2 * (n.choose 2 : ℝ) = (n : ℝ) * (n - 1) := by
  have a := congrArg (Nat.cast : ℕ → ℝ) (Nat.two_mul_choose_two n)
  simpa [Nat.cast_sub h] using a

theorem starEstimate : StarEstimate := by
  intro N hN S
  refine ⟨star_size N, fun c => ?_⟩
  let T := univ.erase (c none)
  have sz : T.card = 3 := by simp [T]
  have sum : (∑ j ∈ T, (part c j).card) ≤ N := by
    unfold part
    rw [sum_card_fiberwise_eq_card_filter]
    have s : (univ.filter fun i => c i ∈ T) ⊆ univ.erase none := by
      intro i hi
      exact mem_erase.mpr ⟨by rintro rfl; simpa [T] using (mem_filter.mp hi).2,mem_univ _⟩
    simpa using card_le_card s
  obtain ⟨j,hj,small⟩ : ∃ j ∈ T, 3 * (part c j).card ≤ N := by
    by_contra! no
    have a := sum_lt_sum_of_nonempty (card_pos.mp (by omega : 0 < T.card)) no
    rw [sum_const,smul_eq_mul,sz,← mul_sum] at a
    omega
  have ne := (mem_erase.mp hj).1.symm
  refine ⟨j,ne,?_⟩
  have a := missed (part c j) (by simp [part,ne])
  have b := choose_cast (n := N - (part c j).card) (by omega)
  rw [Nat.cast_sub (by omega)] at b
  have d := choose_cast (n := N) (by omega)
  rw [← star_size] at d
  have p : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have q : 3 * ((part c j).card : ℝ) ≤ N := by exact_mod_cast small
  have eq : (count (fun e : ↥S => e.val) (part c j) : ℝ) +
      ((N - (part c j).card).choose 2 : ℝ) = S.card := by exact_mod_cast a
  have r : (S.card : ℝ) / (N - 1 : ℝ) = N / 2 := by
    apply (div_eq_iff (by linarith : (N : ℝ)-1 ≠ 0)).mpr
    change 2 * (S.card : ℝ) = _ at d
    linarith
  rw [add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
  have u : 2 * (S.card : ℝ) / (9 * ((N : ℝ) - 1)) = N / 9 := by
    rw [mul_div_mul_comm, r]
    ring
  rw [u]
  change 2 * (S.card : ℝ) = _ at d
  nlinarith [mul_nonneg (show (0:ℝ) ≤ N - 3 * ((part c j).card : ℝ) by linarith)
    (show (0:ℝ) ≤ 5 * N - 3 * ((part c j).card : ℝ) - 3 by linarith)]

theorem starCounterexample : StarCounterexample := by
  suffices h : ∀ M : ℕ, ∃ N : ℕ, M < (star N).card ∧
      ∀ c : Option (Fin N) → Fin 4, ∃ j,
        (count (fun e : ↥(star N) => e.val) (part c j) : ℝ) ≤
          (1 - (1 - 1 / 4 : ℝ) ^ 3 - 1 / 64) * (star N).card by
    refine ⟨h,fun survey => ?_⟩
    obtain ⟨M,hm⟩ := survey (1/128) (by norm_num)
    obtain ⟨N,hn,bound⟩ := h M
    obtain ⟨c,hc⟩ := hm (star N) hn.le
      (fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2)
    obtain ⟨j,hj⟩ := bound c
    have p : (0 : ℝ) < (star N).card := by exact_mod_cast (show 0 < (star N).card by omega)
    linarith [hc j]
  intro M
  let N := M + 33
  have h : 33 ≤ N := by omega
  refine ⟨N,?_,fun c => ?_⟩
  · rw [star_size]
    have a := Nat.two_mul_choose_two N
    rw [show N-1 = M+32 by omega] at a
    dsimp [N] at *
    nlinarith
  obtain ⟨j,_,hj⟩ := (starEstimate N (by omega)).2 c
  refine ⟨j,hj.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  have p : (33 : ℝ) ≤ N := by exact_mod_cast h
  have u : 2 / (9 * ((N : ℝ) - 1)) ≤ 1/144 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  linarith
end BollobasThomason
