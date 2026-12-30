module
public import Rainbow.Thinning
public import Rainbow.Sampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Rainbow
open Classical Finset Real
variable {I X Y : Type}

noncomputable def outside (E : Board I X Y) (P : Finset X) (i : I) : Finset Y :=
  ((E i).filter fun b => b.1 ∉ P).image Prod.snd

theorem hit_iff (E : Board I X Y) (P : Finset X) (D : Finset Y) (i : I) :
    Hit E P D i ↔ (D ∩ outside E P i).Nonempty := by
  constructor
  · rintro ⟨b,hb,hx,hy⟩
    exact ⟨_,mem_inter.mpr ⟨hy,mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hx⟩,rfl⟩⟩⟩
  · rintro ⟨y,hy⟩
    obtain ⟨hd,hg⟩ := mem_inter.mp hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hg
    exact ⟨b,(mem_filter.mp hb).1,(mem_filter.mp hb).2,hd⟩

theorem incidence (E : Board I X Y) (R : Finset I) (P : Finset X) (Q : Finset Y)
    (d : ℕ) (light : ∀ y ∈ Q, 32 * (R.filter (Hit E P {y})).card < d) :
    32 * (∑ i ∈ R, (Q ∩ outside E P i).card) ≤ Q.card * d := by
  have eq (i : I) : (Q ∩ outside E P i).card = ∑ y ∈ Q, if Hit E P {y} i then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext y
    simp [hit_iff, Finset.Nonempty]
  simp_rw [eq]
  rw [sum_comm,mul_sum,← sum_const_nat (s := Q) (m := d) (f := fun _ => d) (by simp)]
  apply sum_le_sum
  intro y hy
  simpa only [card_filter] using (light y hy).le

theorem survivor_count (E : Board I X Y) (D : Finset Y) (i : I)
    (h : Set.InjOn Prod.snd (E i : Set (X × Y))) :
    (D ∩ (E i).image Prod.snd).card + (trim E D i).card = (E i).card := by
  have eq : D ∩ (E i).image Prod.snd = ((E i).filter fun b => b.2 ∈ D).image Prod.snd := by
    ext y
    constructor
    · intro hy
      obtain ⟨hd,he⟩ := mem_inter.mp hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp he
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hd⟩,rfl⟩
    · intro hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact mem_inter.mpr ⟨(mem_filter.mp hb).2,mem_image_of_mem _ (mem_filter.mp hb).1⟩
  rw [eq,card_image_iff.mpr (h.mono (fun _ hb => (mem_filter.mp hb).1))]
  exact card_filter_add_card_filter_not _

theorem sample_bound (R : Finset I) (w : I → ℕ) (d : ℕ) (hd : 65 ≤ d)
    (hw : 32 * (∑ i ∈ R, w i) ≤ R.card * d) (v : I → ℝ)
    (hv : ∀ i ∈ R, v i ≤ 1/32 + (1/8 + 2*(w i : ℝ)/d)) :
    (∑ i ∈ R, v i) ≤ (R.card : ℝ)/4 := by
  apply (sum_le_sum hv).trans
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,div_eq_mul_inv,← sum_mul,← mul_sum]
  have h : 32 * (∑ i ∈ R, (w i : ℝ)) ≤ (R.card : ℝ) * d := by exact_mod_cast hw
  have hp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h' : 32 * (∑ i ∈ R, (w i : ℝ)) * (d : ℝ)⁻¹ ≤ (R.card : ℝ) := by
    rw [← div_eq_mul_inv,div_le_iff₀ hp]; exact h
  linarith [Nat.cast_nonneg (α := ℝ) R.card]

theorem exterior_sample : ExteriorSample := by
  intro I X Y fx fy E R P Q d hc cq hr hd hdt ht light
  let F := fun i => (E i).image Prod.snd
  let G := outside E P
  let U := univ \ Q
  let a := fun i => ((P.card : ℝ)+1) * exp (P.card+(d:ℝ)/2-((E i).card:ℝ))
  have hd' : 65 ≤ (d : ℝ) := by exact_mod_cast hd
  have pos : 0 < (d : ℝ) := by linarith
  obtain ⟨D,hs,hcost⟩ := select_powers R U (5/d) (by positivity)
    (by rw [div_le_iff₀ pos];linarith) F G a
  have hw := incidence E R P Q d light
  rw [cq] at hw
  have hw' : 32 * (∑ i ∈ R, (Q ∩ G i).card) ≤ R.card*d :=
    hw.trans (Nat.mul_le_mul_right d (by omega))
  have total : (∑ i ∈ R, (a i * exp ((D ∩ F i).card : ℝ) + (0:ℝ)^(D ∩ G i).card)) ≤
      (R.card : ℝ)/4 := by
    apply hcost.trans
    apply sample_bound R _ d hd hw'
    intro i hi
    obtain ⟨hm,hx,hy⟩ := hr i hi
    apply add_le_add
    · have u : (U ∩ F i).card ≤ (E i).card :=
        (card_le_card inter_subset_right).trans card_image_le
      exact loss_cost hd' (by exact_mod_cast ht) (by exact_mod_cast hm)
        (by exact_mod_cast u) (by positivity)
    · have gx : ((E i).filter fun b => b.1 ∈ P).card ≤ P.card :=
        card_le_card_of_injOn Prod.fst (fun _ hb => (mem_filter.mp hb).2)
          (hx.mono (fun _ hb => (mem_filter.mp hb).1))
      have gy : (G i).card = ((E i).filter fun b => b.1 ∉ P).card :=
        card_image_iff.mpr (hy.mono (fun _ hb => (mem_filter.mp hb).1))
      have gc := card_filter_add_card_filter_not (s := E i) (fun b => b.1 ∈ P)
      have eq : U ∩ G i = G i \ Q := by ext; simp [U,and_comm]
      have g := card_sdiff_add_card_inter (G i) Q
      rw [inter_comm (G i) Q,← eq] at g
      apply miss_cost hd'
      exact_mod_cast (show d ≤ (U ∩ G i).card + (Q ∩ G i).card by omega)
  have nonneg (i : I) : 0 ≤ a i * exp ((D ∩ F i).card : ℝ) := by unfold a; positivity
  refine ⟨D,disjoint_left.mpr (fun _ h => (mem_sdiff.mp (hs h)).2),?_,?_⟩
  · intro i hi
    have sub : (trim E D i : Set (X × Y)) ⊆ E i := filter_subset _ _
    refine ⟨?_,(hr i hi).2.1.mono sub,(hr i hi).2.2.mono sub⟩
    have bound := (single_le_sum (f := fun j =>
      a j * exp ((D ∩ F j).card : ℝ) + (0:ℝ)^(D ∩ G j).card)
      (fun j _ => add_nonneg (nonneg j) (by positivity)) hi).trans total
    have lt : (P.card:ℝ)+(d:ℝ)/2-((E i).card:ℝ) + ((D ∩ F i).card : ℝ) < 0 := by
      by_contra! he
      have ge := mul_le_mul_of_nonneg_left (Real.one_le_exp he)
        (show 0 ≤ (P.card:ℝ)+1 by positivity)
      rw [exp_add,← mul_assoc] at ge
      unfold a at bound
      rw [hc,Nat.cast_add,Nat.cast_one] at bound
      linarith [show 0 ≤ (0:ℝ)^(D ∩ G i).card by positivity,Nat.cast_nonneg (α := ℝ) P.card]
    have lt' : 2*P.card + d + 2*(D ∩ F i).card < 2*(E i).card := by
      exact_mod_cast (show 2*(P.card:ℝ)+d+2*((D ∩ F i).card:ℝ) < 2*((E i).card:ℝ) by linarith)
    have surv := survivor_count E D i (hr i hi).2.2
    unfold F at lt'
    omega
  · have miss : ((R.filter fun i => ¬Hit E P D i).card : ℝ) ≤ (R.card : ℝ)/4 := by
      rw [← sum_boole]
      apply le_trans _ total
      apply sum_le_sum
      intro i _
      split
      · next hn =>
          have hz : (D ∩ G i).card = 0 := Nat.eq_zero_of_not_pos
            (fun hp => hn ((hit_iff E P D i).mpr (card_pos.mp hp)))
          rw [hz,pow_zero]
          exact le_add_of_nonneg_left (nonneg i)
      · exact add_nonneg (nonneg i) (by positivity)
    have h : 4 * (R.filter fun i => ¬Hit E P D i).card ≤ R.card := by
      exact_mod_cast (show 4 * ((R.filter fun i => ¬Hit E P D i).card : ℝ) ≤ R.card by linarith)
    have := card_filter_add_card_filter_not (s := R) (Hit E P D)
    omega

theorem quadratic : Quadratic := quadratic_of_sample exterior_sample

end Rainbow
