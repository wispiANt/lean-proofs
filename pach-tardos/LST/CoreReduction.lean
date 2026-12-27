module

public import LST.Padding
public import LST.Tails

@[expose] public section

open Finset
namespace LST
variable {m n t r : ℕ} {A B : Family n} {p : ℝ}

def restrictTo (e : Fin m ↪ Fin n) (A : Family n) : Family m :=
  univ.filter fun a => a.map e ∈ A

@[simp] theorem mem_restrict {e : Fin m ↪ Fin n} {a : Point m} :
    a ∈ restrictTo e A ↔ a.map e ∈ A := by simp [restrictTo]

theorem restrict_mass (e : Fin m ↪ Fin n) (A : Family n) (p : ℝ) :
    μ p (restrictTo e A) = mass p (univ.map e) (slice (univ.map e) A ∅) := by
  unfold μ mass
  rw [← sum_filter,card_map,card_univ,Fintype.card_fin]
  refine sum_bij (fun a _ => a.map e) ?_ ?_ ?_ (by simp)
  · intro a ha
    simp [map_subset_map,mem_restrict.mp ha]
  · exact fun _ _ _ _ he => map_inj.mp he
  · intro b hb
    obtain ⟨hsub,hmem⟩ := mem_filter.mp hb
    obtain ⟨a,_,rfl⟩ := subset_map_iff.mp (mem_powerset.mp hsub)
    exact ⟨a, by simpa using (mem_slice.mp hmem).2,rfl⟩

theorem restrict_cross (h : Cross t A B) (e : Fin m ↪ Fin n) :
    Cross t (restrictTo e A) (restrictTo e B) := by
  intro a ha b hb
  simpa only [← map_inter,card_map] using h _ (mem_restrict.mp ha) _ (mem_restrict.mp hb)

theorem restrict_inc (h : Increasing A) (e : Fin m ↪ Fin n) :
    Increasing (restrictTo e A) :=
  fun _ ha _ hb => mem_restrict.mpr (h _ (mem_restrict.mp ha) _ (map_subset_map.mpr hb))

theorem restrict_shift (h : Shifted A) (hm : m ≤ n) : Shifted (restrictTo (Fin.castLEEmb hm) A) := by
  intro a ha i j hij hi hj
  rw [mem_restrict,map_insert,map_erase]
  exact h _ (mem_restrict.mp ha) _ _ ((Fin.castLE_lt_castLE_iff hm).mpr hij)
    (mt (mem_map' _).mp hi) ((mem_map' _).mpr hj)

theorem recover_block {e : Fin m ↪ Fin n} {I : Point m}
    (hp : 0 < p) (hq : p < 1) (ha : Increasing A) (hI : I.card = t+2*r)
    (hm : μ p A = G p t r) (he : restrictTo e A = block t r I) :
    A = block t r (I.map e) := by
  have sub : block t r (I.map e) ⊆ A := by
    intro a h
    obtain ⟨b,_,eq⟩ := subset_map_iff.mp (show a ∩ I.map e ⊆ I.map e from inter_subset_right)
    have hb : b ⊆ I := map_subset_map.mp (by rw [← eq]; exact inter_subset_right)
    have hb' : b ∈ restrictTo e A := by
      rw [he,mem_block,inter_eq_left.mpr hb]
      rwa [mem_block,eq,card_map] at h
    exact ha _ (mem_restrict.mp hb') _ (by rw [← eq]; exact inter_subset_left)
  by_contra hn
  have hq' : 0 < 1-p := by linarith
  obtain ⟨a,ha',he'⟩ := exists_of_ssubset (show block t r (I.map e) ⊂ A from
    ⟨sub,fun s => hn (Subset.antisymm s sub)⟩)
  have lt : μ p (block t r (I.map e)) < μ p A :=
    sum_lt_sum_of_subset sub ha' he' (by positivity) (by intros; positivity)
  rw [hm,block_measure p (by rwa [card_map])] at lt
  exact (lt_irrefl _) lt

/-- The §4 edge and cost conditions on the first M labels. -/
def TailEstimate : Prop :=
  ∀ (n t r : ℕ) (p : ℝ), 2 ≤ t → ∀ hm : t+2*r ≤ n, 0 < p → p < 1/2 → LastWin p t r →
  ∀ A B : Family n, A.Nonempty → B.Nonempty → Increasing A → Increasing B →
    Shifted A → Shifted B → Cross t A B → μ p A ≤ μ p B →
    LocalData p (G p t r) (univ.map (Fin.castLEEmb hm)) A B

/-- The shifted equality problem on the optimal block alone. -/
def CoreEquality : Prop :=
  ∀ (t r : ℕ) (p : ℝ), 2 ≤ t → 0 < p → p < 1/2 → LastWin p t r →
  ∀ A B : Family (t+2*r), Increasing A → Increasing B → Shifted A → Shifted B →
    Cross t A B → μ p A = G p t r → μ p B = G p t r →
    ∃ j, Wins p t j ∧ Common t j A B

theorem ordered_core (cost : TailEstimate) (eq : CoreEquality) (ht : 2 ≤ t)
    (hm : t+2*r ≤ n) (hp : 0 < p) (hq : p < 1/2) (hr : LastWin p t r)
    (an : A.Nonempty) (bn : B.Nonempty) (ha : Increasing A) (hb : Increasing B)
    (sa : Shifted A) (sb : Shifted B) (h : Cross t A B) (hab : μ p A ≤ μ p B) :
    Conclusion t r p A B := by
  have hp' : p < 1 := by linarith
  have hd := cost n t r p ht hm hp hq hr A B an bn ha hb sa sb h hab
  obtain ⟨bound,sharp⟩ := from_local hp hp' (G_pos hp hp' t r) an hb hab hd
  refine ⟨bound,fun e => ?_⟩
  obtain ⟨ea,eb,ma,mb⟩ := sharp e
  rw [← restrict_mass] at ea eb
  obtain ⟨j,hj,I,hI,ca,cb⟩ := eq t r p ht hp hq hr _ _ (restrict_inc ha _) (restrict_inc hb _)
    (restrict_shift sa hm) (restrict_shift sb hm) (restrict_cross h _) ea eb
  have eg := (wins_eq hp hq (by omega : 1 ≤ t) hr.1).mpr hj
  exact ⟨j,hj,I.map (Fin.castLEEmb hm),by rwa [card_map],
    recover_block hp hp' ha hI (ma.trans eg.symm) ca,
    recover_block hp hp' hb hI (mb.trans eg.symm) cb⟩

theorem reduce_core (cost : TailEstimate) (eq : CoreEquality) : MainStatement := by
  apply reduce_large
  intro n t r p ht hm hp hq hr A B an bn ha hb sa sb h
  rcases le_total (μ p A) (μ p B) with e|e
  · exact ordered_core cost eq ht hm hp hq hr an bn ha hb sa sb h e
  have hc := ordered_core cost eq ht hm hp hq hr bn an hb ha sb sa h.symm e
  unfold Conclusion at hc
  rw [mul_comm] at hc
  refine ⟨hc.1, fun he => ?_⟩
  obtain ⟨j,hj,I,hI,eb,ea⟩ := hc.2 he
  exact ⟨j,hj,I,hI,ea,eb⟩
end LST
