module

public import Many.Groups
public import Many.Boundary

@[expose] public section

open Finset
namespace EF
namespace Six
variable {A F : Fam} {p : ℝ}
lemma safety (h : admissible 3 1 F) : safe (dual F) := by
  intro X hx Y hy Z hz
  let f : Fin 3 → P := Fin.cons X (Fin.cons Y (fun _ => Z))
  have b := (cross_iff (by decide : 1 ≤ 6) _).mp h f (by
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i
    · exact hx
    · exact hy
    · exact hz)
  refine (card_le_card ?_).trans b
  intro x hh
  rcases mem_union.mp hh with hxy|hZ
  · rcases mem_union.mp hxy with hX|hY
    · exact mem_biUnion.mpr ⟨0,mem_univ _,hX⟩
    · exact mem_biUnion.mpr ⟨1,mem_univ _,hY⟩
  exact mem_biUnion.mpr ⟨2,mem_univ _,hZ⟩

lemma decrease (hs : ∀ x, ∃ X ∈ A, x ∈ X) (S : P) (k : ℕ) (hk : k < 6)
    (h : ∀ X ∈ A, (S ∪ X).card ≤ k) : S.card < k := by
  obtain ⟨Y,hy,_⟩ := hs 0
  have le := (card_le_card (subset_union_left (s₁ := S) (s₂ := Y))).trans (h Y hy)
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : P).card by simpa using le.trans_lt hk)
  obtain ⟨X,hX,hxX⟩ := hs x
  exact (card_lt_card ((ssubset_iff_of_subset subset_union_left).mpr
    ⟨x,mem_union.mpr (.inr hxX),hx⟩)).trans_le (h X hX)

lemma profiles (h : safe A) (g : two A) :
    ((rank A 2).card ≤ 10 ∧ (rank A 3).card ≤ 0) ∨
    ((rank A 2).card ≤ 9 ∧ (rank A 3).card ≤ 4) := by
  by_cases he : (rank A 3).Nonempty
  · right
    obtain ⟨X,hx⟩ := he
    obtain ⟨e,he⟩ := transport (show T.card = X.card by rw [(mem_filter.mp hx).2]; decide)
    have h' : safe (pull e A) := by
      intro X hx Y hy Z hz
      simpa only [← map_union,card_map] using h _ (mem_pull.mp hx) _ (mem_pull.mp hy) _ (mem_pull.mp hz)
    have g' : two (pull e A) := by
      intro X hx Y hy
      simpa only [← map_union,card_map] using g _ (mem_pull.mp hx) _ (mem_pull.mp hy)
    have ht : T ∈ pull e A := by rw [mem_pull,he]; exact (mem_filter.mp hx).1
    simpa only [rank_pull] using withTriple h' g' ht
  left
  exact ⟨pairs h,by simp [not_nonempty_iff_eq_empty.mp he]⟩

lemma poly (hp : 0 < p) (hu : p < 1) (hs : ∀ X ∈ dual F, X.card ≤ 3)
    {a b : ℕ} (ha : (rank (dual F) 2).card ≤ a) (hb : (rank (dual F) 3).card ≤ b) :
    μ p F ≤ p^6*(1+6*odds p + a*odds p^2 + b*odds p^3) := by
  have hw : 0 < odds p := div_pos (sub_pos.mpr hu) hp
  rw [measure_dual hp,weight_rank hs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,mul_one,pow_one]
  have h0 : (rank (dual F) 0).card ≤ 1 := rank_bound _ _
  have h1 : (rank (dual F) 1).card ≤ 6 := rank_bound _ _
  refine add_le_add (add_le_add (add_le_add (by exact_mod_cast h0) ?_) ?_) ?_
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hw.le
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)

lemma upper (hp : 0 < p) (hu : p < 1) (h : admissible 3 1 F) :
    μ p F ≤ max p (max (p^4 + 4*p^3*(1-p)) (p^6 + 6*p^5*(1-p) + 10*p^4*(1-p)^2)) := by
  by_cases hs : ∀ x, ∃ X ∈ dual F, x ∈ X
  · have hh := safety h
    have g : two (dual F) := fun X hx Y hy =>
      Nat.le_of_lt_succ (decrease hs _ 5 (by decide) (hh X hx Y hy))
    have cut : ∀ X ∈ dual F, X.card ≤ 3 := fun X hx =>
      Nat.le_of_lt_succ (decrease hs _ 4 (by decide) (g X hx))
    apply le_max_of_le_right
    rcases profiles hh g with ⟨a,b⟩|⟨a,b⟩
    · apply le_max_of_le_right
      apply le_trans (poly hp hu cut a b)
      unfold odds
      norm_num
      field_simp
      exact le_of_eq (by ring)
    · apply le_max_of_le_left
      apply le_trans (poly hp hu cut a b)
      unfold odds
      norm_num
      field_simp
      exact le_of_eq (by ring)
  · push Not at hs
    obtain ⟨x,hx⟩ := hs
    have sub : F ⊆ omissions {x} 0 := by
      intro X hX
      have hm := hx Xᶜ (by simpa)
      simp [omissions,show x ∈ X by simpa using hm]
    apply le_max_of_le_left
    apply le_trans (monoMass hp hu sub)
    have sh : Shape 3 1 0 (omissions {x} 0) := ⟨_,by simp,rfl⟩
    rw [sh.measure hp]
    norm_num [single,S,odds,sum_range_succ]
    field_simp
    exact le_of_eq (by ring)

end Six

theorem sixValue (p : ℝ) (hp : 0 < p) (hu : p < 1) :
    optimum 6 3 1 p (max p (max (p^4 + 4*p^3*(1-p))
      (p^6 + 6*p^5*(1-p) + 10*p^4*(1-p)^2))) := by
  refine ⟨?_,fun F h => Six.upper hp hu h⟩
  let att (v : ℝ) := ∃ F : Family 6, admissible 3 1 F ∧ μ p F = v
  have combine {a b} (ha : att a) (hb : att b) : att (max a b) := by
    rcases le_total a b with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  apply combine
  · refine ⟨G 6 3 1 0,(form (by decide) (by decide)).cross (by decide),?_⟩
    rw [gMass hp (by decide) (by decide)]
    norm_num [model,cdf,S,sum_range_succ]
  apply combine
  · refine ⟨G 6 3 1 1,(form (by decide) (by decide)).cross (by decide),?_⟩
    rw [gMass hp (by decide) (by decide)]
    norm_num [model,cdf,S,odds,sum_range_succ,Nat.choose]
    field_simp
  · refine ⟨H 6 3 2,feasible 6 3 1 2 (by decide) (by decide) (by decide) rfl,?_⟩
    rw [hMass hp (by decide) (by decide)]
    norm_num [S,odds,sum_range_succ,Nat.choose]
    field_simp

end EF
