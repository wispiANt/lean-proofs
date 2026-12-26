module

public import CrossBiased.Mass

@[expose] public section

open Finset
namespace CrossBiased
variable {n t : ℕ} {p q w : ℝ}

theorem block_score {R : Rows n} (h : Block t R) : score p q R ∈ blocks n t p q := by
  obtain ⟨S,i,j,hs,rfl⟩ := h
  refine ⟨i,j,?_,?_⟩
  · simpa [hs] using card_le_univ S
  · simp only [score,row_mass,hs,bp]

theorem block_realized (h : w ∈ blocks n t p q) :
    ∃ R : Rows n, Block t R ∧ score p q R = w := by
  obtain ⟨i,j,h,rfl⟩ := h
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s := (univ : Point n))
    (show t+i+j ≤ (univ : Point n).card by simpa using h)
  exact ⟨(row S i,row S j),⟨S,i,j,hs,rfl⟩,by simp [score,row_mass,hs,bp]⟩

theorem table_realized (h : w ∈ table n t p q) : ∃ R : Rows n, Seed t p q w R := by
  rcases h with h|⟨L,d,f,hf,rfl⟩
  · obtain ⟨R,hr⟩ := block_realized h
    exact ⟨R,.inl hr⟩
  have hm : L+d ≤ n := hf.2.1
  let S : Point n := univ.filter fun i => i.val < L
  let c : Fin L ↪ Fin n := Fin.castLEEmb (by omega)
  let e : Fin d ↪ Fin n :=
    ⟨fun i => ⟨L+i.val,by omega⟩,fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  have hs : S = univ.map c := by
    ext i
    simp only [S,mem_filter,mem_univ,true_and,mem_map]
    exact ⟨fun hi => ⟨⟨_,hi⟩,Fin.ext rfl⟩,by rintro ⟨a,rfl⟩; exact a.isLt⟩
  refine ⟨_,.inr ⟨L,d,f,S,e,hf,rfl,by simp [hs],?_,rfl⟩⟩
  intro i
  simp [S,e]
  exact Nat.le_add_right L i.val

theorem table_lower : table n t p q ⊆ products n t p q := by
  intro w hw
  obtain ⟨R,hR⟩ := table_realized hw
  exact ⟨R,seed_correct hR⟩

/-- What remains for the table formula is a necessary condition on shifted winners. -/
theorem formula_of_shifted (hd : Domain n t p q)
    (classify : ∀ R : Rows n, Shifted R.1 → Shifted R.2 → Wins t p q R →
      Seed t p q (score p q R) R ∧ score p q R ∈ table n t p q) :
    ∃ w, IsGreatest (table n t p q) w ∧ IsGreatest (products n t p q) w ∧
      ∀ T : Rows n, Wins t p q T ↔
        ∃ R, Seed t p q w R ∧ Relation.ReflTransGen (Inverse t) R T := by
  obtain ⟨w,h⟩ := products_max n t p q
  obtain ⟨T,hc,hs⟩ := h.1
  have ht : Wins t p q T := ⟨hc,by rwa [hs]⟩
  obtain ⟨R,ha,hb,hr,_⟩ := (shifted_reduction hd).mp ht
  have he := hr.2.unique h
  refine ⟨w,⟨he ▸ (classify R ha hb hr).2, fun _ hu => h.2 (table_lower hu)⟩,h,?_⟩
  intro U
  constructor
  · intro hu
    obtain ⟨V,h₁,h₂,hv,hi⟩ := (shifted_reduction hd).mp hu
    exact ⟨V,hv.2.unique h ▸ (classify V h₁ h₂ hv).1,hi⟩
  · rintro ⟨V,hv,hi⟩
    obtain ⟨h₁,h₂⟩ := seed_correct hv
    exact inverse_chain ⟨h₁,by rwa [h₂]⟩ hi
end CrossBiased
