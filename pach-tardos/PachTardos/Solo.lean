module

public import PachTardos.SingleTies

@[expose] public section
noncomputable section
namespace PT
open Finset Rank
variable {n t m k r s : ℕ} {p : Prob n} {A B : Family n}
  {I J : Finset (Fin n)} {a b : Fin n}

structure Solo (I : Finset (Fin n)) (r : ℕ) (A : Family n) : Prop where
  ground : A ⊆ I.powerset
  budget : admissible r A A

structure Peak (p : Prob n) (I : Finset (Fin n)) (r : ℕ) (A : Family n) : Prop
    extends Solo I r A where
  max : ∀ B, Solo I r B → weight (odds p) B ≤ weight (odds p) A

structure Ready (p : Prob n) (I : Finset (Fin n)) (r : ℕ) (A : Family n) : Prop
    extends Peak p I r A where
  shift : Height.shifted I A

lemma Peak.down (h : Peak p I r A) (hp : capped p) : downset A := by
  intro E he F hf
  by_contra hn
  have hs := hf.trans (mem_powerset.mp (h.ground he))
  have hh : Solo I r (insert F A) := by
    refine ⟨insert_subset (mem_powerset.mpr hs) h.ground,?_⟩
    intro X hx Y hy
    have aux (Z) (hz : Z ∈ insert F A) : ∃ W ∈ A, Z ⊆ W := by
      rcases mem_insert.mp hz with rfl | hz
      · exact ⟨E,he,hf⟩
      exact ⟨Z,hz,Subset.rfl⟩
    obtain ⟨U,hu,hxu⟩ := aux X hx
    obtain ⟨V,hv,hyv⟩ := aux Y hy
    exact (card_le_card (union_subset_union hxu hyv)).trans (h.budget U hu V hv)
  have hh' := h.max _ hh
  unfold weight at hh'
  rw [sum_insert hn] at hh'
  exact (not_le.mpr (wt_pos (fun j _ => odds_unit hp j) hs)) (by linarith)

lemma Peak.optimal (hb : b ∉ I) (h : Peak p (insert b I) r A) :
    Optimal (odds p) (odds p b) I r (plus b A) (minus b A) := by
  intro P M hv
  have hh : Rank.Pair I r P M P M :=
    ⟨hv.ground,hv.ground,hv.sub,hv.sub,hv.plus,hv.minus,fun E he F hf => by
      rw [union_comm]; exact hv.minus F hf E he⟩
  have hn : ∀ E ∈ P, b ∉ E := fun E he e => hb (hv.ground E he e)
  have h1 := h.max (assemble b P M) ⟨assemble_ground hv.ground hv.sub,pair_assemble hh⟩
  rwa [assemble_weight _ hn (fun E he => hn E (hv.sub he)),split_weight _ b A] at h1

lemma peak_exists (p : Prob n) (I : Finset (Fin n)) (r : ℕ) : ∃ A, Peak p I r A := by
  classical
  let L := univ.filter (Solo I r)
  have h : Solo I r ∅ := ⟨empty_subset _,by simp [admissible]⟩
  obtain ⟨X,hx,hh⟩ := exists_max_image L (weight (odds p))
    ⟨∅,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨X,(mem_filter.mp hx).2,fun Y hy => hh Y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩

lemma Peak.move (hp : capped p) (hr : r ≤ n) (h : Peak p I r A)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    Peak p I r (omits (LST.shift a b (omits A))) := by
  let X := LST.shift a b (omits A)
  have hs : omits X ⊆ I.powerset := by
    intro E he
    apply mem_powerset.mpr
    have he' := mem_omits.mp he
    by_cases e : Eᶜ ∈ omits A
    · rw [mem_omits,compl_compl] at e
      exact mem_powerset.mp (h.ground e)
    have hh := (LST.new_mem he' e).2.2
    rw [mem_omits] at hh
    intro j hj
    by_cases h1 : j = a
    · exact h1.symm ▸ ha
    by_cases h2 : j = b
    · exact h2.symm ▸ hb
    exact mem_powerset.mp (h.ground hh) (by simp [LST.mem_swap,Equiv.swap_apply_of_ne_of_ne h1 h2,hj])
  have hc : cross (n-r) (omits A) (omits A) := by
    rw [cross_omits (by omega),omits_twice,Nat.sub_sub_self hr]
    exact h.budget
  have h1 := (cross_omits (show n-r ≤ n by omega) (A := X) (B := X)).mp
    (LST.Cross.shifted hc a b)
  rw [Nat.sub_sub_self hr] at h1
  have he := (shift_ineq hp hab (omits A)).1
  rw [mass_eq hp,mass_eq hp,omits_twice] at he
  exact ⟨⟨hs,h1⟩,fun Y hy => (h.max Y hy).trans (le_of_mul_le_mul_left he (scale_pos hp))⟩

lemma ready_exists (hp : capped p) (I : Finset (Fin n)) (hr : r ≤ n) :
    ∃ A, Ready p I r A := by
  classical
  let L := univ.filter (Peak p I r)
  obtain ⟨A,hA⟩ := peak_exists p I r
  obtain ⟨X,hx,hh⟩ := exists_min_image L (fun Y => LST.loadFamily (omits Y))
    ⟨A,mem_filter.mpr ⟨mem_univ _,hA⟩⟩
  have h := (mem_filter.mp hx).2
  refine ⟨X,h,?_⟩
  intro E he i hi j hj hij hn
  have h1 := hh _ (mem_filter.mpr ⟨mem_univ _,h.move hp hr
    (mem_powerset.mp (h.ground he) hi) hj hij⟩)
  rw [omits_twice] at h1
  have h2 := LST.load_le hij (omits X)
  have h3 := h2.2 (le_antisymm h2.1 h1) Eᶜ (mem_image_of_mem _ he)
    (by simp [hi]) (by simp [hn])
  have h4 := mem_omits.mp h3
  have heq : (insert i (Eᶜ.erase j))ᶜ = insert j (E.erase i) := by
    ext x
    by_cases h1 : x = i
    · simp [h1,hij.ne]
    by_cases h2 : x = j
    · simp [h2,hij.ne']
    simp [h1,h2]
  rwa [heq] at h4
end PT
