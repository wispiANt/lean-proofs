module
public import HY.OddAggregate

@[expose] public section
namespace HenningYeo.Odd
open Finset
variable {α : Type*} [DecidableEq α] {V : Finset α} {E F : Finset (Finset α)}

theorem overlap (l : Linear E) (s : F ⊆ E) {e} (he : e ∈ E) (out : e ∉ F) :
    (e ∩ support F).card ≤ F.card := by
  have sub : e ∩ support F ⊆ F.biUnion (fun f => e ∩ f) := by
    intro x hx
    obtain ⟨xe,xf⟩ := mem_inter.mp hx
    obtain ⟨f,ff,hf⟩ := mem_biUnion.mp xf
    exact mem_biUnion.mpr ⟨f,ff,mem_inter.mpr ⟨xe,hf⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have bound : (∑ f ∈ F, (e ∩ f).card) ≤ ∑ _f ∈ F, 1 :=
    sum_le_sum fun f ff => l e he f (s ff) (fun eq => out (eq.symm ▸ ff))
  simpa using bound

theorem grow (h : Five V E) (l : Linear E) (s : F ⊆ E) {e} (he : e ∈ E) (out : e ∉ F) :
    (support F).card + 5 ≤ (support (insert e F)).card + F.card := by
  have := overlap l s he out
  have := card_union_add_card_inter e (support F)
  have := (h e he).2
  rw [show support (insert e F) = e ∪ support F by simp [support,biUnion_insert]]
  omega

theorem bonferroni (h : Five V E) (l : Linear E) :
    11 * E.card ≤ 2 * (support E).card + E.card * E.card := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert e F out ih =>
    have sub : F ⊆ insert e F := subset_insert _ _
    have bound := ih (fun f ff => h f (sub ff)) (fun f ff g gg => l f (sub ff) g (sub gg))
    have := grow h l sub (mem_insert_self _ _) out
    rw [card_insert_of_notMem out, Nat.mul_add (F.card + 1), Nat.add_mul, Nat.mul_one,
      Nat.one_mul]
    omega

theorem early (h : Five V E) (l : Linear E) (sz : E.card = 3 ∨ E.card = 5) :
    45 + 9 * E.card ≤ 6*V.card := by
  have n := card_le_card (supported h).1
  have d := bonferroni h l
  rcases sz with sz|sz <;> rw [sz] at d <;> omega

theorem seven (h : Five V E) (l : Linear E) (s : F ⊆ E) (sf : F.card = 3)
    (se : E.card = 7) (n : 15 ≤ (support F).card) : 18 ≤ V.card := by
  have ne : (E \ F).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset s]; omega)
  obtain ⟨e,he⟩ := ne
  obtain ⟨ee,ef⟩ := mem_sdiff.mp he
  have first := grow h l s ee ef
  have s' := insert_subset ee s
  have sz := card_insert_of_notMem ef
  have ne' : (E \ insert e F).Nonempty :=
    card_pos.mp (by rw [card_sdiff_of_subset s']; omega)
  obtain ⟨f,hf⟩ := ne'
  obtain ⟨fe,ff⟩ := mem_sdiff.mp hf
  have next := grow h l s' fe ff
  have h' : Five V (insert f (insert e F)) := fun g hg => h g (insert_subset fe s' hg)
  have := card_le_card (supported h').1
  omega

theorem singleton_rows (h : Five V E) (l : Linear E) (s : F ⊆ E)
    (sz : F.card + 3 = E.card) (w : ∃ e ∈ F, Lone e F) :
    2 ≤ (V.filter fun x => (E.filter fun f => x ∈ f).card = 1).card := by
  obtain ⟨e,ef,lone⟩ := w
  have ee := s ef
  have out : e ∉ E \ F := fun yes => (mem_sdiff.mp yes).2 ef
  have ov := overlap l sdiff_subset ee out
  rw [card_sdiff_of_subset s] at ov
  have := card_inter_add_card_sdiff e (support (E \ F))
  have := (h e ee).2
  refine le_trans (b := (e \ support (E \ F)).card) (by omega) (card_le_card ?_)
  intro x hx
  obtain ⟨xe,no⟩ := mem_sdiff.mp hx
  refine mem_filter.mpr ⟨(h e ee).1 xe,card_eq_one.mpr ⟨e,?_⟩⟩
  ext f
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨fe,xf⟩
    by_contra ne
    by_cases ff : f ∈ F
    · exact disjoint_left.mp (lone f ff ne) xe xf
    exact no (sp (mem_sdiff.mpr ⟨fe,ff⟩) xf)
  · rintro rfl
    exact ⟨ee,xe⟩

end HenningYeo.Odd
