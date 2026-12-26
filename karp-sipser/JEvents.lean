module
public import JBig
public import CycleBias
@[expose] public section
namespace Joint
open KS KSRandom Finset Pin Par
noncomputable section
variable {n : ℕ} {s : Board n} {ε : ℝ}
abbrev Data (n : ℕ) := Finset (Finset (Fin n) × Finset (Fin n))
def observe (E : Fin n → Fin n → Prop) : Data n × Data n :=
  (records (core E), records E)
def oddCount (E : Fin n → Fin n → Prop) :=
  ((records E).filter fun r => r.1.card % 2 = 1).card
def specialCount (E : Fin n → Fin n → Prop) :=
  ((records E).filter fun r => 4 ∣ r.1.card).card

theorem select (hn : 0 < (n:ℝ))
    (ht : ((W s).card:ℝ) ≤ big (U.net s) + ε*n) :
    ∃ T ⊆ highV (U.net s), ((highV (U.net s)).card:ℝ) ≤ T.card + ε*n ∧
      choices s T ⊆ forward s ∧ ∀ m ∈ choices s T,
        observe (U.net (move s m)) = observe (U.net s) ∧
        big (U.net (move s m)) = big (U.net s) + 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by exact_mod_cast hn)
  obtain ⟨i,_,bi⟩ := univ.exists_mem_eq_sup univ_nonempty (fun i => (part (U.net s) i).card)
  change big (U.net s) = _ at bi
  let T := highV (U.net s) ∩ part (U.net s) i
  have sub : T ⊆ highV (U.net s) := inter_subset_left
  refine ⟨T,sub,?_,?_,?_⟩
  · have inc : highV (U.net s) \ T ⊆ W s \ part (U.net s) i := by
      intro j hj
      obtain ⟨a,b⟩ := mem_sdiff.mp hj
      exact mem_sdiff.mpr ⟨(mem_high.mp a).1, fun h => b (mem_inter.mpr ⟨a,h⟩)⟩
    have u : (((highV (U.net s) \ T).card):ℝ) ≤ (W s \ part (U.net s) i).card :=
      Nat.cast_le.mpr (card_le_card inc)
    have v : part (U.net s) i ⊆ W s := part_sub_live _ _
    rw [card_sdiff_of_subset sub,card_sdiff_of_subset v,Nat.cast_sub (card_le_card sub),
      Nat.cast_sub (card_le_card v),← bi] at u
    linarith
  · rintro ⟨x,y,z,w⟩ hm
    obtain ⟨h,l,r,u,d,e⟩ := choice_mem.mp hm
    exact choice_mem.mpr ⟨h,sub l,sub r,sub u,d,e⟩
  rintro ⟨x,y,z,w⟩ hm
  obtain ⟨h,l,r,u,d,e⟩ := choice_mem.mp hm
  have a := mem_high.mp (sub l)
  have b := mem_high.mp (sub r)
  have c := mem_high.mp (sub u)
  exact ⟨Prod.ext (triple_preserves h a b c d e) (original_preserves h a b c d e),
    triple_big h a b c d e (mem_inter.mp l).2 (mem_inter.mp r).2 (mem_inter.mp u).2 bi.symm⟩
end
end Joint
