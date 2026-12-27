module

public import ShanLinear.Difference
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace ShanLinear
open Finset

theorem unique_diff : Set.InjOn (fun p : F × F => p.1 - p.2) D.offDiag := by
  apply injOn_of_card_image_eq
  have eq : D.offDiag.image (fun p => p.1 - p.2) = univ.erase 0 := by
    ext z
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact mem_erase.mpr ⟨sub_ne_zero.mpr (mem_offDiag.mp hp).2.2, mem_univ _⟩
    · intro h
      obtain ⟨a,ha,b,hb,e⟩ := diff_all z
      exact mem_image.mpr ⟨(a,b), mem_offDiag.mpr ⟨ha,hb,
        sub_ne_zero.mp (e.symm ▸ (mem_erase.mp h).1)⟩,e⟩
  rw [eq, card_erase_of_mem (mem_univ _), card_univ, offDiag_card, dsize, ZMod.card]

def line (t : F) : Finset F := D.image (fun a => a + t)

theorem line_size (t : F) : (line t).card = 18 :=
  (card_image_of_injective D (fun _ _ h => add_right_cancel h)).trans dsize

theorem line_mem (x t : F) : x ∈ line t ↔ x-t ∈ D := by
  simp only [line, mem_image, ← eq_sub_iff_add_eq]
  simp

theorem line_meet (r t : F) : ∃ x, x ∈ line r ∧ x ∈ line t := by
  obtain ⟨a,ha,b,hb,e⟩ := diff_all (t-r)
  exact ⟨a+r, mem_image.mpr ⟨a,ha,rfl⟩,
    mem_image.mpr ⟨b,hb, by linear_combination -e⟩⟩

theorem line_pair (x y : F) (hne : x ≠ y) : ∃! t, x ∈ line t ∧ y ∈ line t := by
  obtain ⟨a,ha,b,hb,e⟩ := diff_all (x-y)
  have h : x ∈ line (x-a) ∧ y ∈ line (x-a) :=
    ⟨mem_image.mpr ⟨a,ha,by ring⟩, mem_image.mpr ⟨b,hb,by linear_combination -e⟩⟩
  refine ⟨_, h, ?_⟩
  intro t ht
  have mem (s : F) (hs : x ∈ line s ∧ y ∈ line s) : (x-s,y-s) ∈ D.offDiag :=
    mem_offDiag.mpr ⟨(line_mem _ _).mp hs.1,(line_mem _ _).mp hs.2,
      fun he => hne (sub_left_inj.mp he)⟩
  have eq := unique_diff (mem t ht) (mem (x-a) h) (by dsimp; ring)
  exact sub_right_inj.mp (congrArg Prod.fst eq)

abbrev Point := F × F
abbrev Host := Option F × F

def chart : Host → F ↪ Point
  | (none, b) => ⟨fun y => (b,y), fun _ _ h => congrArg Prod.snd h⟩
  | (some m, b) => ⟨fun x => (x,m*x+b), fun _ _ h => congrArg Prod.fst h⟩

def onHost (i : Host) (x : Point) : Prop := ∃ a, chart i a = x

theorem host_pair (x y : Point) (hne : x ≠ y) : ∃! i, onHost i x ∧ onHost i y := by
  obtain ⟨u,v⟩ := x
  obtain ⟨w,z⟩ := y
  by_cases h : u = w
  · subst w
    refine ⟨(none,u), ⟨⟨v,rfl⟩,⟨z,rfl⟩⟩, ?_⟩
    rintro ⟨_ | m,b⟩ ⟨⟨a,ha⟩,⟨c,hc⟩⟩
    · exact Prod.ext rfl (congrArg Prod.fst ha)
    · have ac : a = c := (congrArg Prod.fst ha).trans (congrArg Prod.fst hc).symm
      subst c
      exact (hne (ha.symm.trans hc)).elim
  · let m := (v-z)/(u-w)
    have hm : m * (u-w) = v-z := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
    refine ⟨(some m,v-m*u), ⟨⟨u,Prod.ext rfl ?_⟩,⟨w,Prod.ext rfl ?_⟩⟩, ?_⟩
    · change m*u+(v-m*u) = v
      ring
    · change m*w+(v-m*u) = z
      linear_combination -hm
    rintro ⟨_ | n,b⟩ ⟨⟨a,ha⟩,⟨c,hc⟩⟩
    · exact (h ((congrArg Prod.fst ha).symm.trans (congrArg Prod.fst hc))).elim
    · have au : a = u := congrArg Prod.fst ha
      have cw : c = w := congrArg Prod.fst hc
      subst a c
      have e₁ : n*u+b = v := congrArg Prod.snd ha
      have e₂ : n*w+b = z := congrArg Prod.snd hc
      have nm : n = m := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr h)
        rw [hm]
        linear_combination e₁ - e₂
      subst n
      exact Prod.ext rfl (by change b = v-m*u; linear_combination e₁)

end ShanLinear
