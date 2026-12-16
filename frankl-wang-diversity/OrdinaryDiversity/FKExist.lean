module

public import OrdinaryDiversity.FKShift

@[expose] public section

open Finset UV
namespace FranklWang.FK

theorem exists_shift {n t : ℕ} {F : Family n} {a b : Fin n}
    (hu : uniform F t) (hf : intersecting F) (hk : 4 ≤ t) (hn : 2*t < n) (hab : a ≠ b)
    (hne : ∀ c, a ≠ c → b ≠ c → (avoiding (exclusive F a b) c).Nonempty ∧
      (avoiding (exclusive F b a) c).Nonempty) :
    ∃ U V, Good a b U V ∧ UV.compression U V F ≠ F := by
  let S := ({a,b} : Finset (Fin n))ᶜ
  have hp : S.Nonempty := by
    rw [← card_pos]
    have e : #S = n-2 := by simp [S,card_compl,hab]; omega
    omega
  let p := S.max' hp
  have pm : p ∈ S := max'_mem _ _
  simp [S] at pm
  obtain ⟨⟨X,hx⟩,Y,hy⟩ := hne p (Ne.symm pm.1) (Ne.symm pm.2)
  simp only [avoiding,exclusive,mem_filter] at hx hy
  obtain ⟨⟨xf,ax,bx⟩,px⟩ := hx
  obtain ⟨⟨yf,by',ay⟩,py⟩ := hy
  have inc : ({a,p} : Finset _) ⊆ Yᶜ :=
    insert_subset (mem_compl.mpr ay) (singleton_subset_iff.mpr (mem_compl.mpr py))
  obtain ⟨Z,hz,dis,hc⟩ := exists_subsuperset_card_eq (n := t) inc
    (card_le_two.trans (by omega)) (by rw [card_compl,Fintype.card_fin,hu Y yf]; omega)
  have az : a ∈ Z := hz (by simp)
  have pz : p ∈ Z := hz (by simp)
  have bz : b ∉ Z := fun h => mem_compl.mp (dis h) by'
  have good : Good a b (Z \ X) (X \ Z) := by
    refine ⟨by simp [ax], by simp [bz], by simp [az], by simp [bx], ?_, ?_, p,
      mem_sdiff.mpr ⟨pz,px⟩, ?_⟩
    · exact disjoint_left.mpr fun _ g k => (mem_sdiff.mp g).2 (mem_sdiff.mp k).1
    · have f := card_inter_add_card_sdiff X Z
      have g := card_inter_add_card_sdiff Z X
      rw [inter_comm,hu X xf] at f
      omega
    intro x g
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp g
    have m : x ∈ S := by simp [S]; grind
    exact lt_of_le_of_ne (le_max' S x m) (by rintro rfl; contradiction)
  refine ⟨_,_,good,fun he => ?_⟩
  have m := compress_mem_compression (u := Z \ X) (v := X \ Z) xf
  rw [he,compress_sdiff_sdiff] at m
  obtain ⟨i,hi,hg⟩ := hf Z m Y yf
  exact mem_compl.mp (dis hi) hg

end FranklWang.FK
