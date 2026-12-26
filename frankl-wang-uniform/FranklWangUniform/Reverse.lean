module

public import FranklWangUniform.Axis
public import FranklWangUniform.Reduction

@[expose] public section

namespace FranklWangUniform
open Finset
namespace Shifts
variable {n i d : ℕ} {W Z : Finset (Fin n)} {x y : Fin n} {H : Family n}

theorem boundary (hm : compress x y H = (layer n d).filter fun X => (X ∩ W).card ≤ i)
    (hz : Z ∈ compress x y H) (hn : sw x y Z ∉ compress x y H) :
    x ∈ W ∧ y ∉ W ∧ ∃ E ∈ (W.erase x).powersetCard i,
      ∃ A ∈ (Wᶜ.erase y).powersetCard (d-i-1),
        Z = insert y (E ∪ A) ∧ sw x y Z = insert x (E ∪ A) := by
  obtain ⟨h,hx,hy⟩ := compress_mem.mp hz
  have hnx : x ∉ Z := by
    intro a
    obtain ⟨b,c⟩ := hx a
    exact hn (compress_mem.mpr ⟨.inl c,fun _ => ⟨c,by simpa⟩,fun _ => c⟩)
  have hyy : y ∈ Z := by
    by_contra b
    exact hn ((sw_fixed (iff_of_false hnx b)).symm ▸ hz)
  have s : sw x y Z = insert x (Z.erase y) := by
    rw [sw,Equiv.swap_comm,← sw,sw_eq hyy hnx]
  rw [hm,mem_filter,mem_layer] at hz hn
  have hc := hz.1
  have gt : i < (sw x y Z ∩ W).card := by
    by_contra! e; exact hn ⟨by rwa [card_sw],e⟩
  let R := Z.erase y
  have hnR : x ∉ R := fun h => hnx (mem_of_mem_erase h)
  have le := hz.2
  rw [s] at gt
  have h₁ : (R ∩ W).card ≤ i :=
    (card_le_card (inter_subset_inter (erase_subset y Z) Subset.rfl)).trans le
  have hw : x ∈ W := by
    by_contra h'
    rw [insert_inter_of_notMem h'] at gt
    exact gt.not_ge h₁
  rw [insert_inter_of_mem hw,card_insert_of_notMem (fun e => hnR (mem_inter.mp e).1)] at gt
  have c : (R ∩ W).card = i := by change i < (R ∩ W).card+1 at gt; omega
  have hw' : y ∉ W := by
    intro e
    have he : Z = insert y R := (insert_erase hyy).symm
    rw [he,insert_inter_of_mem e,card_insert_of_notMem
      (fun h => notMem_erase _ _ (mem_inter.mp h).1),c] at le
    omega
  have eq : (R ∩ W) ∪ (R \ W) = R := by ext; simp
  refine ⟨hw,hw',R ∩ W,mem_powersetCard.mpr ⟨subset_erase.mpr
    ⟨inter_subset_right,fun h => hnR (mem_inter.mp h).1⟩,c⟩,R \ W,
    mem_powersetCard.mpr ⟨?_,?_⟩,by rw [eq]; exact (insert_erase hyy).symm,by rw [eq,s]⟩
  · intro j hj
    exact mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hj).1).1,mem_compl.mpr (mem_sdiff.mp hj).2⟩
  rw [card_sdiff,inter_comm,c,show R.card = d-1 by rw [show R = Z.erase y from rfl,
    card_erase_of_mem hyy,hc]]
  omega

theorem sw_inter (x y : Fin n) (A B : Finset (Fin n)) :
    sw x y (A ∩ B) = sw x y A ∩ sw x y B := by ext; simp

theorem reflected (hw : W.card = 2+3*i)
    (hm : compress x y H = (layer n d).filter fun X => (X ∩ W).card ≤ i)
    (hs : ∀ Z ∈ compress x y H, sw x y Z ∈ H) : ComplementModel d H i := by
  let G := (layer n d).filter fun X => (X ∩ sw x y W).card ≤ i
  have e (X) : X ∈ G ↔ sw x y X ∈ compress x y H := by
    rw [hm]
    have h := card_sw x y (X ∩ sw x y W)
    rw [sw_inter,sw_sw] at h
    simp [G,mem_layer,h]
  have h : G.card = (compress x y H).card := by
    exact card_bij' (fun X _ => sw x y X) (fun X _ => sw x y X) (fun X h => (e X).mp h)
      (fun X h => (e _).mpr (by simpa)) (fun X _ => sw_sw _ _ _) (fun X _ => sw_sw _ _ _)
  rw [compress_card] at h
  refine ⟨sw x y W,by rw [card_sw,hw],Eq.symm (eq_of_subset_of_card_le ?_ h.ge)⟩
  intro X hx
  simpa using hs _ ((e X).mp hx)

end Shifts

open Shifts in
theorem endpointShiftReversal : EndpointShiftReversal := by
  intro p H x y _ _ hu i hi
  rintro ⟨W,hw,hm⟩
  by_cases h : compress x y H ⊆ H
  · exact ⟨W,hw,(eq_of_subset_of_card_le h (compress_card _ _ _).ge).symm.trans hm⟩
  obtain ⟨Z,hz,hn⟩ := not_subset.mp h
  have hx : sw x y Z ∈ H := (compress_mem.mp hz).1.resolve_left hn
  have hny : y ∈ Z := by_contra fun e => hn ((compress_mem.mp hz).2.2 e)
  have hn' : sw x y Z ∉ compress x y H := by
    intro e
    have hh := ((compress_mem.mp e).2.1 (by simpa)).2
    exact hn (by simpa using hh)
  obtain ⟨h₁,h₂,E,he,A,ha,_,heq⟩ := boundary hm hz hn'
  rw [heq] at hx
  have hd := p.two_le_d
  have hl := p.one_le_l
  have hl' := p.l_lt_d
  have eq : p.n = p.d+p.l+p.d+1 := rfl
  have s : Axis H x y W i (p.d-i-1) := by
    refine ⟨h₁,h₂,hw,?_,?_,hu,?_⟩
    · rw [card_compl,Fintype.card_fin,hw]; omega
    · rw [card_erase_of_mem (mem_compl.mpr h₂),card_compl,Fintype.card_fin,hw]; omega
    rwa [show i+(p.d-i-1+1) = p.d by omega]
  apply reflected hw hm
  intro X hX
  by_contra hnX
  have hX' := (compress_mem.mp hX).1.resolve_right hnX
  have hsw : sw x y X ∉ compress x y H := by
    intro hh
    have hy : y ∈ X := by
      by_contra he
      have hx' : x ∉ X := fun h => hnX ((compress_mem.mp hX).2.1 h).2
      exact hnX ((sw_fixed (iff_of_false hx' he)).symm ▸ hX')
    exact hnX ((compress_mem.mp hh).2.1 (by simpa)).1
  obtain ⟨_,_,D,hD,B,hB,e,_⟩ := boundary hm hX hsw
  rw [e] at hX'
  exact s.propagate he hD ha hB hx hX'

end FranklWangUniform
