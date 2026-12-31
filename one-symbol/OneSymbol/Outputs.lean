module
public import OneSymbol.Coupling
public import OneSymbol.Extraction

@[expose] public noncomputable section
namespace OneSymbol
open Finset SpreadLemma
variable {n l L : ℕ} {p R : ℝ} {S T P Q Z : Sites n}
  {E : Submodule (RF n l) (Coeff (RF n l) n)}

def Output (E : Submodule (RF n l) (Coeff (RF n l) n)) (p : ℝ) (L : ℕ)
    (Z : Sites n) : Prop :=
  ∃ S P, Z = S ∪ P ∧ Small p L S P ∧ First E p L S P ∧ Second E p S P

theorem map_second (g : Equiv.Perm (Fin n)) (stable : ∀ f ∈ E, move g f ∈ E)
    (h : Second E p T Q) :
    Second E p (T.map g.toEmbedding) (Q.map g.toEmbedding) := by
  obtain ⟨f,hf,ha,he⟩ := h
  refine ⟨fun W => f (W.map g.symm.toEmbedding),fun _ => hf _, ?_, ?_⟩
  · rw [avg_perm]
    exact ha
  intro W hw
  obtain ⟨D,hd,hD⟩ := he _ hw
  refine ⟨D.map g.toEmbedding, ?_, ?_⟩
  · have ht := (map_subset_map (f := g.toEmbedding)).mpr hd
    have hi : (W.map g.symm.toEmbedding).map g.toEmbedding = W := by ext; simp
    rwa [map_union,hi] at ht
  simpa only [map_union] using witness_transport g stable hD

theorem outputs_intersect {G : Subgroup (Equiv.Perm (Fin n))}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hl : 10 ≤ L)
    (stable : ∀ g ∈ G, ∀ f ∈ E, move g f ∈ E)
    {Y : Sites n} (hz : Output E p L Z) (hy : Output E p L Y)
    (g : Equiv.Perm (Fin n)) (hg : g ∈ G) (h : Equiv.Perm (Fin n)) (hh : h ∈ G) :
    (Z.map g.toEmbedding ∩ Y.map h.toEmbedding).Nonempty := by
  obtain ⟨S,P,rfl,hs,one,_⟩ := hz
  obtain ⟨T,Q,rfl,ht,_,two⟩ := hy
  let a := g⁻¹ * h
  have ha := map_second a (stable a (G.mul_mem (G.inv_mem hg) hh)) two
  have hm : Small p L (T.map a.toEmbedding) (Q.map a.toEmbedding) := by
    simpa only [Small,card_map] using ht
  have hi := intersect_pieces hp hp1 hl hs hm one ha
  rw [← map_union,disjoint_iff_inter_eq_empty] at hi
  obtain ⟨i,hsi⟩ := nonempty_iff_ne_empty.mpr hi
  obtain ⟨hs',hi'⟩ := mem_inter.mp hsi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi'
  refine ⟨g (a j),mem_inter.mpr ⟨mem_map.mpr ⟨_,hs',rfl⟩,mem_map.mpr ⟨j,hj,?_⟩⟩⟩
  simp [a]

def Rate (n : ℕ) (p R : ℝ) :=
  (6 * 240^3 / Real.log 2) * Real.log n / R ≤ p * (1-p)

theorem often_spread {w : Sites n → ℝ} (hn : 2 ≤ n) (_hp : 0 ≤ p) (_hp1 : p ≤ 1)
    (hr : 0 < R) (rate : Rate n p R) (hw : IsProbW w) (hs : IsSpreadW R w)
    {q : ℝ} (hq : p*(1-p) ≤ q) (hq1 : q ≤ 1)
    (event : Sites n → Prop) (he : ∀ X, w X ≠ 0 → ∀ W, X ⊆ W → event W) :
    Often q event := by
  refine ⟨failInd w,?_,spread hn hw hs (fun X _ => by simpa using X.card_le_univ)
    hr hq1 (le_trans rate hq),?_⟩
  · intro W
    unfold failInd
    split <;> norm_num
  intro W h
  unfold failInd at h
  split at h
  next hex =>
    obtain ⟨X,_,hx,ht⟩ := hex
    exact he X hx W ht
  next => exact False.elim (lt_irrefl _ h)

theorem output_of_spread {w : Sites n → ℝ} (hn : 2 ≤ n) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hr : 0 < R) (rate : Rate n p R) (hw : IsProbW w) (hs : IsSpreadW R w)
    (small : Small p L S P)
    (hc : ∀ X, w X ≠ 0 → ∃ C ⊆ P ∪ X, Protected E p L S C P ∧ Witness E S (S ∪ C)) :
    Output E p L (S ∪ P) := by
  have hq : p * (1-p) ≤ p := by nlinarith
  refine ⟨S,P,rfl,small,?_,?_⟩
  · apply often_spread hn hp hp1 hr rate hw hs hq hp1
    intro X hx W hX
    obtain ⟨C,hC,hp',_⟩ := hc X hx
    exact ⟨C,hC.trans (union_subset_union_right hX),hp'⟩
  apply often_spread hn hp hp1 hr rate hw hs le_rfl (hq.trans hp1)
  intro X hx W hX
  obtain ⟨C,hC,_,hw'⟩ := hc X hx
  exact ⟨C,hC.trans (union_subset_union_right hX),hw'⟩

end OneSymbol
