module

public import Weighted.Scale
public import Weighted.Examples

@[expose] public section

open Finset
namespace Weighted
variable {n k : ℕ} {C : ℝ} {H F G : Family n}

lemma Plane.layer (p : Plane H) : OnLayer (supp H) 3 H :=
  fun T ht => ⟨in_supp ht,p.size T ht⟩

lemma Plane.qlayer (p : Plane H) : OnLayer (supp H) 4 (quartets H) :=
  fun _ ht => ⟨(p.quartet.mp ht).1,(p.quartet.mp ht).2.1⟩

lemma Plane.counts (p : Plane H) (hk : 4 ≤ k) :
    #(lineLayer k H) = 7*A n k ∧ #(quads k H) = 28*D n k ∧
    ∀ i ∈ supp H, deg (lineLayer k H) i = 3*A n k ∧ deg (quads k H) i = 16*D n k := by
  unfold lineLayer quads A D
  rw [ite_eq_left hk,layer_count p.layer (by omega : 3 ≤ k), layer_count p.qlayer hk,
    p.lines,p.seven,p.quartet_counts.1]
  refine ⟨rfl,rfl,fun i hi => ?_⟩
  rw [layer_degree p.layer (by omega : 3 ≤ k) hi,layer_degree p.qlayer hk hi,
    p.regular i hi,p.quartet_counts.2 i hi,p.seven]
  exact ⟨rfl,rfl⟩

lemma Plane.separate (p : Plane H) (k : ℕ) : Disjoint (lineLayer k H) (quads k H) := by
  apply disjoint_left.mpr
  intro X h g
  have := p.size _ (mem_layer.mp h).2
  have := (p.quartet.mp (mem_layer.mp g).2).2.1
  omega

lemma deg_union (h : Disjoint F G) (i : Fin n) :
    deg (F ∪ G) i = deg F i + deg G i := by
  unfold deg
  rw [filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]

lemma Plane.valid (p : Plane H) (s : G ⊆ quads k H) :
    (∀ X ∈ lineLayer k H ∪ G, #X = k) ∧ Cross (lineLayer k H ∪ G) (lineLayer k H ∪ G) := by
  have m : ∀ X ∈ lineLayer k H ∪ G, #X = k ∧ Contains H X := by
    intro X hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨a,b⟩ := mem_layer.mp h
      exact ⟨a,_,b,inter_subset_left⟩
    obtain ⟨a,b⟩ := mem_layer.mp (s h)
    obtain ⟨T,t,u⟩ := (p.quartet.mp b).2.2
    exact ⟨a,_,t,u.trans inter_subset_left⟩
  refine ⟨fun X hx => (m X hx).1,?_⟩
  intro X hx Y hy d
  obtain ⟨T,t,tx⟩ := (m X hx).2
  obtain ⟨U,u,uy⟩ := (m Y hy).2
  exact p.meet T t U u (d.mono tx uy)

lemma Plane.delta_union (p : Plane H) (a : Scale n k C) (s : G ⊆ quads k H)
    {d} (reg : ∀ i ∈ supp H, deg G i = d) : delta (lineLayer k H ∪ G) = 3*A n k + d := by
  have e := fun i => deg_union ((p.separate k).mono_right s) i
  obtain ⟨i,hi⟩ := card_pos.mp (by rw [p.seven]; decide : 0 < #(supp H))
  have r : ∀ j ∈ supp H, deg (lineLayer k H ∪ G) j = 3*A n k + d := by
    intro j hj
    rw [e,( (p.counts a.rank).2.2 j hj).1,reg _ hj]
  refine le_antisymm (Finset.sup_le fun j _ => ?_) ((r i hi) ▸ degree_le _ i)
  by_cases hj : j ∈ supp H
  · exact (r j hj).le
  have u : deg (lineLayer k H) j ≤ 7 * B n k := by
    simpa only [p.lines,lineLayer,B] using layer_outside (k := k) p.layer hj
  have v := (card_filter_le G (fun X => j ∈ X)).trans (card_le_card s)
  rw [(p.counts a.rank).2.1] at v
  change deg G j ≤ _ at v
  rw [e]
  have := a.DB
  have := a.tiny
  omega

theorem construction (a : Scale n k C) (f : FanoForm C k F) :
    (∀ T ∈ F, #T = k) ∧ Cross F F ∧ score C F = target n k C := by
  obtain ⟨H,G,p,⟨s,lo,hi,mid⟩,rfl⟩ := f
  obtain ⟨v,w⟩ := p.valid s
  obtain ⟨l,q,r⟩ := p.counts a.rank
  refine ⟨v,w,?_⟩
  rw [score,card_union_of_disjoint ((p.separate k).mono_right s),l,target]
  rcases lt_trichotomy C (7/4) with c|c|c
  · have m := p.delta_union a (Subset.rfl : quads k H ⊆ quads k H) (fun i hi => (r i hi).2)
    rw [lo c,m,q,max_eq_right (by linarith : 0 ≤ 28-16*C)]
    push_cast; ring
  · obtain ⟨d,reg⟩ := mid c
    have eq := incidences G (supp H)
    have tr : ∀ X ∈ G, #(supp H ∩ X) = 4 := by
      intro X hx
      rw [inter_comm]
      exact (p.qlayer _ (mem_layer.mp (s hx)).2).2
    rw [sum_congr rfl reg,sum_const,smul_eq_mul,p.seven,sum_congr rfl tr,
      sum_const,smul_eq_mul] at eq
    have z : (7:ℝ)*d = (#G : ℝ)*4 := by exact_mod_cast eq
    rw [p.delta_union a s reg,c]
    push_cast; norm_num; linarith
  have m := p.delta_union a (empty_subset (quads k H)) (d := 0) (by simp [deg])
  rw [hi c,m,card_empty,max_eq_left (by linarith : 28-16*C ≤ 0)]
  push_cast; ring

theorem attain (a : Scale n k C) : ∃ F : Family n,
    (∀ T ∈ F, #T = k) ∧ Cross F F ∧ score C F = target n k C := by
  obtain ⟨H,p⟩ := exists_plane (show 7 ≤ n by have := a.room; omega)
  by_cases c : C < 7/4
  · exact ⟨_,construction a ⟨H,quads k H,p,⟨Subset.rfl,fun _ => rfl,
      fun e => by linarith,fun e => by linarith⟩,rfl⟩⟩
  exact ⟨_,construction a ⟨H,∅,p,⟨empty_subset _,fun e => (c e).elim,
    fun _ => rfl,fun _ => ⟨0,by simp [deg]⟩⟩,rfl⟩⟩
end Weighted
