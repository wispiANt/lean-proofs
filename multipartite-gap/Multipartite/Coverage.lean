module
public import Multipartite.Finish
public import Multipartite.Roots
@[expose] public section
namespace Gap.Four.Fast
open Project Mask
open scoped Classical
variable {l k : ℕ} (G : Graph k 4)

theorem member (A : List G.V) (ha : A.length ≤ 8) (x : G.V)
    (hx : (G.part x).val = 2) (hl : 1 ≤ l) (hl' : l ≤ 3) (lim : Limit G l) :
    (poolBits (frame G A).length l (frame G A) 2).testBit (ix (code G A x).2) = true := by
  rw [← hx]
  apply poolBits_mem hl hl' _ (code_valid G A ha x) (inside G A lim x)
  intro q hq
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hq
  exact code_valid G A ha y

theorem no_skip (A : List G.V) (z w : G.V) (ha : A.length = 4)
    (hd : ¬(G.word z ∩ G.word w).Nonempty)
    (ho : ix (code G A z).2 ≤ ix (code G A w).2) :
    (skipBits (ix (code G A z).2)).testBit (ix (code G (A++[z]) w).2) = false := by
  let C := A++[z]
  have hz := code_valid G A (by omega) z
  have hw := code_valid G C (by simp [C,ha]) w
  rw [skipBits,Nat.testBit_or,Bool.or_eq_false_iff,Nat.testBit_two_pow_sub_one,
    unpack_ix hz]
  refine ⟨decide_eq_false (not_lt_of_ge (ho.trans (ix_mono G A z w))),?_⟩
  by_contra! h
  obtain ⟨i,_,hi⟩ := (union_spec _ _ _).mp (Bool.eq_true_of_not_eq_false h)
  have he := (letter_spec hw i _).mp hi
  have hz' : (code G C z).2 i < C.length := by
    simpa [Project.code] using List.idxOf_lt_length_iff.mpr
      (List.mem_map.mpr ⟨z,by simp [C],rfl⟩ : G.rep i z ∈ C.map (G.rep i))
  have eq : code G C z = code G A z := by
    have e := frame_snoc G A z
    have et := congrArg List.getLast? e
    simpa [frame,C] using et
  rw [← eq] at he
  have e := decode_code G C z w i (he ▸ hz')
  rw [he,decode_code G C z z i hz'] at e
  exact hd ⟨_,Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e.symm⟩⟩⟩

theorem select_end (A : List G.V) (ha : A.length = 4) (z w : G.V)
    (hz : (G.part z).val = 2) (hw : (G.part w).val = 2)
    (hd : ¬(G.word z ∩ G.word w).Nonempty)
    (ho : ix (code G A z).2 ≤ ix (code G A w).2)
    (hl : 1 ≤ l) (hl' : l ≤ 3) (lim : Limit G l)
    (data : Data) (h : verify k l (frame G A) data = true) :
    ∃ c, finish k l (frame G (A ++ [z,w])) c = true := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨n,ws,hn,eq,en⟩ := mask_covered h₁ (code_valid G A (by omega) z)
    (member G A (by omega) z hz hl hl' lim) (by simp)
  have hrow := List.all_eq_true.mp h₂ _ hn
  change row k l (frame G A) n ws = true at hrow
  have eqz : (2,unpack n) = code G A z := Prod.ext hz.symm eq
  unfold row at hrow
  simp only [eqz,← frame_snoc] at hrow
  obtain ⟨h₃,h₄⟩ := Bool.and_eq_true_iff.mp hrow
  have len : (A++[z]).length ≤ 8 := by simp [ha]
  obtain ⟨j,c,hj,ej,_⟩ := mask_covered h₃ (code_valid G _ len w)
    (member G _ len w hw hl hl' lim) (en.symm ▸ no_skip G A z w ha hd ho)
  have eqw : (2,unpack j) = code G (A++[z]) w := Prod.ext hw.symm ej
  refine ⟨c,?_⟩
  have hfin := List.all_eq_true.mp h₄ _ hj
  simpa only [eqw,← frame_snoc,List.append_assoc,List.cons_append,List.nil_append] using hfin

def Complete (k l : ℕ) : Prop := ∀ F ∈ roots l, ∃ d, verify k l F d = true

theorem full_three (cert : ∀ l, 1 ≤ l → l ≤ 2 → Complete 3 l) : ThreeCert := by
  intro H l lo hi lim x u y v z w A hp sep he hs hr
  have sub : [x,u,y,v].Pairwise (Separate H) :=
    (List.pairwise_append.mp (show ([x,u,y,v] ++ [z,w]).Pairwise (Separate H) from sep)).1
  have zw : Separate H z w := by
    simp only [A,List.pairwise_cons,List.forall_mem_cons] at sep
    exact sep.2.2.2.2.1.1
  have hp' : [x,u,y,v].map (fun a => (H.part a).val) = [0,0,1,1] := by
    simpa [A] using congrArg (List.take 4) hp
  simp only [A,List.map_cons,List.map_nil,List.cons.injEq] at hp
  have hz : (H.part z).val = 2 := by tauto
  have hw : (H.part w).val = 2 := by tauto
  change sorted (code H ([x,u,y,v] ++ [z,w]) y).2 (code H ([x,u,y,v] ++ [z,w]) v).2 at hs
  rw [code_prefix H _ _ y (by simp),code_prefix H _ _ v (by simp)] at hs
  have mem := root_mem H x u y v lo (by omega) lim hp' sub he hs
  obtain ⟨d,hd⟩ := cert l lo hi _ mem
  obtain ⟨c,hc⟩ := select_end H [x,u,y,v] rfl z w hz hw
    (zw (Fin.ext (hz.trans hw.symm))) hr lo (by omega) lim d hd
  exact finish_three H [x,u,y,v,z,w] rfl x lo hi lim c hc

theorem full_four (cert : ∀ l, 1 ≤ l → l ≤ 3 → Complete 4 l) : FourCert := by
  intro H l lo hi lim x u y v z w t A hp sep he hs hr
  have sub : [x,u,y,v].Pairwise (Separate H) :=
    (List.pairwise_append.mp (show ([x,u,y,v] ++ [z,w,t]).Pairwise (Separate H) from sep)).1
  have zw : Separate H z w := by
    simp only [A,List.pairwise_cons,List.forall_mem_cons] at sep
    exact sep.2.2.2.2.1.1
  have hp' : [x,u,y,v].map (fun a => (H.part a).val) = [0,0,1,1] := by
    simpa [A] using congrArg (List.take 4) hp
  simp only [A,List.map_cons,List.map_nil,List.cons.injEq] at hp
  have hz : (H.part z).val = 2 := by tauto
  have hw : (H.part w).val = 2 := by tauto
  change sorted (code H ([x,u,y,v] ++ [z,w,t]) y).2 (code H ([x,u,y,v] ++ [z,w,t]) v).2 at hs
  rw [code_prefix H _ _ y (by simp),code_prefix H _ _ v (by simp)] at hs
  have mem := root_mem H x u y v lo (by omega) lim hp' sub he hs
  obtain ⟨d,hd⟩ := cert l lo hi _ mem
  obtain ⟨c,hc⟩ := select_end H [x,u,y,v] rfl z w hz hw
    (zw (Fin.ext (hz.trans hw.symm))) hr lo (by omega) lim d hd
  exact finish_four H [x,u,y,v,z,w] rfl t (by tauto) lo hi lim c hc
end Gap.Four.Fast
