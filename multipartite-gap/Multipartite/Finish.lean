module
public import Multipartite.Branch
public import Multipartite.Arrange
@[expose] public section
namespace Gap.Four.Fast
open Mask Project
open scoped Classical

theorem unpack_ix {w : Code} (hw : Valid w) : unpack (ix w) = w := by
  funext i
  have := hw 0
  have := hw 1
  have := hw 2
  have := hw 3
  unfold unpack ix
  fin_cases i <;> norm_num <;> omega

theorem mask_covered {α : Type} {m skip : ℕ} {xs : List (ℕ × α)}
    (h : coverBits m xs skip = true) {w : Code} (hw : Valid w)
    (hm : m.testBit (ix w) = true) (hs : skip.testBit (ix w) = false) :
    ∃ n c, (n,c) ∈ xs ∧ unpack n = w ∧ n = ix w := by
  unfold coverBits at h
  have he := congrArg (fun n : ℕ => n.testBit (ix w)) (eq_of_beq h)
  simp only [Nat.testBit_and,Nat.testBit_or,hm,hs,Bool.true_and,Bool.or_false] at he
  obtain ⟨⟨n,c⟩,hn,hbit⟩ := (union_spec _ _ _).mp he
  have e : n = ix w := by
    simpa only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] using hbit
  exact ⟨n,c,hn,e.symm ▸ unpack_ix hw,e⟩

theorem finish_three {l : ℕ} (G : Graph 3 4) (A : List G.V) (ha : A.length = 6)
    (x : G.V) (hl : 1 ≤ l) (hl' : l ≤ 2) (lim : Limit G l) (c : EndCase)
    (h : finish 3 l (frame G A) c = true) :
    G.cost ≤ 5 ∨ Balanced l (frame G A) := by
  cases c with
  | balanced =>
    right
    intro i a ha
    rw [finish,Bool.and_eq_true] at h
    have he := List.all_eq_true.mp (List.all_eq_true.mp h.2 i (List.mem_finRange i)) a ha
    refine Eq.trans (congrArg List.length (List.filter_congr ?_)) (eq_of_beq he)
    intro p _
    apply Bool.eq_iff_iff.mpr
    simp
  | done t =>
    left
    exact Fast.sound G A hl (by omega) (by omega) lim x t h
  | more cs => simp [finish] at h

theorem finish_four {l : ℕ} (G : Graph 4 4) (A : List G.V) (ha : A.length = 6)
    (x : G.V) (hx : (G.part x).val = 3) (hl : 1 ≤ l) (hl' : l ≤ 3) (lim : Limit G l)
    (c : EndCase) (h : finish 4 l (frame G A) c = true) : G.cost ≤ 4 := by
  cases c with
  | balanced => simp [finish] at h
  | done t => exact Fast.sound G A hl hl' (by omega) lim x t h
  | more cs =>
    rw [finish,Bool.and_eq_true,Bool.and_eq_true] at h
    have hv : ∀ q ∈ frame G A, Valid q.2 := by
      intro q hq
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hq
      exact code_valid G A (by omega) y
    have hw := code_valid G A (by omega) x
    have hm := poolBits_mem hl hl' hv hw (inside G A lim x)
    have hp : (code G A x).1 = 3 := hx
    rw [hp] at hm
    obtain ⟨n,t,hn,en,_⟩ := mask_covered h.1.2 hw hm (by simp)
    have he := List.all_eq_true.mp h.2 (n,t) hn
    apply Fast.sound G (A ++ [x]) hl hl' (by simp [ha]) lim x t
    rw [frame_snoc]
    have hc : (3,unpack n) = code G A x := Prod.ext hp.symm en
    rwa [← hc]
end Gap.Four.Fast
