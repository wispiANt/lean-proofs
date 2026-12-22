module

public import EH26.LawsPruning

/-! Every active slot strictly increases the number of separated rows.
No assumptions on leaf multiplicities are needed for this count. -/

@[expose] public section
noncomputable section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process
open scoped Classical
variable {X : Type}

def active (xs : List X) (name : Nat → X → Nat) (cut n : Nat) :=
  (List.range n).filter fun i => decide (Split xs (name i) (name (i+1)) cut)

theorem active_mem {xs : List X} {name : Nat → X → Nat} {cut n i : Nat} :
    i ∈ active xs name cut n ↔ i < n ∧ Split xs (name i) (name (i+1)) cut := by simp [active]

private theorem insert_one (xs ys : List X) (a b : X → Nat)
    (h : (ys.map a).Nodup) (refine : ∀ x ∈ xs, ∀ y ∈ xs, b x = b y → a x = a y)
    (sub : ys ⊆ xs) {k} (sp : Split xs a b k) :
    ∃ t ∈ xs, b t ∉ ys.map b := by
  obtain ⟨x,hx,y,hy,e,ne,_⟩ := sp
  by_cases u : b x ∈ ys.map b
  · obtain ⟨z,hz,q⟩ := List.mem_map.mp u
    refine ⟨y,hy,?_⟩
    intro v
    obtain ⟨w,hw,r⟩ := List.mem_map.mp v
    have eq := (refine z (sub hz) x hx q).trans (e.trans (refine w (sub hw) y hy r).symm)
    have inj (us : List X) (nd : (us.map a).Nodup) (p : z ∈ us) (l : w ∈ us) : z = w := by
      induction us with
      | nil => contradiction
      | cons d us ih =>
        obtain ⟨no,t⟩ := List.nodup_cons.mp nd
        rcases List.mem_cons.mp p with rfl|m <;> rcases List.mem_cons.mp l with rfl|j
        · rfl
        · exact False.elim (no (List.mem_map.mpr ⟨_,j,eq.symm⟩))
        · exact False.elim (no (List.mem_map.mpr ⟨_,m,eq⟩))
        · exact ih t m j
    exact False.elim (ne (q.symm.trans ((congrArg b (inj ys h hz hw)).trans r)))
  · exact ⟨x,hx,u⟩

theorem sparse (xs : List X) (pos : 0 < xs.length) (name : Nat → X → Nat) (cut n B : Nat)
    (small : ∀ x ∈ xs, name n x < B)
    (refine : ∀ i < n, ∀ x ∈ xs, ∀ y ∈ xs, name (i+1) x = name (i+1) y → name i x = name i y) :
    (active xs name cut n).length + 1 ≤ B := by
  suffices ∀ i ≤ n, ∃ ys, ys ⊆ xs ∧ (ys.map (name i)).Nodup ∧
      ys.length = (active xs name cut i).length + 1 by
    obtain ⟨ys,u,v,e⟩ := this n (Nat.le_refl _)
    have p : ys.map (name n) ⊆ List.range B := by
      intro y h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact List.mem_range.mpr (small x (u hx))
    simpa [e] using Geo.cover v p
  intro i hi
  induction i with
  | zero =>
    obtain ⟨x,h⟩ := List.exists_mem_of_length_pos pos
    exact ⟨[x],by simp [h],by simp,by simp [active]⟩
  | succ i ih =>
    obtain ⟨ys,sub,nd,e⟩ := ih (by omega)
    have t : (ys.map (name (i+1))).Nodup := by
      rw [List.Nodup,List.pairwise_map] at nd ⊢
      apply nd.imp_of_mem
      intro x y hx hy ne eq
      exact ne (refine i hi _ (sub hx) _ (sub hy) eq)
    by_cases u : Split xs (name i) (name (i+1)) cut
    · obtain ⟨z,hz,v⟩ := insert_one _ _ _ _ nd (refine i hi) sub u
      exact ⟨z::ys,by simp [hz,sub],by simp [v,t],by
        simp [active,List.range_succ,u] at e ⊢; omega⟩
    · exact ⟨ys,sub,t,by simp [active,List.range_succ,u] at e ⊢; exact e⟩

end EH26.Laws
