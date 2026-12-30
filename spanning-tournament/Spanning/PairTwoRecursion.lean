module

public import Spanning.PairTwoBase
public import Spanning.PairTwoPartner
public import Spanning.PairTwoStep

@[expose] public section
namespace Spanning
namespace PairTwo
open Classical
variable {n k : Nat} {D : Digraph n}

/-- Remove the first prescribed endpoint. At fifteen the marked core
has one extra degree available for coincident prescriptions. Later on
the remaining prescription is kept apart from the conflicts. -/
private theorem lift (hk : 15 ≤ k) (hn : n = 2*k+7 ∨ (n = 2*k+8 ∧ 17 ≤ k)) (d : Semicomplete D)
    (h : Strong D (2*k-1)) (a : Nat) (bound : (n = 2*k+7 ∧ (k = 15 ∨ a ≤ 1)) ∨ (k = 17 ∧ n = 2*k+8) ∨ a = 0)
    (M : List (Fin n)) (len : M.length ≤ a+1)
    (step : ∀ {m : Nat} {H : Digraph m}, m+2 = n → Semicomplete H → Strong H (2*(k-1)-1) →
      ∀ L : List (Fin m), L.length ≤ a+2 →
      ∃ V, Tournament V ∧ Subgraph V H ∧ Strong V (k-1) ∧
        ∀ z ∈ L, Mark V (if k = 15 ∨ (k = 17 ∧ n = 2*k+8) then k else k-1) z) :
    ∃ T, Tournament T ∧ Subgraph T D ∧ Strong T k ∧ ∀ z ∈ M, Mark T k z := by
  obtain ⟨x,L,lm,sub⟩ : ∃ x : Fin n, ∃ L : List (Fin n), L.length ≤ a ∧ M ⊆ x :: L := by
    cases M with
    | nil => exact ⟨⟨0,by omega⟩,[],by simp⟩
    | cons x L => exact ⟨x,L,by simpa using len,fun _ e => e⟩
  obtain ⟨y,ne,lc,skip⟩ : ∃ y, x ≠ y ∧ (conflicts D x y).length ≤ 2 ∧
      ∀ z ∈ L, z ∈ conflicts D x y → k = 15 ∨ (k = 17 ∧ n = 2*k+8) := by
    by_cases eq : k = 15 ∨ n = 2*k+8
    · have cap := load_bound (k := k) (by omega) d h x
      obtain ⟨y,ne,lc⟩ := partner (k := k) (by omega) d h x 3 (by
        change (n-2*k-1)*loadAt D x < 3*(n-1)
        rcases hn with hn|hn
        · rw [show n-2*k-1 = 6 by omega]
          omega
        rw [show n-2*k-1 = 7 by omega]
        omega)
      exact ⟨y,ne,by omega,fun i hi _ => by have := List.length_pos_of_mem hi; omega⟩
    obtain ⟨z,all⟩ : ∃ z, ∀ i ∈ L, i = z := by
      cases L with
      | nil => exact ⟨x,by simp⟩
      | cons z R =>
        rw [List.length_cons] at lm
        have : R = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact ⟨z,by simp [this]⟩
    obtain ⟨y,ne,lc,no⟩ := partner_skip (k := k) (by omega) (by omega) d h x z
    exact ⟨y,ne,lc,fun i hi e => False.elim (no (all i hi ▸ e))⟩
  let E := fun z => z ∈ conflicts D x y
  let P := fun z => z ∈ M
  have small : ∃ B : List (Fin n), B.length ≤ 2 ∧ ∀ z, E z → z ∈ B :=
    ⟨_,lc,fun _ e => e⟩
  have off (z) (ez : E z) : z ≠ x ∧ z ≠ y := by
    have := conflict_mem.mp ez
    unfold Forced at this
    have := d.1 z
    grind
  letI : DecidablePred E := fun _ => Classical.propDecidable _
  letI : DecidablePred P := fun _ => Classical.propDecidable _
  have ih {m : Nat} (f : Fin m → Fin n) (eq : m+2 = n)
      (avoid : ∀ i, f i ≠ x ∧ f i ≠ y) (inj : ∀ i j, f i = f j → i = j)
      (hd : Semicomplete (fun i j => D (f i) (f j)))
      (hs : Strong (fun i j => D (f i) (f j)) (2*(k-1)-1)) :
      ∃ T, Tournament T ∧ Subgraph T (fun i j => D (f i) (f j)) ∧ Strong T (k-1) ∧
        ∀ i, (E (f i) ∨ P (f i)) → Mark T (if E (f i) ∧ P (f i) then k else k-1) i := by
    let B := (List.finRange m).filter fun i => decide (E (f i) ∨ P (f i))
    have mb (i) : i ∈ B ↔ E (f i) ∨ P (f i) := by simp [B,List.mem_finRange]
    have nd : B.Nodup := (List.nodup_finRange _).filter _
    have mapped : (B.map f).Nodup := nd.map f (fun i j ne e => ne (inj i j e))
    have rest (i) (hi : P (f i)) := (List.mem_cons.mp (sub hi)).resolve_left (avoid i).1
    have count := mapped.length_le_of_subset (l₂ := conflicts D x y ++ L) (by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      exact List.mem_append.mpr (((mb i).mp hi).imp_right (rest i)))
    rw [List.length_map,List.length_append] at count
    obtain ⟨T,t,s,st,marks⟩ := step eq hd hs B (by omega)
    refine ⟨T,t,s,st,?_⟩
    intro i hi r hr
    apply marks i ((mb i).mpr hi) r
    split at hr
    · rename_i both
      have same := skip _ (rest i both.2) both.1
      split <;> first | exact hr | contradiction
    split <;> omega
  have legal := conflict_legal d x y
  rcases d.2 x y ne with xy|yx
  · exact pair_two_step (E := E) (M := P) hk (by omega) d h ne small off (fun f => ih f) xy legal
  exact pair_two_step (E := E) (M := P) hk (by omega) d h ne.symm small (fun z e => (off z e).symm)
    (fun f eq avoid => ih f eq (fun i => (avoid i).symm)) yx
    (fun z zy zx e => (legal z zx zy e).symm)

theorem order37 (hn : n = 37) (d : Semicomplete D) (h : Strong D 29)
    (M : List (Fin n)) (len : M.length ≤ 3) :
    ∃ T, Tournament T ∧ Subgraph T D ∧ Strong T 15 ∧ ∀ z ∈ M, Mark T 15 z := by
  apply lift (k := 15) (by decide) (by omega) d h 2 (by omega) M len
  intro m H sz hd hs L ll
  exact base35 (by omega) hd hs L ll

theorem order39 (hn : n = 39) (d : Semicomplete D) (h : Strong D 31)
    (M : List (Fin n)) (len : M.length ≤ 2) :
    ∃ T, Tournament T ∧ Subgraph T D ∧ Strong T 16 ∧ ∀ z ∈ M, Mark T 16 z := by
  apply lift (k := 16) (by decide) (by omega) d h 1 (by omega) M len
  intro m H sz hd hs L ll
  exact order37 (by omega) hd hs L ll

theorem order41 (hn : n = 41) (d : Semicomplete D) (h : Strong D 33)
    (M : List (Fin n)) (len : M.length ≤ 1) :
    ∃ T, Tournament T ∧ Subgraph T D ∧ Strong T 17 ∧ ∀ z ∈ M, Mark T 17 z := by
  apply lift (k := 17) (by decide) (by omega) d h 0 (by omega) M len
  intro m H sz hd hs L ll
  subst n
  exact order39 (by omega) hd hs L ll

theorem base40 (hn : n = 40) (d : Semicomplete D) (h : Strong D 31)
    (M : List (Fin n)) (size : M.length ≤ 3) :
    ∃ V, Tournament V ∧ Subgraph V D ∧ Strong V 16 ∧ ∀ z ∈ M, Mark V 17 z := by
  obtain ⟨T,m⟩ := exists_minimum d
  have bound := extended_degree (k := 16) (l := 3) (by decide) (by omega) (by omega) d h m
  exact finish (.inr ⟨hn,rfl,size⟩) h m.1 m.2.1 bound (floor_of_degree m.1 bound) (by omega)

theorem order42 (hn : n = 42) (d : Semicomplete D) (h : Strong D 33)
    (M : List (Fin n)) (len : M.length ≤ 2) :
    ∃ T, Tournament T ∧ Subgraph T D ∧ Strong T 17 ∧ ∀ z ∈ M, Mark T 17 z := by
  apply lift (k := 17) (by decide) (by omega) d h 1 (by omega) M len
  intro m H sz hd hs L ll
  subst n
  exact base40 (by omega) hd hs L ll

theorem order44 (hn : n = 44) (d : Semicomplete D) (h : Strong D 35)
    (M : List (Fin n)) (len : M.length ≤ 1) :
    ∃ T, Tournament T ∧ Subgraph T D ∧ Strong T 18 ∧ ∀ z ∈ M, Mark T 18 z := by
  apply lift (k := 18) (by decide) (by omega) d h 0 (by omega) M len
  intro m H sz hd hs L ll
  exact order42 (by omega) hd hs L ll

end PairTwo

theorem bangJensenJordan_gap_eight {n k : Nat} {D : Digraph n}
    (hk : 17 ≤ k) (hi : k ≤ 18) (hn : n = 2*k+8)
    (d : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ T, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  rcases (show k = 17 ∨ k = 18 by omega) with rfl|rfl
  · obtain ⟨T,t,s,c,_⟩ := PairTwo.order42 hn d h [] (by simp)
    exact ⟨T,t,s,c⟩
  obtain ⟨T,t,s,c,_⟩ := PairTwo.order44 hn d h [] (by simp)
  exact ⟨T,t,s,c⟩

theorem bangJensenJordan_gap_seven {n k : Nat} {D : Digraph n}
    (hk : 15 ≤ k) (hi : k ≤ 17) (hn : n = 2*k+7)
    (d : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ T, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  have cases : k = 15 ∨ k = 16 ∨ k = 17 := by omega
  rcases cases with rfl|rfl|rfl
  · obtain ⟨T,t,s,c,_⟩ := PairTwo.order37 hn d h [] (by simp)
    exact ⟨T,t,s,c⟩
  · obtain ⟨T,t,s,c,_⟩ := PairTwo.order39 hn d h [] (by simp)
    exact ⟨T,t,s,c⟩
  obtain ⟨T,t,s,c,_⟩ := PairTwo.order41 hn d h [] (by simp)
  exact ⟨T,t,s,c⟩

end Spanning
