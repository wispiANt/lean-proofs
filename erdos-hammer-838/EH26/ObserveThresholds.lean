module

public import EH26.ObserveChannel

/-! Exact finite left-endpoint quadrature. The sample space is independent
of the sampled label, including at shared endpoints. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

def prefixMass (l : List (Rat × Rat)) (z : Rat) :=
  total l (fun a => a.2*bit (a.1 < z))

private theorem partition (zs : List Rat) (u v : Rat) (le : u < v) :
    ∃ l : List (Rat × Rat), (∀ a ∈ l, u ≤ a.1 ∧ a.1 < v ∧ 0 < a.2) ∧
      total l Prod.snd = v-u ∧ ∀ z ∈ zs, u ≤ z → z ≤ v → prefixMass l z = z-u := by
  have top (l : List (Rat × Rat)) (z : Rat) (h : ∀ a ∈ l, a.1 < z) :
      prefixMass l z = total l Prod.snd :=
    total_eq _ _ _ fun a ha => by rw [bit_yes (h _ ha),Rat.mul_one]
  have bot (l : List (Rat × Rat)) (z : Rat) (h : ∀ a ∈ l, z ≤ a.1) :
      prefixMass l z = 0 := by
    have e : prefixMass l z = total l (fun _ => 0) :=
      total_eq _ _ _ fun a ha => by rw [bit_no (Rat.not_lt.mpr (h _ ha)),Rat.mul_zero]
    rw [e,total_const,Rat.mul_zero]
  induction zs generalizing u v with
  | nil =>
    refine ⟨[(u,v-u)],?_,?_,by simp⟩
    · simp only [List.mem_singleton,forall_eq]; grind
    · simp [total,Rat.add_zero]
  | cons z zs ih =>
    by_cases e : u < z ∧ z < v
    · obtain ⟨l,h,a,b⟩ := ih u z e.1
      obtain ⟨r,g,c,d⟩ := ih z v e.2
      refine ⟨l++r,?_,by rw [total_append,a,c]; grind,?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with m|m
        · have := h x m; grind
        · have := g x m; grind
      intro x hx p q
      have j : prefixMass (l++r) x = prefixMass l x + prefixMass r x := total_append ..
      rw [j]
      rcases List.mem_cons.mp hx with rfl|m
      · rw [top _ _ (fun y hy => (h y hy).2.1),bot _ _ (fun y hy => (g y hy).1),a,Rat.add_zero]
      by_cases s : x ≤ z
      · rw [b _ m p s,bot _ _ (fun y hy => Rat.le_trans s (g y hy).1),Rat.add_zero]
      have s' := Rat.not_le.mp s
      rw [top _ _ (fun y hy => by have := (h y hy).2.1; grind),a,d _ m (Rat.le_of_lt s') q]
      grind
    obtain ⟨l,h,a,b⟩ := ih u v le
    refine ⟨l,h,a,?_⟩
    intro x hx p q
    rcases List.mem_cons.mp hx with rfl|m
    · by_cases r : u = x
      · rw [bot _ _ (fun y hy => r ▸ (h y hy).1)]; grind
      have s : x = v := by grind
      rw [s,top _ _ (fun y hy => (h y hy).2.1),a]
    exact b x m p q

theorem thresholds (zs : List Rat) :
    ∃ L : Law Rat, (∀ a, Occurs L a → 0 ≤ a ∧ a < 1) ∧
      ∀ u ∈ zs, ∀ v ∈ zs, 0 ≤ u → u ≤ v → v ≤ 1 →
        L.mean (fun y => bit (u ≤ y ∧ y < v)) = v-u := by
  obtain ⟨l,h,a,b⟩ := partition zs 0 1 (by decide)
  let L : Law Rat := ⟨l,fun x hx => (h _ hx).2.2,by rw [sum_total,a]; grind⟩
  refine ⟨L,fun y ⟨w,hw⟩ => ⟨(h (y,w) hw).1,(h (y,w) hw).2.1⟩,?_⟩
  intro u hu v hv p q r
  have e : L.mean (fun y => bit (u ≤ y ∧ y < v)) = prefixMass l v - prefixMass l u := by
    rw [Law.mean,sum_total,prefixMass,prefixMass,← total_sub]
    apply total_eq
    intro x _
    unfold bit
    repeat' split <;> grind
  rw [e,b v hv (Rat.le_trans p q) r,b u hu p (Rat.le_trans q r)]
  grind

end EH26.Observe
