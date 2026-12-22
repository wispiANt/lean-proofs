module

public import EH26.BandRepack

/-! Assemble the finite transport across all track and exponent
classes. The full chain need not be recorded to apply the shift. -/

@[expose] public section
namespace EH26.Band.Posterior
open Erdos838.Geometry
open EH25.Opt (cap)
variable {k d : Nat} {F : Frame k d} (P : Posterior F)
variable {i t T R U : Nat} {es : List Entry}

private theorem groups (sub : es.map Prod.fst ⊆ P.xs) (dom : P.Dominated (es.map Prod.fst) (T*U))
    (light : ∀ z ∈ P.xs, 2*(T:Rat)*P.μ z ≤ 1) (pu : 0 < U) (pt : 0 < t) (pr : 0 < R)
    (tags : List (Nat × Nat)) (room : ∀ b ∈ tags, R*(R^b.2)*t ≤ T)
    (cover : ∀ z ∈ es, P.tag i z ∈ tags) :
    ∃ zs : List Transfer, Fits (zs.map Prod.fst) es ∧ Fits (zs.map Prod.snd) (es.map Prod.fst) ∧
      (∀ z ∈ zs, P.Accepted t T i R z) ∧
      (R:Rat)*((es.length:Rat) - zs.length) ≤ (tags.length:Rat)*(11*((T*U:Nat):Rat)) := by
  induction tags generalizing es with
  | nil =>
    have h : es = [] := List.eq_nil_of_subset_nil fun z hz => False.elim
      (List.not_mem_nil (cover z hz))
    subst es
    exact ⟨[],⟨[],.slnil,.nil⟩,⟨[],.slnil,.nil⟩,by simp,by simp; grind⟩
  | cons b bs ih =>
    let p := fun z => P.tag i z == b
    let a := es.filter p
    let c := es.filter fun z => !p z
    have eq : (a++c).Perm es := List.filter_append_perm p es
    have inside {l : List Entry} (s : l.Sublist es) : l.map Prod.fst ⊆ P.xs :=
      fun _ h => sub ((s.map _).subset h)
    have local_dom {l : List Entry} (s : l.Sublist es) : P.Dominated (l.map Prod.fst) (T*U) := by
      intro f nn
      exact Rat.le_trans (sub_total (s.map _) (fun _ m => nn _ (sub m))) (dom f nn)
    obtain ⟨u,h₁,h₂,ha,hb⟩ := P.repack (i:=i) (es:=a) (b:=b.1)
      (inside List.filter_sublist) (local_dom List.filter_sublist) light pu pt pr
      (room b (by simp)) (fun _ h => eq_of_beq (List.mem_filter.mp h).2)
    have tail : ∀ z ∈ c, P.tag i z ∈ bs := by
      intro z hz
      obtain ⟨mem,no⟩ := List.mem_filter.mp hz
      simp only [p,Bool.not_eq_true',beq_eq_false_iff_ne] at no
      exact (List.mem_cons.mp (cover z mem)).resolve_left no
    obtain ⟨v,g₁,g₂,ga,gb⟩ := ih (inside List.filter_sublist) (local_dom List.filter_sublist)
      (fun e h => room e (by simp [h])) tail
    refine ⟨u++v,?_,?_,?_,?_⟩
    · rw [List.map_append]
      exact (h₁.append g₁).perm eq
    · rw [List.map_append]
      have e := eq.map Prod.fst
      rw [List.map_append] at e
      exact (h₂.append g₂).perm e
    · intro z hz
      exact (List.mem_append.mp hz).elim (ha z) (ga z)
    · rw [← eq.length_eq,List.length_append,List.length_append,List.length_cons]
      simp only [Rat.natCast_add,Rat.natCast_ofNat]
      grind

theorem displace (sub : es.map Prod.fst ⊆ P.xs)
    (dom : P.Dominated (es.map Prod.fst) (T*U))
    (light : ∀ z ∈ P.xs, 2*(T:Rat)*P.μ z ≤ 1)
    (pu : 0 < U) (pt : 0 < t) (pr : 4 ≤ R)
    (fine : T = t * R^(cap k+1)) (hi : i < F.q) (sizes : ∀ z ∈ es, z.2 ≤ cap k) :
    ∃ zs : List Transfer, Fits (zs.map Prod.fst) es ∧ Fits (zs.map Prod.snd) (es.map Prod.fst) ∧
      (∀ z ∈ zs, P.Accepted t T i R z) ∧
      (R:Rat)*((es.length:Rat) - zs.length) ≤ (((cap k+1)^2:Nat):Rat)*(11*((T*U:Nat):Rat)) := by
  let tags := Geo.pairs Prod.mk (List.range (cap k+1)) (List.range (cap k+1))
  have len : tags.length = (cap k+1)^2 := by simp [tags,Geo.length_pairs,Nat.pow_two]
  rw [← len]
  apply P.groups sub dom light pu pt (by omega) tags
  · intro b hb
    obtain ⟨x,_,h⟩ := List.mem_flatMap.mp hb
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have small := List.mem_range.mp hj
    rw [fine,Nat.pow_succ,Nat.mul_comm t,Nat.mul_comm R]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ small)))
  · intro z hz
    have h := (P.track_bound (sub (List.mem_map.mpr ⟨z,hz,rfl⟩)) hi).2
    exact Geo.mem_pairs _ (List.mem_range.mpr (Nat.lt_succ_of_le h))
      (List.mem_range.mpr (Nat.lt_succ_of_le (sizes z hz)))

end EH26.Band.Posterior
