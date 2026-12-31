module

public import AlonThree.Directory
public import AlonThree.ScaleBounds

@[expose] public section

/-! # Tester and omission choices for the descent directory -/
namespace AlonThree.Descent
open Slots Nested ShortClauses Finset Filter
open scoped Classical

variable {S K C X J I R : Type} [Fintype C] [Fintype J] {D d k cost : ℕ}
    (a : Placement.Layout S C K X (Fin D)) (P : Packing a.geo J d)
    (b : Roster C R Unit) (m : Marking R (Name C (Fin 3) J K) I k cost)
    (g : Quota C)

local notation "W" => Record (P.directory.data b g m)

/-- The quota's forced omissions pay for both the exceptional units and
any additional units rejected on account of their losses. -/
theorem available_good (σ : S) (F : Finset C)
    (hf : (univ.filter fun c => ¬a.geo.allowed σ c).card + F.card ≤ g.h)
    (groups : Fintype.card J ≤ 2*g.h) (room : 8*(2*g.h) ≤ k) :
    ∃ w : W, w.schedule = σ ∧ Disjoint w.kept F ∧
      (∀ c ∈ w.kept, a.geo.allowed σ c) ∧ P.directory.light b g m w := by
  let E := univ.filter fun c => ¬a.geo.allowed σ c
  obtain ⟨w, hs, hdis, light⟩ := available a P b m g σ (E ∪ F)
    ((card_union_le _ _).trans hf) groups room
  refine ⟨w, hs, disjoint_left.mpr (fun c hc h => disjoint_left.mp hdis hc
    (mem_union_right E h)), ?_, light⟩
  intro c hc
  by_contra h
  exact disjoint_left.mp hdis hc (mem_union_left F (mem_filter.mpr ⟨mem_univ _, h⟩))

/-- Cubic growth in T pays for the tile-piece universe and for all
possible jobs, including the idle job, inside the tester's T^6 bound. -/
private theorem count_bound {T u j z i : ℕ} (ht : 2 ≤ T)
    (units : u ≤ T) (groups : j ≤ T) (indices : z ≤ T^2) (pieces : i ≤ T) :
    (u + 3*(j+z))*i + 1 ≤ T^6 := by
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) T
  have ha : u + 3*(j+z) ≤ 7*T^2 := by omega
  have hp : 1 ≤ T^3 := Nat.one_le_pow _ _ (by omega)
  have h8 : 8 ≤ T^3 := Nat.pow_le_pow_left ht 3
  calc
    _ ≤ 7*T^2*T + T^3 := Nat.add_le_add (Nat.mul_le_mul ha pieces) hp
    _ = 8*T^3 := by ring
    _ ≤ T^3*T^3 := Nat.mul_le_mul_right _ h8
    _ = T^6 := by ring

variable [Fintype S] [Fintype K] [Fintype I] [Fintype R]

set_option exponentiation.threshold 70000 in
/-- The tester does not encode the permutations, the physical vertex
sets, or the positions within a piece. The roster alone bounds the number
of rows, and the quota bounds the number of groups. -/
theorem directory_tester (σ : S) {T loss x : ℕ} (ht : 2 ≤ T)
    (schedules : Fintype.card S ≤ T) (units : Fintype.card C ≤ T)
    (indices : Fintype.card K ≤ T^2) (pieces : Fintype.card I ≤ T)
    (groups : Fintype.card J ≤ 2*g.h) (jobs : 8*(2*g.h) ≤ k)
    (room : 2 * (Nat.log 2 ((T^6)^24)+2)^451 * (T^6)^69360 < D)
    (pay : 2 * (Nat.log 2 ((T^6)^24)+2)^451 * (x + D) ≤ D * loss) :
    Nonempty (Tester C W Record.active D loss x) := by
  obtain ⟨w, _⟩ := available a P b m g σ ∅ (by simp) groups jobs
  have rows : Fintype.card R ≤ Fintype.card C := by
    simpa using Fintype.card_le_of_embedding b.e
  have hj : Fintype.card J ≤ T := by
    have := g.first
    have := g.other
    omega
  have bound := count_bound ht units hj indices pieces
  have hT := Nat.le_self_pow (by decide : 6 ≠ 0) T
  refine record_tester _ ⟨w⟩ (ht.trans hT) (schedules.trans hT) (units.trans hT)
    (rows.trans (units.trans hT)) ?_ ?_ room pay
  · simp only [Tile, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    refine le_trans (Nat.mul_le_mul_right _ ?_) (Nat.le_of_succ_le bound)
    omega
  · simpa only [Name, Fintype.card_option, Fintype.card_prod, Fintype.card_sum,
      Fintype.card_fin] using bound

/-- Name count used to obtain the marking before the tester is installed. -/
theorem directory_names {τ : ℕ} (ht : 3 ≤ τ)
    (units : Fintype.card C ≤ 2^τ) (indices : Fintype.card K ≤ (2^τ)^2)
    (groups : Fintype.card J ≤ 2*g.h) :
    Fintype.card (Name C (Fin 3) J K) ≤ 2^(3*τ) := by
  have hj : Fintype.card J ≤ 2^τ := by
    have := g.first
    have := g.other
    omega
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) (2^τ)
  have ht' : 8 ≤ 2^τ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ht
  simp only [Name, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  refine le_trans (by omega : _ ≤ 7*(2^τ)^2) ?_
  rw [mul_comm 3 τ, pow_mul, pow_succ' (2^τ) 2]
  exact Nat.mul_le_mul_right _ (by omega)

/-- The threshold depends only on F. All parameters of the directory,
including the number D of blocks and the old exterior, are quantified
after the scale is chosen. -/
theorem eventual_directory_tester (F : ℕ) :
    ∀ᶠ v : ℕ in atTop, ∀ τ B : ℕ, v^8 ≤ τ → τ ≤ v^F → 500000 ≤ B →
    ∀ (S K C X J I R : Type) [Fintype C] [Fintype J] [Fintype S] [Fintype K]
      [Fintype I] [Fintype R] [Fintype X] (D d k cost loss : ℕ)
      (a : Placement.Layout S C K X (Fin D)) (P : Packing a.geo J d)
      (b : Roster C R Unit) (m : Marking R (Name C (Fin 3) J K) I k cost)
      (g : Quota C) (_ : S),
      Fintype.card S ≤ 2^τ → Fintype.card C ≤ 2^τ →
      Fintype.card K ≤ (2^τ)^2 → Fintype.card I ≤ 2^τ →
      Fintype.card J ≤ 2*g.h → 8*(2*g.h) ≤ k →
      (2^τ)^B ≤ D → Fintype.card X ≤ D → 2^(16*v) ≤ loss →
      Nonempty (Tester C (Record (P.directory.data b g m)) Record.active D loss
        (Fintype.card X)) := by
  filter_upwards [ScaleBounds.eventual_tester F, eventually_ge_atTop 1] with v test hv
  intro τ B hl hu hb S K C X J I R _ _ _ _ _ _ _ D d k cost loss a P b m g σ
    schedules units indices pieces groups jobs hd hx hloss
  have low := (Nat.le_self_pow (by decide : 8 ≠ 0) v).trans hl
  have ht : 2 ≤ 2^τ := Nat.le_self_pow (by omega) 2
  obtain ⟨_, room, pay⟩ := test τ B D _ low hu hb hd hx
  exact directory_tester a P b m g σ ht schedules units indices pieces groups jobs room
    (pay.trans (Nat.mul_le_mul_left _ hloss))

omit [Fintype K] [Fintype I] [Fintype R] [Fintype S] in
/-- If both kinds of failure each exclude at most h* units, their union
and all exceptional units fit the smaller quota h = H/2. -/
theorem available_after_losses (σ : S) (spoiled failed : Finset C) {τ r v : ℕ}
    (hr : 8 ≤ r) (fit : r ≤ τ) (gap : r ≤ 1000*v^2)
    (quota : g.h = 2^(τ-r/2-1))
    (exceptional : (univ.filter fun c => ¬a.geo.allowed σ c).card ≤ 3*2^(τ-r))
    (hs : spoiled.card ≤ 2^(τ-1000*v^2)) (hf : failed.card ≤ 2^(τ-1000*v^2))
    (groups : Fintype.card J ≤ 2*g.h) (jobs : 8*(2*g.h) ≤ k) :
    ∃ w : W, w.schedule = σ ∧ Disjoint w.kept (spoiled ∪ failed) ∧
      (∀ c ∈ w.kept, a.geo.allowed σ c) ∧ P.directory.light b g m w := by
  apply available_good a P b m g σ _ _ groups jobs
  have overlap := card_union_le spoiled failed
  have small : (2:ℕ)^(τ-1000*v^2) ≤ 2^(τ-r) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have budget : 8*2^(τ-r) ≤ g.h := by
    rw [quota, show (8:ℕ) = 2^3 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

end AlonThree.Descent
