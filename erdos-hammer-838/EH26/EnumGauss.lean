module

public import EH26.EnumInteger

/-! A coefficient version of Gauss's lemma, via cancellation at the first
coefficient not divisible by a fixed prime. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

theorem least {α : Type} (w : α → Nat) (P : α → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → w x ≤ w y := by
  obtain ⟨x,hx⟩ := h
  suffices ∀ n, ∀ a, w a = n → P a → ∃ x, P x ∧ ∀ y, P y → w x ≤ w y from this _ x rfl hx
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a ha k
    by_cases u : ∀ y, P y → w a ≤ w y
    · exact ⟨a,k,u⟩
    obtain ⟨b,t⟩ := Classical.not_forall.mp u
    have hb : P b := Classical.byContradiction (fun e => t (fun m => (e m).elim))
    exact ih (w b) (by have := mt (fun z _ => z) t; omega) b rfl hb

structure Prime (d : Int) : Prop where
  big : 1 < d.natAbs
  cancel : ∀ a b : Int, d ∣ a*b → d ∣ a ∨ d ∣ b

theorem prime_factor {k : Int} (h : 1 < k.natAbs) : ∃ d : Int, Prime d ∧ d ∣ k := by
  obtain ⟨d,⟨big,dvd⟩,m⟩ := least id (fun x => 1 < x ∧ x ∣ k.natAbs) ⟨_,h,Nat.dvd_refl _⟩
  refine ⟨↑d,⟨big,?_⟩,Int.ofNat_dvd_left.mpr dvd⟩
  intro a b ab
  by_cases e : (d:Int) ∣ a
  · exact .inl e
  have cp : Nat.Coprime d a.natAbs := by
    have dl := Nat.gcd_dvd_left d a.natAbs
    have dr := Nat.gcd_dvd_right d a.natAbs
    have dp := Nat.gcd_pos_of_pos_left a.natAbs (show 0 < d by omega)
    by_cases z : 1 < d.gcd a.natAbs
    · have le : d ≤ d.gcd a.natAbs := m _ ⟨z,Nat.dvd_trans dl dvd⟩
      have eq : d = d.gcd a.natAbs := by
        have := Nat.le_of_dvd (show 0 < d by omega) dl
        omega
      exact (e (Int.ofNat_dvd_left.mpr (eq.symm ▸ dr))).elim
    · show d.gcd a.natAbs = 1; omega
  rw [Int.ofNat_dvd_left,Int.natAbs_mul] at ab
  exact .inr (Int.ofNat_dvd_left.mpr (cp.dvd_of_dvd_mul_left ab))

def Div (d : Int) (p : Z) : Prop := ∀ a ∈ p, d ∣ a

theorem div_iff (d : Int) (p : Z) :
    Div d p ↔ ∃ q : Z, ∀ x, val p x = cast d * val q x := by
  constructor
  · intro h
    exact ⟨p.map (· / d),fun x => by
      rw [← scale_val]
      have e : zscale d (p.map (· / d)) = p := by
        simp only [zscale,Poly.scale,List.map_map]
        conv => rhs; rw [← List.map_id p]
        exact List.map_congr_left (fun a ha => Int.mul_ediv_cancel' (h a ha))
      rw [e]⟩
  · rintro ⟨q,h⟩
    induction p generalizing q with
    | nil => simp [Div]
    | cons a p ih =>
      cases q with
      | nil =>
        have t := (zero_iff (a::p)).mp (P.ext fun x => by
          rw [P.val_zero]; exact (h x).trans (by rw [nil,Semiring.mul_zero]))
        exact fun _ u => by rw [t _ u]; exact Int.dvd_zero _
      | cons b q =>
        have t := parts (p:=p) (q:=zscale d q) (a:=a) (b:=d*b)
          (fun x => (h x).trans (scale_val d (b::q) x).symm)
        exact List.forall_mem_cons.mpr ⟨⟨b,t.1⟩,ih q (fun x => (t.2 x).trans (scale_val ..))⟩

theorem div_drop {d a : Int} {p q : Z} (h : Div d (zmul (a::p) q)) (ha : d ∣ a) :
    Div d (zmul p q) := by
  obtain ⟨b,rfl⟩ := ha
  obtain ⟨s,t⟩ := (div_iff d _).mp h
  let u := zadd s (zscale (-b) q)
  have g : Div d (0::zmul p q) := by
    apply (div_iff d _).mpr
    refine ⟨u,fun x => ?_⟩
    have f := t x
    rw [mul_val,cons,cast_mul] at f
    rw [cons,mul_val,cast_zero,show u = _ from rfl,add_val,scale_val,cast_neg]
    grind
  exact fun _ y => g _ (List.mem_cons_of_mem _ y)

theorem div_swap {d : Int} {p q : Z} (h : Div d (zmul p q)) : Div d (zmul q p) := by
  obtain ⟨s,t⟩ := (div_iff d _).mp h
  exact (div_iff d _).mpr ⟨s,fun x => by rw [← t,mul_val,mul_val]; grind⟩

theorem gauss {d : Int} (hd : Prime d) (p q : Z) (h : Div d (zmul p q)) :
    Div d p ∨ Div d q := by
  induction p generalizing q with
  | nil => simp [Div]
  | cons a p ih =>
    induction q with
    | nil => simp [Div]
    | cons b q jh =>
      have z : d ∣ a*b := h (a*b) (by simp [zmul,Poly.mul,Poly.add,Poly.scale,intOps])
      cases hd.cancel a b z with
      | inl l =>
        cases ih _ (div_drop h l) with
        | inl t => exact .inl (List.forall_mem_cons.mpr ⟨l,t⟩)
        | inr t => exact .inr t
      | inr r =>
        cases jh (div_swap (div_drop (div_swap h) r)) with
        | inl t => exact .inl t
        | inr t => exact .inr (List.forall_mem_cons.mpr ⟨r,t⟩)

end EH26.Sweep.Scalar.Field.Uni.R.Enum
