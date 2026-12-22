module

public import EH26.CellsTower

/-! Uniform complexity constants for every entrance of a fixed calendar.
The laws and dyadic precisions are chosen after the common tower. -/

@[expose] public section
noncomputable section
namespace EH26.Cells
open Geo.Words.Game.Marker

def Available (C : Calendar) (k G : Nat) (T : Tower) (s K : Nat) :=
  ∀ a, K ≤ a → ∀ L : Dist (Packet C k G), ∃ J : Design (Packet C k G) (T.system G) s,
    J.law = L ∧ J.test = asks T s ∧ J.error = precision a ∧ J.size ≤ 2^((a+1)*K)

variable {C : Calendar} {k G s K : Nat} {T : Tower}

theorem Available.mono (h : Available C k G T s K) {m : Nat} (e : K ≤ m) :
    Available C k G T s m := by
  intro a ha L
  obtain ⟨J,j,t,p,b⟩ := h a (Nat.le_trans e ha) L
  exact ⟨J,j,t,p,Nat.le_trans b (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ e))⟩

theorem fits_available (h : Fits C k G T s) : ∃ K, Available C k G T s K := by
  obtain ⟨P,e⟩ := h
  obtain ⟨c,d,f⟩ := P.supplies (S:=T.system G) (s:=s) e
  refine ⟨4+c+3*d,fun a ha L => ?_⟩
  obtain ⟨J,j,t,p,b⟩ := f a ha L
  refine ⟨J,j,t,p,Nat.le_trans b (Nat.pow_le_pow_right (by decide) ?_)⟩
  unfold digits
  grind

theorem padded (hs : C.slots ≤ s) (empty : T.member s = fun _ _ => True) :
    Available C k G T s 5 := by
  intro a ha L
  let rs : List (List (Packet C k G) → Data) := [fun _ => zero]
  have h : Described L (fun b z => Varies (T.system G) s z (asks T s b))
      ((T.system G).member s) (draws a 0) 0 rs := by
    intro xs _ _ y
    refine ⟨_,List.mem_cons_self,[],List.nil_sublist _,Nat.zero_le _,?_,fun b _ v => ?_⟩
    · change T.member s zero y
      rw [empty]; trivial
    · obtain ⟨_,_,_,_,ne⟩ := v
      exact ne (by simp [asks,Nat.not_lt.mpr hs])
  obtain ⟨J,j,t,p,b⟩ := design L (asks T s) rs 0 a ha h
  refine ⟨J,j,t,p,Nat.le_trans b (Nat.pow_le_pow_right (by decide) ?_)⟩
  simp [digits,rs]
  omega

theorem simultaneous (C : Calendar) (k G : Nat) :
    ∃ T K, ∀ s, Available C k G T s K := by
  obtain ⟨T,empty,good⟩ := tower C k G
  have finite (n : Nat) (hn : n ≤ C.slots) :
      ∃ K, 5 ≤ K ∧ ∀ s < n, Available C k G T s K := by
    induction n with
    | zero => exact ⟨5,by omega,fun _ h => False.elim (by omega)⟩
    | succ n ih =>
      obtain ⟨b,hb,v⟩ := ih (by omega)
      obtain ⟨c,w⟩ := fits_available (good n hn)
      refine ⟨b+c,by omega,fun s hs => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl|lt
      · exact w.mono (by omega)
      · exact (v _ lt).mono (by omega)
  obtain ⟨K,h,t⟩ := finite C.slots (Nat.le_refl _)
  refine ⟨T,K,fun s => ?_⟩
  by_cases b : s < C.slots
  · exact t _ b
  · exact (padded (Nat.le_of_not_lt b) (empty _ (Nat.le_of_not_lt b))).mono h

end EH26.Cells
