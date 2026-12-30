module
public import HY.Prices
public import HY.Double

@[expose] public section
namespace HenningYeo.Prices
open Finset

def labels : List ℕ := [1,2,3,4,5]
def unitAt (j : ℕ) := if j = 0 then 0 else 4 ^ (j-1)
def freq (b j : ℕ) := b / unitAt j % 4
def degree (b : ℕ) := freq b 1 + freq b 2 + freq b 3 + freq b 4 + freq b 5
def active (b : ℕ) := labels.filter (fun j => 0 < freq b j)

theorem label_iff {j : ℕ} : j ∈ labels ↔ 1 ≤ j ∧ j ≤ 5 := by
  simp [labels]; omega

theorem active_iff {b j : ℕ} : j ∈ active b ↔ j ∈ labels ∧ 0 < freq b j := by
  simp [active]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem extend_check : (profiles.all fun b => if degree b < 3 then
    labels.all fun i => decide (unitAt i + b ∈ profiles ∧
      degree (unitAt i + b) = degree b + 1) &&
      labels.all fun j => decide (freq (unitAt i+b) j =
        (if i = j then 1 else 0) + freq b j)
    else true) = true := by decide +kernel

variable {β : Type*}
def encode (s : Finset β) (f : β → ℕ) := ∑ v ∈ s, unitAt (f v)

theorem encode_spec {s : Finset β} (f : β → ℕ) (size : s.card ≤ 3)
    (ok : ∀ v ∈ s, f v ∈ labels) :
    encode s f ∈ profiles ∧ degree (encode s f) = s.card ∧
    ∀ j ∈ labels, freq (encode s f) j = (s.filter fun v => f v = j).card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp only [encode,sum_empty]; decide,by simp only [encode,sum_empty,card_empty]; decide,?_⟩
    intro j _
    simp [encode,freq]
  | @insert v s hv ih =>
    rw [card_insert_of_notMem hv] at size
    obtain ⟨p,d,a⟩ := ih (by omega) (fun u hu => ok u (mem_insert_of_mem hu))
    have r := List.all_eq_true.mp extend_check _ p
    rw [ite_eq_left (show degree (encode s f) < 3 by omega)] at r
    have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp r _ (ok v (mem_insert_self ..)))
    rw [show encode (insert v s) f = unitAt (f v) + encode s f from sum_insert hv,
      card_insert_of_notMem hv]
    obtain ⟨hp,hd⟩ := of_decide_eq_true h.1
    refine ⟨hp,hd.trans (congrArg (· + 1) d),?_⟩
    intro j hj
    rw [of_decide_eq_true (List.all_eq_true.mp h.2 _ hj),a j hj,filter_insert]
    split
    · rw [card_insert_of_notMem (by simp [hv])]; omega
    · simp_all

variable {α : Type*} [DecidableEq α] {V T : Finset α} {E : Finset (Finset α)}

def star (E : Finset (Finset α)) (x : α) := E.filter (fun e => x ∈ e)
def mult (T e : Finset α) := (e ∩ T).card
def profile (E : Finset (Finset α)) (T : Finset α) (x : α) :=
  encode (star E x) (mult T)

theorem mult_label (h : Five V E) (t : Minimum V E T) {e} (he : e ∈ E) :
    mult T e ∈ labels := by
  obtain ⟨x,hx,hxe⟩ := t.2.1 e he
  exact label_iff.mpr ⟨card_pos.mpr ⟨x,mem_inter.mpr ⟨hxe,hx⟩⟩,
    (card_le_card inter_subset_left).trans_eq (h e he).2⟩

theorem profile_spec (h : Five V E) (t : Minimum V E T) (bd : Bounded V E 3)
    {x} (hx : x ∈ V) :
    profile E T x ∈ profiles ∧ degree (profile E T x) = (star E x).card ∧
    ∀ j ∈ labels, freq (profile E T x) j =
      ((star E x).filter fun e => mult T e = j).card :=
  encode_spec _ (bd x hx) fun _ he => mult_label h t (mem_filter.mp he).1

end HenningYeo.Prices
