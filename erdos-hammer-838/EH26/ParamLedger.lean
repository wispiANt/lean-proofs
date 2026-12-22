module

public import EH26.ParamChoice

/-! Pass from a retained path mass to an integer split cutoff. The
number of trees controls the single bit lost in Ledger.settings. -/

@[expose] public section
namespace EH26.Param
open EH25.Opt EH25.Geo Erdos838.Core Extract

variable {k n B G Z d A m q N : Nat} {ρ e : Rat}

structure Threshold (ρ : Rat) (N a : Nat) : Prop where
  positive : 0 < a
  paid : (N:Rat)*ρ ≤ a
  least : ∀ j : Nat, (N:Rat)*ρ ≤ j → a ≤ j

theorem threshold (hn : 0 < N) (p : 0 < ρ) : ∃ a, Threshold ρ N a := by
  have u := Rat.mul_pos (Rat.natCast_pos.mpr hn) p
  obtain ⟨t,v⟩ := Sweep.Scalar.Field.Uni.R.arch ((N:Rat)*ρ)
  obtain ⟨a,h,b⟩ := Geo.least (P:=fun i => (N:Rat)*ρ ≤ i) ⟨t,Rat.le_of_lt v⟩
  exact ⟨a,Rat.natCast_pos.mp (by grind),h,b⟩

variable {T X : Type} {L : Ledger T X}

theorem Threshold.split {a : Nat} (w : Threshold ρ N a) (xs : List X) (h b : X → Nat)
    (x y : X) (hx : x ∈ xs) (hy : y ∈ xs) (old : h x = h y) (new : b x ≠ b y)
    (p : (N:Rat)*ρ ≤ freq xs (EH25.Geo.pair h b) (h x,b x))
    (r : (N:Rat)*ρ ≤ freq xs (EH25.Geo.pair h b) (h y,b y)) :
    Split xs h b a := by
  rw [Registers.freq_len] at p r
  refine ⟨x,hx,y,hy,old,new,?_,?_⟩ <;> rw [Registers.freq_len] <;>
    apply Rat.natCast_le_natCast.mpr <;> apply w.least
  · exact p
  · exact r

theorem trees_bound (ts : List T) (nt : 0 < ts.length) (band : T → Nat)
    (inside : ∀ t ∈ ts, band t < q)
    (balanced : ∀ i < q, (q:Rat)*freq ts band i = ts.length) : q ≤ ts.length := by
  obtain ⟨t,ht⟩ := List.exists_mem_of_length_pos nt
  have h := balanced _ (inside _ ht)
  have u := freq_p ts band t ht
  rw [Registers.freq_len] at u h
  rw [← Rat.natCast_mul] at h
  have e := Rat.natCast_inj.mp h
  rw [← e]
  exact Nat.le_mul_of_pos_right _ (Rat.natCast_pos.mp u)

def error (A N m : Nat) := (N:Rat)*A*radius m

theorem estimate (L : Ledger T X) (s m : Nat)
    (h : (L.slot s).as.length + (L.slot s).bs.length ≤ A) :
    (L.slot s).error m ≤ error A L.N m := by
  have v := Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) (Rat.le_of_lt (radius_pos m)))
    (Rat.natCast_nonneg (a:=L.N))
  rw [Rat.natCast_add] at v
  unfold Slot.error Log.censusError error
  grind

theorem Choice.group_cost (u : Choice k n B ρ e G Z) : 2/(G:Rat) ≤ e := by
  have p := Rat.natCast_pos.mpr u.groups
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.mul_comm]
  exact u.spread

theorem Choice.round_cost (u : Choice k n B ρ e G Z) (many : G ≤ L.trees.length)
    (h : (L.N:Rat)*ρ ≤ L.cutoff) (marg : (A:Rat)*radius m ≤ ρ*e) :
    ((L.trees.length:Rat)*error A L.N m + 1)/L.denom ≤ 2*e := by
  have pos := L.denom_pos
  have t : G ≤ L.cutoff*L.trees.length :=
    Nat.le_trans many (Nat.le_mul_of_pos_left _ L.positive)
  have s := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr t) (Rat.le_of_lt u.pos)
  rw [Rat.natCast_mul] at s
  have a := Rat.le_trans u.spread s
  have b := Rat.mul_le_mul_of_nonneg_left marg (Rat.natCast_nonneg (a:=L.N))
  have c := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt u.pos)
  have w := Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans b (show (L.N:Rat)*(ρ*e) ≤ L.cutoff*e by rw [← Rat.mul_assoc]; exact c))
    (Rat.natCast_nonneg (a:=L.trees.length))
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  unfold Ledger.denom error
  grind

theorem Choice.slot_cost (u : Choice k n B ρ e G Z) (h : (L.N:Rat)*ρ ≤ L.cutoff)
    {x : Rat} (px : 0 < x) (s : 1 ≤ x*inverseScale k) :
    L.slope x * (2*(unit k/(Z:Rat))) ≤ e := by
  have p := Rat.natCast_pos.mpr L.positive
  have g : 0 < (inverseScale k:Rat) := by
    have t : 0 < mBase k := by unfold mBase; omega
    exact Rat.natCast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide) t) t)
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos p px)
  rw [← Rat.mul_assoc,Ledger.slope,Rat.mul_comm ((L.cutoff:Rat)*x) ((L.N:Rat)/_),
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos p px))]
  apply Rat.le_of_mul_le_mul_right _ g
  have t := Rat.mul_le_mul_of_nonneg_left u.thin (Rat.natCast_nonneg (a:=L.N))
  have a := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt u.pos)
  have b := Rat.mul_le_mul_of_nonneg_left s (Rat.le_of_lt (Rat.mul_pos p u.pos))
  grind

end EH26.Param
