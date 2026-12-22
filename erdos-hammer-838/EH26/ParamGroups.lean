module

public import EH26.BandSource
public import EH26.ParamSupply

/-! Divide the band clock into contiguous pieces. Reverse their indices
to respect the increasing slope convention of Marker.Terminal. -/

@[expose] public section
namespace EH26.Param
open Band Registers Erdos838.Core EH25.Geo

def stride (q G : Nat) := q/G+1
def group (q G i : Nat) := G-1-i/stride q G

variable {q G i j : Nat}

theorem index_lt (p : 0 < G) (h : i < q) : i/stride q G < G := by
  rw [Nat.div_lt_iff_lt_mul (show 0 < stride q G from Nat.succ_pos _),Nat.mul_comm]
  exact Nat.lt_trans h ((Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _))

theorem group_lt (p : 0 < G) (q i : Nat) : group q G i < G := by
  exact Nat.lt_of_le_of_lt (Nat.sub_le ..) (Nat.sub_lt p (by decide))

theorem group_order (h : group q G i < group q G j) : j < i := by
  apply Nat.lt_of_not_ge
  intro e
  have := Nat.div_le_div_right (c:=stride q G) e
  unfold group at h
  omega

theorem group_size (q : Nat) (p : 0 < G) (g : Nat) :
    (part (List.range q) (group q G) g).length ≤ stride q G := by
  let w := stride q G
  let start := (G-1-g)*w
  have u : part (List.range q) (group q G) g ⊆ List.range' start w := by
    intro x hx
    obtain ⟨h,e⟩ := List.mem_filter.mp hx
    have a := index_lt p (List.mem_range.mp h)
    have t := of_decide_eq_true e
    unfold group at t
    have eq : G-1-g = x/w := by
      have := Nat.zero_le (x/stride q G)
      unfold w; omega
    have z := Nat.lt_mul_div_succ x (show 0 < w from Nat.succ_pos _)
    rw [Nat.mul_comm,Nat.succ_mul] at z
    rw [List.mem_range'_1]
    unfold start
    rw [eq]
    exact ⟨Nat.div_mul_le_self ..,z⟩
  have b := Geo.cover (List.nodup_range.filter _) u
  rwa [List.length_range'] at b

theorem group_balance {T : Type} (ts : List T) (band : T → Nat)
    (p : 0 < G) (h : G ≤ q) (inside : ∀ t ∈ ts, band t < q)
    (balanced : ∀ i < q, (q:Rat)*freq ts band i = ts.length) (g : Nat) :
    ((ts.filter (fun t => decide (group q G (band t) = g))).length:Rat) ≤
      (ts.length:Rat)*(2/(G:Rat)) := by
  let f := fun i => if group q G i = g then (1:Rat) else 0
  have u := EH25.Opt.Log.group ts (List.range q) band List.nodup_range
    (fun t ht => List.mem_range.mpr (inside t ht)) f
  have r : (q:Rat)*total ts (fun t => f (band t)) = (ts.length:Rat)*total (List.range q) f := by
    rw [u,← total_mul,← total_mul]
    apply total_eq
    intro i hi
    rw [← Rat.mul_assoc,balanced i (List.mem_range.mp hi)]
  change (q:Rat)*freq ts (group q G ∘ band) g =
    (ts.length:Rat)*freq (List.range q) (group q G) g at r
  rw [freq_len,freq_len] at r
  have s := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (group_size q p g))
    (Rat.natCast_nonneg (a:=ts.length))
  have e : stride q G*G ≤ 2*q := by
    have := Nat.div_mul_le_self q G
    rw [stride,Nat.succ_mul]; omega
  have w := Rat.natCast_le_natCast.mpr e
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at w
  have a := Rat.mul_le_mul_of_nonneg_left w (Rat.natCast_nonneg (a:=ts.length))
  rw [← r] at s
  have b := Rat.mul_le_mul_of_nonneg_right s
    (Rat.natCast_nonneg (a:=G))
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (show 0 < q by omega))
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr p)
  rw [Rat.mul_assoc (q:Rat) ((ts.length:Rat)*_),Rat.mul_assoc (ts.length:Rat),
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr p))]
  exact Rat.le_trans b (by grind)

end EH26.Param
