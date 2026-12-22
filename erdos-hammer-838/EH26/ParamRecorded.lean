module

public import EH26.ParamLedger
public import EH26.ParamTerminal

/-! Fill the register from the thinned source and the recorded census.
The chosen slack supplies the collision inequality for every class. -/

@[expose] public section
namespace EH26.Param
open EH25.Opt EH25.Geo Erdos838.Core Extract

variable {k n B G Z d A m q N : Nat} {ρ e ε : Rat} {T X : Type}

theorem Choice.rare (u : Choice k n B ρ e G Z) (L : Ledger T X)
    (many : G ≤ L.trees.length) (width : L.width ≤ B)
    (groups : L.groups ≤ 2/(G:Rat)) (h : (L.N:Rat)*ρ ≤ L.cutoff)
    (marg : (A:Rat)*radius m ≤ ρ*e) {x : Rat} (px : 0 < x) (s : 1 ≤ x*inverseScale k) :
    2*(n:Rat)*n*((L.width:Rat)*(L.base (error A L.N m) +
      L.slope x*(2*(unit k/(Z:Rat))))) ≤ 1 := by
  apply Rat.le_trans _ u.rate
  apply Rat.mul_le_mul_of_nonneg_left _
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg)
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr width)
    (Rat.mul_nonneg (show (0:Rat) ≤ 4 by decide) (Rat.le_of_lt u.pos))
  apply Rat.le_trans _ a
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  have t := u.round_cost many h marg
  have v := u.slot_cost h px s
  have r := u.group_cost
  unfold Ledger.base
  grind

structure Local (S : Band.Source k d) (hm : 0 < m) (ρ : Rat) (G Z A B : Nat) where
  r : Recorded k
  a : r.L.Settings m
  band : r.T → Nat
  inside : ∀ t, band t < S.F.q
  balanced : ∀ i < S.F.q, (S.F.q:Rat)*freq r.L.trees band i = r.L.trees.length
  observed : ∀ t, r.keep t → ∃ R, S.F.Drawn (band t) (r.block t).copy R
  scale : r.scale*d = S.F.q
  width : r.L.width ≤ B
  groups : r.L.groups ≤ 2/(G:Rat)
  count : (r.L.N:Rat)*ρ ≤ r.L.cutoff
  history : History (r.population hm a) m
  c : Clock history
  size : c.windows.Z = Z
  clock : r.L.clock = List.range c.windows.stop
  pre : ∀ s ∈ r.L.clock, ∀ t, c.H s t =
    Log.H (r.L.rows t) (r.L.slot s).as (r.L.history s t) m
  post : ∀ s ∈ r.L.clock, ∀ t, c.H (s+1) t =
    Log.H (r.L.rows t) (r.L.slot s).bs (r.L.branch s t) m
  letters : ∀ s ∈ r.L.clock, (r.L.slot s).as.length + (r.L.slot s).bs.length ≤ A

namespace Local
variable {S : Band.Source k d} {hm : 0 < m} (w : Local S hm ρ G Z A B)
    (hk : 8 ≤ k) (hd : 0 < d) (hg : G ≤ S.F.q)
    (u : Choice k n B ρ e G Z) (marg : (A:Rat)*radius m ≤ ρ*e)
    (tol : ε ≤ unit k/(Z:Rat))

noncomputable def register : Register k n m d ε := by
  have many := Nat.le_trans hg (trees_bound w.r.L.trees w.r.L.nt w.band
    (fun t _ => w.inside t) w.balanced)
  have lim := u.rare w.r.L many w.width w.groups w.count marg w.r.positive
    (source_scale S hd w.scale)
  have eq : w.c.windows.width = unit k/(Z:Rat) := by rw [Intervals.width,w.size]
  exact w.r.register hk hm w.a
    (S.F.bands _ hk w.band w.scale w.inside w.balanced w.observed)
    w.c w.clock w.pre w.post (error A w.r.L.N m)
    (fun s hs => estimate _ _ _ (w.letters s hs)) (by rwa [eq]) (by rwa [eq])

theorem clock_eq : w.r.L.clock = List.range ((k-1)*Z) := by
  rw [w.clock,Intervals.stop,w.size]

theorem slot_load {s : Nat} (hs : s ∈ w.r.L.clock) :
    (w.register hk hd hg u marg tol).load s =
      w.r.scale*(empirical w.r.L.trees w.r.L.nt).mean ((w.r.L.slot s).units m) :=
  w.c.slot_load (w.r.L.slot s) (w.pre s hs) (w.post s hs)

end Local
end EH26.Param
