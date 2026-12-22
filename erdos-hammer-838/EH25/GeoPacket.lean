module

public import EH25.GeoArrangement
public import EH25.GeoCover

@[expose] public section
namespace EH25.Geo.Cutting
open Erdos838.Geometry
open Erdos838.Extraction.Plane
open Erdos838.Core

def side (f : Line) (p : Point) := decide (0 < f.val p)

def Strict (fs : List Line) (xs : List Point) := ∀ f ∈ fs, ∀ x ∈ xs, f.val x ≠ 0
def Same (fs : List Line) (xs : List Point) :=
  ∀ x ∈ xs, ∀ y ∈ xs, ∀ f ∈ fs, side f x = side f y

theorem split_mass {X : Type} (xs : List X) (w : X → Rat) (p : X → Bool) :
    total (xs.filter p) w + total (xs.filter fun x => !p x) w = total xs w := by
  induction xs with
  | nil => simp [total,Rat.zero_add]
  | cons x xs ih =>
    rw [List.filter_cons,List.filter_cons,total]
    cases h : p x <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,
      if_true,total] <;> grind

theorem large (fs : List Line) (xs : List Point) (w : Point → Rat) (T : Rat) (V : Region)
    (nonneg : 0 ≤ T) (strict : Strict fs xs) (inside : ∀ x ∈ xs, V x)
    (mass : (cells fs V:Rat)*T < total xs w) :
    ∃ ys, ys.Sublist xs ∧ T < total ys w ∧ Same fs ys := by
  induction fs generalizing xs V with
  | nil =>
    by_cases ne : xs = []
    · rw [ne,total] at mass
      exact False.elim (Rat.not_lt.mpr (Rat.mul_nonneg Rat.natCast_nonneg nonneg) mass)
    · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
      rw [cells,if_pos (show ∃ x,V x from ⟨x,inside x hx⟩),Rat.natCast_ofNat,Rat.one_mul] at mass
      exact ⟨xs,List.Sublist.refl _,mass,by simp [Same]⟩
  | cons f fs ih =>
    let hi := xs.filter (side f)
    let lo := xs.filter (fun x => !side f x)
    have str (ys : List Point) (sub : ys.Sublist xs) : Strict fs ys :=
      fun g hg x hx => strict g (by simp [hg]) x (sub.subset hx)
    have u : hi.Sublist xs := List.filter_sublist
    have d : lo.Sublist xs := List.filter_sublist
    have part : total hi w + total lo w = total xs w := split_mass xs w (side f)
    rw [cells,Rat.natCast_add] at mass
    by_cases big : (cells fs (pos f V):Rat)*T < total hi w
    · have a : ∀ x ∈ hi, pos f V x := by
        intro x hx
        obtain ⟨j,k⟩ := List.mem_filter.mp hx
        exact ⟨inside x j,of_decide_eq_true k⟩
      obtain ⟨ys,s,t,same⟩ := ih hi _ (str hi u) a big
      refine ⟨ys,s.trans u,t,?_⟩
      intro x hx y hy g hg
      rcases List.mem_cons.mp hg with rfl|h
      · exact (List.mem_filter.mp (s.subset hx)).2.trans (List.mem_filter.mp (s.subset hy)).2.symm
      · exact same x hx y hy g h
    · have small : (cells fs (neg f V):Rat)*T < total lo w := by grind
      have a : ∀ x ∈ lo, neg f V x := by
        intro x hx
        obtain ⟨j,k⟩ := List.mem_filter.mp hx
        have z := strict f (by simp) x j
        have e : ¬0 < f.val x := by simpa [side] using k
        exact ⟨inside x j,by grind⟩
      obtain ⟨ys,s,t,same⟩ := ih lo _ (str lo d) a small
      refine ⟨ys,s.trans d,t,?_⟩
      intro x hx y hy g hg
      rcases List.mem_cons.mp hg with rfl|h
      · have ex := (List.mem_filter.mp (s.subset hx)).2
        have ey := (List.mem_filter.mp (s.subset hy)).2
        simp at ex ey
        exact ex.trans ey.symm
      · exact same x hx y hy g h

/-- Trim a large class to the required packet mass. -/
theorem trim (xs : List Point) (w : Point → Rat) (T : Rat) (ht : 0 < T)
    (light : ∀ x ∈ xs, w x ≤ T) (mass : T ≤ total xs w) :
    ∃ ys, ys.Sublist xs ∧ T ≤ total ys w ∧ total ys w ≤ 2*T := by
  induction xs with
  | nil => rw [total] at mass;grind
  | cons x xs ih =>
    by_cases h : T ≤ total xs w
    · obtain ⟨ys,s,a,b⟩ := ih (fun y hy => light y (by simp [hy])) h
      exact ⟨ys,.cons _ s,a,b⟩
    · have := light x (by simp)
      exact ⟨x::xs,List.Sublist.refl _,mass,by rw [total];grind⟩

def cuts (xs : List Point) (f : Line) : Bool :=
  xs.any (fun p => decide (0 < f.val p)) && xs.any (fun p => decide (f.val p < 0))

theorem cut_iff (xs : List Point) (f : Line) :
    cuts xs f ↔ (∃ p ∈ xs, 0 < f.val p) ∧ (∃ q ∈ xs, f.val q < 0) := by
  simp [cuts,List.any_eq_true]

/-- The cap and cup budgets are used only through this hypothesis. -/
def Generators (xs : List Point) (h : Nat) := ∀ ys : List Point, ys.Sublist xs →
  ∃ vs : List Point, vs.length ≤ h ∧ (∀ v ∈ vs, v ∈ ys) ∧
    ∀ y ∈ ys, Hull (fun z => z ∈ vs) y

theorem anchor (ys vs : List Point) (p : Point) (f : Line)
    (gen : ∀ y ∈ ys, Hull (fun z => z ∈ vs) y) (hit : cuts ys f) :
    ∃ v ∈ vs, differs side (p,v) f := by
  obtain ⟨⟨x,hx,a⟩,⟨y,hy,b⟩⟩ := (cut_iff ys f).mp hit
  by_cases e : 0 < f.val p
  · have af : Affine (fun z => -f.val z) := by
      intro t u v
      dsimp only
      rw [f.affine]
      grind
    obtain ⟨v,hv,q⟩ := witness af (gen y hy) (by grind)
    have z : ¬0 < f.val v := by grind
    exact ⟨v,hv,by simp [differs,side,e,z]⟩
  · obtain ⟨v,hv,q⟩ := witness f.affine (gen x hx) a
    exact ⟨v,hv,by simp [differs,side,e,q]⟩

/-- A packet exists at every positive weighting of the representatives.
A strict sign class is found by a deterministic pair-cover argument.
No triangulation or independent random sample is needed. -/
theorem packet (fs : List Line) (xs : List Point) (w : Line → Rat) (μ : Point → Rat)
    (ε T : Rat) (s h : Nat) (ne : fs ≠ []) (p : ∀ f ∈ fs, 0 < w f)
    (he : 0 ≤ ε) (ue : ε ≤ 1) (ht : 0 < T)
    (room : (1-ε)^s*((pairs xs).length:Rat) < 1)
    (mass : (((s+1)*(s+1):Nat):Rat)*T < total xs μ)
    (light : ∀ x ∈ xs, μ x ≤ T) (strict : Strict fs xs) (gen : Generators xs h) :
    ∃ ys, ys.Sublist xs ∧ T ≤ total ys μ ∧ total ys μ ≤ 2*T ∧
      charged fs w (cuts ys) ≤ ((h:Rat)*ε)*total fs w := by
  obtain ⟨us,len,sub,cover⟩ := pairs_cover fs xs w side ε ne p ue s room
  let V : Region := fun _ => True
  have cv : Convex V := by intro _ _ _ _ _ _ _;trivial
  have count := plane_count us cv
  rw [len] at count
  have bound := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr count)
    (Rat.le_of_lt ht)
  have big : (cells us V:Rat)*T < total xs μ := by grind
  obtain ⟨zs,z,gt,same⟩ := large us xs μ T V (Rat.le_of_lt ht)
    (fun f hf => strict f (sub f hf)) (by intro _ _;trivial) big
  obtain ⟨ys,y,a,b⟩ := trim zs μ T ht (fun x hx => light x (z.subset hx)) (Rat.le_of_lt gt)
  have all := y.trans z
  obtain ⟨vs,size,inside,hull⟩ := gen ys all
  have yn : ys ≠ [] := by intro e;rw [e,total] at a;grind
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ yn
  have nn : ∀ f ∈ fs, 0 ≤ w f := fun f hf => Rat.le_of_lt (p f hf)
  have first := union fs vs w (cuts ys) (fun u => differs side (v,u)) nn
    (fun f _ => anchor ys vs v f hull)
  have each (u : Point) (hu : u ∈ vs) :
      charged fs w (differs side (v,u)) ≤ ε*total fs w :=
    cover v (all.subset hv) u (all.subset (inside u hu))
      (same v (y.subset hv) u (y.subset (inside u hu)))
  have price := total_mono_bound vs _ _ each
  have last := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size)
    (Rat.mul_nonneg he (total_nonneg fs w nn))
  exact ⟨ys,all,a,b,by rw [Rat.mul_assoc]; exact Rat.le_trans first (Rat.le_trans price last)⟩

end EH25.Geo.Cutting
