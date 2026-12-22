module

public import EH26.MarkerDesign

/-! The auxiliary experiment and the bound.
After fixing the ordinary trajectory, the band still has its original
law. In the experiment the previous cell vector and menu index are
drawn. On the actual path the cell vector is fixed by the trajectory,
and a bad earlier marker test can use any one of the menu entries. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open Erdos838.Core EH25.Geo

variable {A D B W E I P Ω : Type} {S : System D} {s : Nat}

namespace Dist
variable (L : Dist A)

theorem nn {f : A → Rat} (h : ∀ x ∈ L.atoms, 0 ≤ f x) : 0 ≤ L.mean f :=
  total_nonneg _ _ fun _ hx => Rat.mul_nonneg (L.nonneg _ hx) (h _ hx)

theorem atom {f : A → Rat} {x : A} (h : ∀ a ∈ L.atoms, 0 ≤ f a)
    (hx : x ∈ L.atoms) : L.prob x * f x ≤ L.mean f :=
  Cutting.item_le (w:=fun a => L.prob a * f a)
    (fun _ ha => Rat.mul_nonneg (L.nonneg _ ha) (h _ ha)) hx

theorem fix {f : A → Rat} {x : A} {m : Rat} (h : ∀ a ∈ L.atoms, 0 ≤ f a)
    (hx : x ∈ L.atoms) (p : 0 ≤ m) (mass : 1 ≤ m*L.prob x) : f x ≤ m*L.mean f := by
  have l := Rat.mul_le_mul_of_nonneg_right mass (h _ hx)
  have r := Rat.mul_le_mul_of_nonneg_left (L.atom h hx) p
  grind

end Dist

/-- Uniform sampling over at most N and M choices is a special
case of the two lower bounds on atom weights. The history law
must be the same in the simulation and on the ordinary trajectory. -/
structure Simulation (B W E I : Type) (J : Design A S s) (N M : Rat) where
  bands : Dist B
  cells : B → Dist W
  history : B → W → Dist E
  entry : B → W → E → Dist I
  record : B → W → E → I → A
  menu : B → W → E → List (D → Prop)
  represents : ∀ b ∈ bands.atoms, ∀ v ∈ (cells b).atoms, ∀ e ∈ (history b v).atoms,
    ∀ f ∈ menu b v e, ∃ i ∈ (entry b v e).atoms, J.test (record b v e i) = f
  vectors : ∀ b ∈ bands.atoms, ∀ v ∈ (cells b).atoms, 1 ≤ N*(cells b).prob v
  indices : ∀ b ∈ bands.atoms, ∀ v ∈ (cells b).atoms, ∀ e ∈ (history b v).atoms,
    ∀ i ∈ (entry b v e).atoms, 1 ≤ M*(entry b v e).prob i
  law : ∀ f, J.law.mean f = bands.mean (fun b => (cells b).mean fun v =>
    (history b v).mean fun e => (entry b v e).mean fun i => f (record b v e i))

namespace Simulation
variable {J : Design A S s} {N M : Rat} (T : Simulation B W E I J N M)

noncomputable def risk (z : D) (b : B) (v : W) (e : E) :=
  (T.entry b v e).mean fun i => flagOf (Varies S s z (J.test (T.record b v e i)))

theorem index (z : D) (hm : 0 ≤ M) (b : B) (hb : b ∈ T.bands.atoms)
    (v : W) (hv : v ∈ (T.cells b).atoms) (e : E) (he : e ∈ (T.history b v).atoms) :
    flagOf (∃ f ∈ T.menu b v e, Varies S s z f) ≤ M*T.risk z b v e := by
  by_cases bad : ∃ f ∈ T.menu b v e, Varies S s z f
  · rw [flag_hit bad]
    obtain ⟨f,hf,p⟩ := bad
    obtain ⟨i,hi,rfl⟩ := T.represents b hb v hv e he f hf
    have u := (T.entry b v e).fix
      (f:=fun i => flagOf (Varies S s z (J.test (T.record b v e i))))
      (fun _ _ => flag_nn _) hi hm (T.indices b hb v hv e he i hi)
    rwa [flag_hit p] at u
  · rw [flagOf,if_neg bad]
    exact Rat.mul_nonneg hm ((T.entry b v e).nn (fun _ _ => flag_nn _))

noncomputable def actual (z : D) (known : B → W) :=
  T.bands.mean fun b => (T.history b (known b)).mean fun e =>
    flagOf (∃ f ∈ T.menu b (known b) e, Varies S s z f)

theorem compare (z : D) (hn : 0 ≤ N) (hm : 0 ≤ M)
    (known : B → W) (possible : ∀ b ∈ T.bands.atoms, known b ∈ (T.cells b).atoms) :
    T.actual z known ≤ (M*N)*J.mass z := by
  unfold Design.mass Dist.rate actual
  rw [T.law,← T.bands.scale]
  apply T.bands.mono
  intro b hb
  let f : W → Rat := fun v => (T.history b v).mean (T.risk z b v)
  have nn : ∀ v ∈ (T.cells b).atoms, 0 ≤ f v :=
    fun v _ => (T.history b v).nn (fun e _ => (T.entry b v e).nn (fun _ _ => flag_nn _))
  have v := (T.cells b).fix nn (possible b hb) hn (T.vectors b hb _ (possible b hb))
  apply Rat.le_trans (b:=M*f (known b))
  · unfold f
    rw [← Dist.scale]
    apply Dist.mono
    exact fun e he => T.index z hm b hb _ (possible b hb) e he
  · rw [Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_left v hm

end Simulation
end EH26.Geo.Words.Game.Marker
