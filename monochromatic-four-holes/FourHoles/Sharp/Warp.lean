module
public import FourHoles.Sharp.Lateral
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {n : Nat} {s : ℝ} {z : Point} {d e : Drawing n}

structure Warp (d e : Drawing n) (z : Point) (s : ℝ) : Prop where
  color : ∀ i, i < n → (e.red i ↔ d.red i)
  sign : ∀ i j k, i < n → j < n → k < n → (e.up i j k ↔ d.up i j k)
  height : ∀ i j, i < n → j < n → (e.below i j ↔ 0 < s * area (d.p i) (d.p j) z)

theorem warp (ne : s ≠ 0) (sub : (↑(d.R ∪ d.B : Finset Point) : Set Point) ⊆ (lateral z s).domain) :
    ∃ e : Drawing n, Warp d e z s := by
  let f := lateral z s
  have inj := (lateral.injective ne).mono sub
  have dom : ∀ i, i < n → d.p i ∈ f.domain := fun i h => sub (d.mem h)
  have cov : ∀ p, p ∈ d.R.image f.map ∪ d.B.image f.map ↔ ∃ i < n, f.map (d.p i) = p := by
    intro p
    rw [← Finset.image_union,Finset.mem_image]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨i,hi,rfl⟩ := (d.cover _).mp ha
      exact ⟨i,hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨_,d.mem hi,rfl⟩
  have gp : GeneralPosition (d.R.image f.map ∪ d.B.image f.map) := by
    rw [← Finset.image_union]
    apply f.mapGP inj _ d.gp
    intro a ha b hb c hc nz
    rw [lateral.det (sub ha) (sub hb) (sub hc)]
    exact div_ne_zero (mul_ne_zero (sq_pos_of_ne_zero ne).ne' nz)
      (mul_ne_zero (mul_ne_zero (ne_of_gt (sub ha)) (ne_of_gt (sub hb))) (ne_of_gt (sub hc)))
  let e : Drawing n := ⟨fun i => f.map (d.p i),_,_,f.mapDisjoint inj d.disj,cov,
    fun a b => (lateral.strictX ne (dom _ (a.trans b)) (dom _ b)).mpr (d.sorted a b),
    gp,f.mapAvoid sub inj d.avoids⟩
  refine ⟨e,?_,fun _ _ _ a b c => lateral.orient ne (dom _ a) (dom _ b) (dom _ c),
    fun _ _ a b => lateral.strictY (dom _ a) (dom _ b)⟩
  intro i hi
  change f.map (d.p i) ∈ d.R.image f.map ↔ d.p i ∈ d.R
  constructor
  · intro t
    obtain ⟨p,hp,eq⟩ := Finset.mem_image.mp t
    rw [←inj (Finset.mem_union_left _ hp) (d.mem hi) eq]
    exact hp
  exact Finset.mem_image_of_mem _

namespace Warp
variable (w : Warp d e z s)
include w
theorem hiddenIff {i j} (hi : i < n) (hj : j < n) : hidden e i j ↔ hidden d i j := by
  constructor
  · rintro ⟨k,a,b,t⟩
    exact ⟨k,a,b,(w.sign i k j hi (b.trans hj) hj).mp t⟩
  · rintro ⟨k,a,b,t⟩
    exact ⟨k,a,b,(w.sign i k j hi (b.trans hj) hj).mpr t⟩

theorem bottom (lo : Bottom d) : Bottom e := by
  constructor
  · intro i j a b p q
    exact (w.hiddenIff (a.trans b) b).mpr (lo.pair _ _ a b ((w.color _ (a.trans b)).mp p)
      ((w.color _ b).mp q))
  · intro i j k a b c p q r f
    have hi := a.trans (b.trans c)
    have hj := b.trans c
    exact (lo.cap _ _ _ a b c (mt (w.color i hi).mpr p) (mt (w.color j hj).mpr q)
      (mt (w.color k c).mpr r) (mt (w.sign i j k hi hj c).mpr f)).imp
      (w.hiddenIff hi hj).mpr (w.hiddenIff hj c).mpr
end Warp
end FourHoles.CornerGeometry
