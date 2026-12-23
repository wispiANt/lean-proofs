module
public import FourHoles.Sharp.Reduction
import Mathlib.Tactic.Ring
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
noncomputable section
def reflection : Chart where
  w _ := 1
  num p i := if i = 0 then -p 0 else p 1
  wl := by intro x y a b h; simpa using h.symm
  nl := by
    intro i x y a b h
    split <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring

def flip (p : Point) := reflection.map p
namespace Mirror
variable {A B R : Finset Point} {a b c z : Point} {n : Nat} (d : Drawing n)
@[simp] theorem x (a : Point) : flip a 0 = -a 0 := by simp [flip,reflection,Chart.map]
@[simp] theorem y (a : Point) : flip a 1 = a 1 := by simp [flip,reflection,Chart.map]
theorem inj : Function.Injective flip := by
  intro a b e
  funext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · simpa using congrFun e 0
  simpa using congrFun e 1
theorem domain (S : Set Point) : S ⊆ reflection.domain := fun _ _ => (zero_lt_one : (0 : ℝ) < 1)
theorem det (a b c : Point) : area (flip a) (flip b) (flip c) = area c b a := by
  simp [area]
  ring
theorem neg (a b c : Point) : area (flip a) (flip b) (flip c) = -area a b c := by
  simp [area]
  ring
theorem pre : precedes (flip a) (flip b) (flip z) ↔ precedes b a z := by
  unfold precedes
  rw [neg,reverseArea a b z]
theorem fc : flip a ∈ A.image flip ↔ a ∈ A := by
  constructor
  · intro t
    obtain ⟨p,hp,e⟩ := Finset.mem_image.mp t
    exact inj e ▸ hp
  exact Finset.mem_image_of_mem _

theorem clear (h : Clear (A.image flip) (flip z) (flip a) (flip b)) : Clear A z b a := by
  intro p hp u v t
  exact h _ (fc.mpr hp) (pre.mpr v) (pre.mpr u) (by unfold Turn; rw [det]; exact t)

theorem profile {t} (h : Profile A R z t) : Profile (A.image flip) (R.image flip) (flip z) t := by
  constructor
  · rintro ⟨p,hp,q,hq,u,w,c,d⟩
    obtain ⟨p,mp,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q,mq,rfl⟩ := Finset.mem_image.mp hq
    exact h.pair ⟨_,mq,_,mp,pre.mp u,clear w,fc.symm.trans d,fc.symm.trans c⟩
  · intro u p hp q hq r hr pq qr pr cap g f cp cq cr
    obtain ⟨p,mp,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q,mq,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨r,mr,rfl⟩ := Finset.mem_image.mp hr
    rw [det] at cap
    exact h.triple u _ mr _ mq _ mp (pre.mp qr) (pre.mp pq) (pre.mp pr) cap
      (clear f) (clear g) (fc.symm.trans cr) (fc.symm.trans cq) (fc.symm.trans cp)

theorem misses (h : Misses A B) : Misses (A.image flip) (B.image flip) := by
  intro a ha b hb ne p hp
  obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b,mb,rfl⟩ := Finset.mem_image.mp hb
  rw [Finset.coe_image] at hp
  change p ∈ convexHull ℝ (reflection.map '' (B : Set Point)) at hp
  rw [reflection.hull (domain _)] at hp
  obtain ⟨p,mp,rfl⟩ := hp
  change area _ _ (flip p) ≠ 0
  rw [neg]
  exact neg_ne_zero.mpr (h _ ma _ mb (fun e => ne (congrArg flip e)) _ mp)

theorem position (h : GeneralPosition A) : GeneralPosition (A.image flip) := by
  apply reflection.mapGP inj.injOn _ h
  intro a _ b _ c _ nz
  change area (flip a) (flip b) (flip c) ≠ 0
  rw [neg]
  exact neg_ne_zero.mpr nz

theorem siblings (h : Siblings A B) : Siblings (A.image flip) (B.image flip) :=
  ⟨reflection.mapDisjoint inj.injOn h.dis,by rw [←Finset.image_union]; exact position h.gp,
    misses h.ab,misses h.ba⟩
end Mirror
end
end FourHoles.CornerGeometry
