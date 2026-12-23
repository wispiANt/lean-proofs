module
public import FourHoles.Sharp.Bottom
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {A B U V : Finset Point} {z v : Point}

theorem obs.misses (ne : z ≠ v) (sub : (↑(U ∪ V : Finset Point) : Set Point) ⊆ (obs z v).domain)
    (m : Misses U V) : Misses (U.image (obs z v).map) (V.image (obs z v).map) := by
  intro a ha b hb neq p hp
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  have dom : (V : Set Point) ⊆ (obs z v).domain :=
    fun _ h => sub (Finset.mem_union_right _ h)
  rw [Finset.coe_image,(obs z v).hull dom] at hp
  obtain ⟨q,hq,rfl⟩ := hp
  have ax := sub (Finset.mem_union_left _ hx)
  have by' := sub (Finset.mem_union_left _ hy)
  have cq := convexHull_min dom (obs z v).convex hq
  rw [obs.determinant ax by' cq]
  exact div_ne_zero (mul_ne_zero (obs.positive ne).ne'
    (m x hx y hy (fun e => neq (congrArg _ e)) q hq))
    (mul_ne_zero (mul_ne_zero (ne_of_gt ax) (ne_of_gt by')) (ne_of_gt cq))

def OrderedGoal : Prop :=
  ∀ n (d : Drawing n) (U V : Finset Point), Bottom d → U ∪ V = d.R ∪ d.B →
    Siblings U V → 22 ≤ U.card → 22 ≤ V.card → False

theorem orderedReduction (bound : OrderedGoal) : LocalGoal := by
  intro R S A B U V dis gp no ab uv sb su sv
  obtain ⟨part,sep,_,_,ma,mb⟩ := ab
  obtain ⟨split,div,_,_,mu,mv⟩ := uv
  have sa : 7 ≤ A.card := by
    have h := Finset.card_le_card (show U ⊆ A by rw [←split]; exact Finset.subset_union_left)
    omega
  have sib : Siblings A B := ⟨sep,by rwa [part],ma,mb⟩
  obtain ⟨X,Y,xy,dxy,nxy,pr⟩ := normalizeColors sib part.symm dis no sa (by omega)
  obtain ⟨z,hz,⟨o⟩⟩ := Outlook.existsView sib xy dxy nxy (by omega) (Finset.card_pos.mp (by omega))
  let f := (obs z o.v).map
  have dom : (↑(U ∪ V : Finset Point) : Set Point) ⊆ (obs z o.v).domain := by
    rw [split]; exact o.dom
  have inj := (obs.injective o.ne).mono dom
  have union : U.image f ∪ V.image f = o.d.R ∪ o.d.B := by
    rw [← Finset.image_union,split,o.image]
  have g : GeneralPosition (U.image f ∪ V.image f) := by rw [union]; exact o.d.gp
  have sib' : Siblings (U.image f) (V.image f) :=
    ⟨(obs z o.v).mapDisjoint inj div,g,obs.misses o.ne dom mu,
      obs.misses o.ne (by rw [Finset.union_comm]; exact dom) mv⟩
  apply bound _ o.d _ _ (o.bottom (pr z hz)) union sib'
  · rwa [Finset.card_image_of_injOn (inj.mono (Finset.coe_subset.mpr Finset.subset_union_left))]
  · rwa [Finset.card_image_of_injOn (inj.mono (Finset.coe_subset.mpr Finset.subset_union_right))]

theorem orderedUpper (bound : OrderedGoal) : Upper := reduction (orderedReduction bound)
end FourHoles.CornerGeometry
