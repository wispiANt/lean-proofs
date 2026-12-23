module
public import FourHoles.Sharp.Colors
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {A B R S : Finset Point} {z : Point}

theorem Outlook.bottom (o : Outlook A R z) (pr : Profile A R z True) : Bottom o.d := by
  constructor
  · intro i j a b p q
    have hi := a.trans b
    by_contra miss
    exact pr.pair ⟨_,o.mem hi,_,o.mem b,(o.order _ _ hi b).mp a,o.clear hi b miss,
      iff_true_intro ((o.color _ hi).mp p),iff_true_intro ((o.color _ b).mp q)⟩
  · intro i j k a b c p q r t
    have hi := a.trans (b.trans c)
    have hj := b.trans c
    have u := (o.order _ _ hi hj).mp a
    have v := (o.order _ _ hj c).mp b
    have w := (o.order _ _ hi c).mp (a.trans b)
    have neg : area (o.p i) (o.p j) (o.p k) < 0 := by
      have nonpos : area (o.p i) (o.p j) (o.p k) ≤ 0 := le_of_not_gt (mt (o.sign _ _ _ hi hj c).mpr t)
      by_contra bad
      have zero := le_antisymm nonpos (le_of_not_gt bad)
      have g : Turn (o.p i) (o.p j) (o.p k) ∨ Turn (o.p i) (o.p k) (o.p j) := by
        have dg := o.d.nz a b c
        rcases lt_or_gt_of_ne dg with n|n
        · right
          apply (o.sign _ _ _ hi c hj).mp
          unfold Drawing.up Turn
          rw [swapLast,neg_pos]
          exact n
        exact .inl ((o.sign _ _ _ hi hj c).mp n)
      simp [Turn,swapLast (o.p i) (o.p j) (o.p k),zero] at g
    by_contra bad
    exact pr.triple False _ (o.mem hi) _ (o.mem hj) _ (o.mem c) u v w neg
      (o.clear hi hj (fun h => bad (.inl h))) (o.clear hj c (fun h => bad (.inr h)))
      (iff_false_intro (mt (o.color _ hi).mpr p)) (iff_false_intro (mt (o.color _ hj).mpr q))
      (iff_false_intro (mt (o.color _ c).mpr r))

theorem avoidedSwap (no : ¬HasHole R S) : ¬HasHole S R := by
  rintro ⟨q,card,col,ext,emp⟩
  exact no ⟨q,card,col.symm,ext,fun p hp => emp _ hp.symm⟩

theorem colorSwap (eq : R ∪ S = A ∪ B) (dis : Disjoint R S) (pr : Profile A R z False) :
    Profile A S z True := by
  have flip : ∀ x ∈ A, (x ∈ R ↔ x ∉ S) := by
    intro x h
    have t : x ∈ R ∪ S := by rw [eq]; exact Finset.mem_union_left _ h
    exact ⟨fun hx => Finset.disjoint_left.mp dis hx,fun u => (Finset.mem_union.mp t).resolve_right u⟩
  constructor
  · rintro ⟨a,ha,b,hb,u,w,p,q⟩
    exact pr.pair ⟨a,ha,b,hb,u,w,by rw [flip a ha,p]; simp,by rw [flip b hb,q]; simp⟩
  · intro t a ha b hb c hc u v w g i j p q r
    exact pr.triple (¬t) a ha b hb c hc u v w g i j
      (by rw [flip a ha,p]) (by rw [flip b hb,q]) (by rw [flip c hc,r])

theorem normalizeColors (s : Siblings A B) (eq : R ∪ S = A ∪ B) (dis : Disjoint R S)
    (no : ¬HasHole R S) (sa : 7 ≤ A.card) (sb : 7 ≤ B.card) :
    ∃ X Y, X ∪ Y = A ∪ B ∧ Disjoint X Y ∧ ¬HasHole X Y ∧ ∀ z ∈ B, Profile A X z True := by
  obtain ⟨t,p,_⟩ := profiles s eq dis no sa sb
  by_cases h : t
  · rw [propext (iff_true_intro h)] at p
    exact ⟨R,S,eq,dis,no,p⟩
  rw [propext (iff_false_intro h)] at p
  exact ⟨S,R,(Finset.union_comm _ _).trans eq,dis.symm,avoidedSwap no,
    fun z hz => colorSwap eq dis (p z hz)⟩
end FourHoles.CornerGeometry
