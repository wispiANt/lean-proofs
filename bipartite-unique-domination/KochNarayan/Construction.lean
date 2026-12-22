module

public import KochNarayan.Count

@[expose] public section

namespace KN.Build
open Finset
open scoped Classical
noncomputable section

/-! A and B index centers, E indexes extra common neighbors, and Q
indexes the opposite private leaves. The map p assigns Q to B. -/
variable {A B E Q : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype Q]

abbrev V (A B E Q : Type) := (A ⊕ Q) ⊕ (B ⊕ A ⊕ A ⊕ E)
def left (i : A) : V A B E Q := .inl (.inl i)
def right (j : B) : V A B E Q := .inr (.inl j)
def leaf (q : Q) : V A B E Q := .inl (.inr q)
def pendant (i : A) : V A B E Q := .inr (.inr (.inl i))
def free (i : A) : V A B E Q := .inr (.inr (.inr (.inl i)))
def extra (x : E) : V A B E Q := .inr (.inr (.inr (.inr x)))
def root : A ⊕ B → V A B E Q := Sum.elim left right
def D : Finset (V A B E Q) := univ.image root
def color : V A B E Q → Bool := Sum.elim (fun _ => false) (fun _ => true)

variable (p : Q → B) (u₀ : A) (share : Bool)

def cross : (A ⊕ Q) → (B ⊕ A ⊕ A ⊕ E) → Prop
  | .inl _, .inl _ => False
  | .inl i, .inr (.inl k) => i = k
  | .inl i, .inr (.inr (.inl k)) => i = k
  | .inl i, .inr (.inr (.inr _)) => share = true ∨ i = u₀
  | .inr q, .inl j => j = p q
  | .inr _, .inr (.inl _) => False
  | .inr _, .inr (.inr _) => True

def adj : V A B E Q → V A B E Q → Prop
  | .inl x, .inr y => cross p u₀ share x y
  | .inr y, .inl x => cross p u₀ share x y
  | _, _ => False

omit [Fintype E] [Fintype Q] in
lemma sizeD : (D : Finset (V A B E Q)).card = Fintype.card A + Fintype.card B := by
  have inj : Function.Injective (root : A ⊕ B → V A B E Q) := by
    rintro (i|j) (k|l) <;> simp [root,left,right]
  rw [D,card_image_of_injective _ inj,card_univ,Fintype.card_sum]

omit [Fintype E] [Fintype Q] in
lemma dominates : Perfect.Dom (adj p u₀ share : V A B E Q → _ → Prop) D := by
  rintro ((i|q)|(j|i|k|x))
  · exact ⟨_,mem_image_of_mem root (mem_univ (.inl i)),.inl rfl⟩
  · refine ⟨_,mem_image_of_mem root (mem_univ (.inr (p q))),.inr ?_⟩; rfl
  · refine ⟨_,mem_image_of_mem root (mem_univ (.inr j)),.inl rfl⟩
  · refine ⟨_,mem_image_of_mem root (mem_univ (.inl i)),.inr ?_⟩; rfl
  · refine ⟨_,mem_image_of_mem root (mem_univ (.inl k)),.inr ?_⟩; rfl
  · refine ⟨_,mem_image_of_mem root (mem_univ (.inl u₀)),.inr ?_⟩; exact .inr rfl

def token : A ⊕ B → V A B E Q → Prop
  | .inl i, z => z = left i ∨ z = pendant i
  | .inr j, z => z = right j ∨ ∃ q, z = leaf q ∧ p q = j

omit [Fintype E] [Fintype Q] in
/-- The pendants on one side and centers on the other force disjoint
representatives. The size bound excludes every additional choice. -/
lemma unique (many : ∀ j, ∃ q u, p q = j ∧ p u = j ∧ q ≠ u)
    (S : Finset (V A B E Q)) (dom : Perfect.Dom (adj p u₀ share) S) (small : S.card ≤ (D : Finset (V A B E Q)).card) : S = D := by
  have pick : ∀ z : A ⊕ B, ∃ v ∈ S, token p z v := by
    rintro (i|j)
    · obtain ⟨v,hv,e⟩ := dom (pendant i)
      refine ⟨v,hv,?_⟩
      rcases v with ((k|q)|t) <;> simp [token,left,pendant,adj,cross] at e ⊢ <;> grind
    obtain ⟨v,hv,e⟩ := dom (right j)
    refine ⟨v,hv,?_⟩
    rcases v with ((k|q)|t) <;> simp [token,right,leaf,adj,cross] at e ⊢ <;> grind
  choose f hf spec using pick
  have inj : Function.Injective f := by
    intro z w h
    have a := spec z
    have b := spec w
    rw [h] at a
    rcases z with i|j <;> rcases w with k|l
    all_goals
      simp only [token,left,pendant,right,leaf] at a b
      grind
  have eq : univ.image f = S := by
    apply eq_of_subset_of_card_le (by
      intro v hv; obtain ⟨i,_,rfl⟩ := mem_image.mp hv; exact hf i)
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_sum]
    rwa [sizeD] at small
  have allB : ∀ j, f (.inr j) = right j := by
    intro j
    rcases spec (.inr j) with h|⟨q,hq,e⟩
    · exact h
    obtain ⟨u,v,hu,hv,ne⟩ := many j
    obtain ⟨w,hw,nw⟩ : ∃ w, p w = j ∧ w ≠ q := by
      by_cases n : u = q
      · exact ⟨v,hv,by grind⟩
      exact ⟨u,hu,n⟩
    obtain ⟨z,hz,g⟩ := dom (leaf w)
    rw [← eq] at hz
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    rcases k with i|l
    · rcases spec (.inl i) with h|h <;> simp [h,leaf,left,pendant,adj,cross] at g
    rcases spec (.inr l) with h|⟨t,h,ht⟩
    · simp [h,leaf,right,adj,cross] at g
      have : l = j := g.trans hw
      exact this ▸ h
    simp [h,leaf,adj] at g
    have : l = j := by grind
    subst l
    grind [leaf]
  have allA : ∀ i, f (.inl i) = left i := by
    intro i
    obtain ⟨z,hz,g⟩ := dom (free i)
    rw [← eq] at hz
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    rcases k with k|l
    · rcases spec (.inl k) with h|h
      · simp [h,free,left,adj,cross] at g
        exact g ▸ h
      simp [h,free,pendant,adj] at g
    simp [allB,free,right,adj] at g
  rw [← eq,D,show f = root by funext z; cases z; exact allA _; exact allB _]

variable (many : ∀ j, ∃ q u, p q = j ∧ p u = j ∧ q ≠ u)
include many

def net (E : Type)
    (h : ∀ j, ∃ q u, p q = j ∧ p u = j ∧ q ≠ u) : Net (V A B E Q) where
  G := adj p u₀ share
  col := color
  D := D
  sym := by rintro (x|x) (y|y) <;> simp [adj]
  bip := by rintro (x|x) (y|y) <;> simp [adj,color]
  live := by
    rintro ((i|q)|(j|i|i|x))
    · exact ⟨pendant i,rfl⟩
    · exact ⟨right (p q),rfl⟩
    · obtain ⟨q,_,e,_⟩ := h j
      exact ⟨leaf q,e.symm⟩
    · exact ⟨left i,rfl⟩
    · exact ⟨left i,rfl⟩
    exact ⟨left u₀,.inr rfl⟩
  dom := dominates p u₀ share
  uniq := unique p u₀ share h

lemma count : (net p u₀ share E many).edges =
    (2*(Fintype.card A : ℤ) + (if share then (Fintype.card A : ℤ) else 1)*(Fintype.card E : ℤ)) +
    (Fintype.card Q : ℤ)*(1+Fintype.card A+Fintype.card E) := by
  unfold Net.edges
  simp only [net,Fintype.sum_sum_type]
  cases share <;> simp [color,adj,cross,bit,sum_add_distrib] <;> ring

omit [Fintype E] [Fintype Q] in
lemma perfect (h : share = false) :
    (net p u₀ share E many).isPerfect := by
  change (∀ i ∈ D, ∀ j ∈ D, ¬(adj p u₀ share : V A B E Q → _ → Prop) i j) ∧
    ∀ x ∉ D, ∃! i, i ∈ D ∧ (adj p u₀ share : V A B E Q → _ → Prop) x i
  constructor
  · intro i hi j hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    cases a <;> cases b <;> simp [root,left,right,adj,cross]
  intro x hx
  obtain ⟨i,hi,e⟩ := dominates (A:=A) (E:=E) p u₀ share x
  have g := e.resolve_left (fun t => hx (t.symm ▸ hi))
  refine ⟨i,⟨hi,g⟩,?_⟩
  rintro j ⟨hj,f⟩
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  obtain ⟨b,_,rfl⟩ := mem_image.mp hj
  rcases x with ((i|q)|(j|k|l|x)) <;> cases a <;> cases b <;>
    simp [root,left,right,adj,cross,h] at g f ⊢ <;> grind

omit [Fintype E] [Fintype Q] in
lemma connected [Nonempty B] : Perfect.Connected (adj p u₀ share : V A B E Q → _ → Prop) := by
  intro S closed x y hx
  let q := (many (Classical.arbitrary B)).choose
  let i := u₀
  have reach : ∀ z, S z → S (leaf q) := by
    rintro ((k|u)|(j|k|k|w)) hz
    · exact closed (free k) _ (closed _ _ hz rfl) trivial
    · exact closed (free i) _ (closed _ _ hz trivial) trivial
    · obtain ⟨u,_,e,_⟩ := many j
      exact closed (free i) _ (closed (leaf u) _ (closed _ _ hz e.symm) trivial) trivial
    · exact closed (free k) _ (closed (left k) _ (closed _ _ hz rfl) rfl) trivial
    · exact closed _ _ hz trivial
    exact closed _ _ hz trivial
  have h := reach x hx
  have rev : ∀ z, ¬ S z → ¬ S (leaf q) := by
    have cl : ∀ a b, ¬S a → adj p u₀ share a b → ¬S b :=
      fun a b na e hb => na (closed _ _ hb ((net p u₀ share E many).sym e))
    rintro ((k|u)|(j|k|k|w)) hz
    · exact cl (free k) _ (cl _ _ hz rfl) trivial
    · exact cl (free i) _ (cl _ _ hz trivial) trivial
    · obtain ⟨u,_,e,_⟩ := many j
      exact cl (free i) _ (cl (leaf u) _ (cl _ _ hz e.symm) trivial) trivial
    · exact cl (free k) _ (cl (left k) _ (cl _ _ hz rfl) rfl) trivial
    · exact cl _ _ hz trivial
    exact cl _ _ hz trivial
  exact Classical.byContradiction fun n => rev y n h

end
end KN.Build
