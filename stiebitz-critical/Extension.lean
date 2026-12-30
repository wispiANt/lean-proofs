module
public import Gadget
@[expose] public section
namespace Stiebitz
variable {n r : ℕ} (F : SimpleGraph (I n)) (a b : I r)
  (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
include ha hb hab

theorem extendZero (h : I n → I r) (l : Bool → I n) (hl : F.Adj (l false) (l true))
    (hz : ∀ s, h (l s) = 0) :
    ∃ c : Node n r → I r, (∀ i, c (term i) = h i) ∧
      ∀ ⦃x y⦄, (D F a b).Adj x y → c x ≠ c y := by
  let y := fun s => line 0 a b (l s)
  let u := fun s i t => if y s i = 0 then tone a b t else 0
  let p := fun s i t => if y s i = 0 then 0 else tone a b t
  let v := fun (i : I n) (d : Fin r) => if h i = 0 then d.succ else 0
  let c : Node n r → I r := Sum.elim h (Sum.elim id (fun x =>
    Sum.elim (fun _ => y x.1 x.2.1)
      (Sum.elim (u x.1 x.2.1) (Sum.elim (p x.1 x.2.1) (v x.2.1))) x.2.2))
  have sel (s i) : y s i = 0 → h i = 0 := fun he =>
    (onLine _ _ _ ha hb _ _ |>.mp he).symm ▸ hz s
  have ht (t) : tone a b t ≠ 0 := by cases t; exact ha; exact hb
  have loc (s i t) : y s i ≠ u s i t ∧ u s i t ≠ p s i t :=
    ((cell 0 a b (y s i) (h i) a ha hb hab ha (sel s i)).1 _ (ht t)).2.2
  have ok {x x'} (hw : Wire F a b x x') (ne : x ≠ x') : c x ≠ c x' := by
    cases hw with
    | clique d e => exact fun h => ne (congrArg refV (show d = e from h))
    | pathList s i d hd =>
      change y s i ≠ d
      rintro rfl
      exact hd (inLine _ _ _ _ _)
    | pathEdge s i j hs => exact stepLine _ _ _ ha hb hab (l s) i j hs
    | uList s i t d h0 he =>
      change u s i t ≠ d
      unfold u
      split <;> exact Ne.symm (by assumption)
    | pList s i t d h0 he =>
      change p s i t ≠ d
      unfold p
      split <;> exact Ne.symm (by assumption)
    | bList s i d e h0 he =>
      change v i d ≠ e
      unfold v
      split <;> exact Ne.symm (by assumption)
    | yu s i t => exact (loc s i t).1
    | up s i t => exact (loc s i t).2
    | hb s i d => exact (cell 0 a b (y s i) (h i) d.succ ha hb hab d.succ_ne_zero (sel s i)).2.2.1
    | pb s i d =>
      change p s i (other a d.succ) ≠ v i d
      have eq : tone a b (other a d.succ) = ports a b d.succ := by simp [tone,other,ports]
      unfold p
      rw [eq]
      exact (cell 0 a b (y s i) (h i) d.succ ha hb hab d.succ_ne_zero (sel s i)).2.2.2
    | cross i j hn =>
      change p false i false ≠ p true j true
      have hi := onLine 0 a b ha hb (l false) i
      have hj := onLine 0 a b ha hb (l true) j
      simp only [p,y,hi,hj,tone,Bool.false_eq_true, ite_false,ite_true]
      split_ifs <;> grind
  refine ⟨c,fun _ => rfl,fun {x x'} hx => ?_⟩
  rcases (SimpleGraph.fromRel_adj _ _ _).mp hx with ⟨ne,hx|hx⟩
  · exact ok hx ne
  · exact (ok hx ne.symm).symm

theorem extend (h : I n → I r) {i j} (he : F.Adj i j) (eq : h i = h j) :
    ∃ c : Node n r → I r, (∀ t, c (term t) = h t) ∧
      ∀ ⦃x y⦄, (D F a b).Adj x y → c x ≠ c y := by
  let e := Equiv.swap (h i) 0
  obtain ⟨c,hc,ok⟩ := extendZero F a b ha hb hab (e ∘ h) (fun s => if s then j else i) he
    (by intro s; cases s <;> simp [e,← eq])
  exact ⟨e.symm ∘ c,fun t => by simp [hc],fun {_ _} h' eq' => ok h' (e.symm.injective eq')⟩
end Stiebitz
