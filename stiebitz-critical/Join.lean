module
public import Extension
public import Star
public import Extract
@[expose] public section
namespace Stiebitz
variable {n r : ℕ} (F : SimpleGraph (I n)) (a b : I r)

theorem impossible : ¬ Paint (J F a b) (r+1) := by
  rintro ⟨c,hc⟩
  obtain ⟨i,j,h,eq⟩ := detect F a b c (fun {_ _} h => hc (Or.inl h))
  exact hc ((terminals F a b i j).mpr h) eq

theorem safe (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    {i j} (h : F.Adj i j) (w : Witness F (r+1) i j) :
    Cut (J F a b) (r+1) (term i) (term j) := by
  obtain ⟨d,eq,ok⟩ := w
  obtain ⟨c,fix,hc⟩ := extend F a b ha hb hab d h eq
  refine ⟨c,fun {x y} he e => ?_⟩
  rcases he with he|he
  · exact (hc he e).elim
  rcases (SimpleGraph.fromRel_adj _ _ _).mp he with
    ⟨_,⟨x,y,hxy,rfl,rfl⟩|⟨y,x,hyx,rfl,rfl⟩⟩
  · rw [fix,fix] at e
    rcases ok hxy e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [PairOf]
  · rw [fix,fix] at e
    rcases ok hyx e.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [PairOf]

theorem size (hn : 0 < n) : Fintype.card (Node n r) ≤ (5 * (r+1) + 18)*n := by
  simp [Node,I,Fintype.card_sum,Fintype.card_prod,Nat.mul_add,Nat.add_mul]
  have h := Nat.mul_le_mul_left r hn
  simp at h
  rw [Nat.mul_comm n r,Nat.mul_assoc 5 r n]
  omega

theorem small (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (H : SimpleGraph (Fin n)) (hn : 0 < n) (paint : Paint H (r+1))
    (wit : ∀ i j, H.Adj i j → Witness H (r+1) i j) :
    ∃ m ≤ (5*(r+1)+18)*n, ∃ K : SimpleGraph (Fin m), IsChromaticCritical K (r+2) ∧
      ∃ f : Fin n ↪ Fin m, ∀ u v, H.Adj u v ↔ K.Adj (f u) (f v) := by
  let T := aug H
  obtain ⟨m,hm,K,crit,g,sub⟩ := extract _ (Nat.succ_pos r) (impossible T a b)
  have keep (i : Fin n) (j) (h : T.Adj i.succ j) :=
    retain (safe T a b ha hb hab h (starWitness H a ha paint wit i j h)) crit.2.1 g sub
  have ex (i : Fin n) : ∃ x, g x = term i.succ := by
    obtain ⟨j,h⟩ := covered H i
    obtain ⟨x,_,_,hx,_⟩ := keep i j h
    exact ⟨x,hx⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro i j eq
    have h := congrArg g eq
    rw [hf,hf] at h
    simpa [term] using h
  refine ⟨m,hm.trans (size hn),K,crit,⟨f,inj⟩,fun i j => ?_⟩
  change H.Adj i j ↔ K.Adj (f i) (f j)
  rw [← old_iff]
  constructor
  · intro he
    obtain ⟨x,y,hxy,hx,hy⟩ := keep i _ he
    rwa [g.injective ((hf i).trans hx.symm),g.injective ((hf j).trans hy.symm)]
  · intro h
    have h' := sub h
    rw [hf,hf] at h'
    exact (terminals T a b _ _).mp h'
end Stiebitz
