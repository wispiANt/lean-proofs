module

public import FourPSD.Path
public import FourPSD.Local

@[expose] public section

namespace Four

theorem refute_of_path
    (h : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E], Path E → False) : Refute := by
  intro E _ _ _ A B C D hA hB hC hD bA bB bC bD bad x u p s y v q r
    ax bu cp ds dy cv bq ar xx ur pq sv yy
  exact h (E := E) ⟨A,B,C,D,x,u,p,s,y,v,q,r,hA,hB,hC,hD,bA,bB,bC,bD,bad,
    ax,bu,cp,ds,dy,cv,bq,ar,xx,ur,pq,sv,yy⟩

end Four
