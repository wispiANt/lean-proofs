module

public import Green24.Weighted

@[expose] public section

namespace Green24

def slotPrice (x a b u : Nat) (n : Int) :=
  min (Column.weighted x (2*b) u n)
    (min ((16-n)*4*(32*(G4 x b u:Int)+n*G4 x a u))
      ((16-n)*4*((32-n)*(G4 x b u:Int)+n*G4 x (a+b) u)))

private theorem mix_price {n A B M I O W : Int}
    (hn : 0 ≤ n) (hn' : n < 16)
    (ma : M ≤ I+O) (oa : 4*O ≤ A+1) (ia : 4*I ≤ B+1)
    (wa : (16-n)*(32*16*O+16*n*I) ≤ W+(16-n)*256) :
    (16-n)*16*(n*M+(32-n)*O) ≤ W+(16-n)*256 ∧
    (16-n)*16*(n*M+(32-n)*O) ≤ (16-n)*4*(32*A+n*B)+(16-n)*256 := by
  have h := Int.mul_le_mul_of_nonneg_left ma hn
  have g := Int.mul_le_mul_of_nonneg_left ia hn
  have l : 0 ≤ 16-n := by omega
  constructor
  · have := Int.mul_le_mul_of_nonneg_left h l
    grind
  · have t : 16*(n*M+(32-n)*O) ≤ 4*(32*A+n*B)+256 := by grind
    have := Int.mul_le_mul_of_nonneg_left t l
    grind

theorem slot_price (i j w : Cell) (n : Int) (hn : 0 ≤ n) (hn' : n < 16) :
    (16-n)*16*(n*(primary i j w:Int)+(32-n)*(crossCap i j w:Int)) ≤
      slotPrice i.c j.c j.d w.c n+(16-n)*256 := by
  have h := weighted_slot i j w n hn (by omega)
  have ma := main_le_slots i j w
  have ob := outer_slot_cap i j w
  have ib := inner_slot_cap i j w
  have m : primary i j w ≤ kernel i.c (j.c+j.d) w.c := by
    unfold primary; rw [smaller_eq]; exact Nat.min_le_left _ _
  have := (kernel_floor i.c j.d w.c).2
  have := (kernel_floor i.c j.c w.c).2
  have := (kernel_floor i.c (j.c+j.d) w.c).2
  rw [outer_eq]
  obtain ⟨p,q⟩ := mix_price (A := G4 i.c j.d w.c) (B := G4 i.c j.c w.c)
    (M := primary i j w) hn hn' (by omega) (by omega) (by omega) h
  have r : (16-n)*16*(n*(primary i j w:Int)+(32-n)*(outerSlot i j w:Int)) ≤
      (16-n)*4*((32-n)*(G4 i.c j.d w.c:Int)+n*G4 i.c (j.c+j.d) w.c)+(16-n)*256 := by
    have x := Int.mul_le_mul_of_nonneg_left
      (show 4*(primary i j w:Int) ≤ (G4 i.c (j.c+j.d) w.c:Int)+1 by omega) hn
    have y := Int.mul_le_mul_of_nonneg_left
      (show 4*(outerSlot i j w:Int) ≤ (G4 i.c j.d w.c:Int)+1 by omega)
      (show 0 ≤ 32-n by omega)
    have t := Int.add_le_add x y
    have := Int.mul_le_mul_of_nonneg_left t (show 0 ≤ 16-n by omega)
    clear p q h
    grind
  unfold slotPrice
  omega

def priceSum (h : Profile) (e : Int) (u : Nat) (n : Int) :=
  let f (i j : Cell) := slotPrice i.c j.c j.d u n
  if e=1 then f h.b h.a + f h.c h.b + f h.a h.c
  else f h.c h.a + f h.a h.b + f h.b h.c

theorem sum_price (h : Profile) (e : Int) (w : Cell) (n : Int) (hn : 0 ≤ n) (hn' : n < 16) :
    (16-n)*16*(n*(h.mainCap e w:Int)+(32-n)*(h.cross e w:Int)) ≤
      priceSum h e w.c n+(16-n)*768 := by
  simp only [priceSum,Profile.mainCap,Profile.cross,Profile.cycle]
  split
  · have := slot_price h.b h.a w n hn hn'
    have := slot_price h.c h.b w n hn hn'
    have := slot_price h.a h.c w n hn hn'
    simp only [Int.natCast_add]
    grind
  · have := slot_price h.c h.a w n hn hn'
    have := slot_price h.a h.b w n hn hn'
    have := slot_price h.b h.c w n hn hn'
    simp only [Int.natCast_add]
    grind

def floorCost (c u : Nat) := 400*((c:Int)*c-((c:Int)-u)*(c-u))

private theorem floor_excess (M O c u : Nat) (le : u ≤ c) :
    1200*(M:Int) ≤ 1200*(O:Int)+floorCost c u + 400*(over c u (M-O):Int) := by
  have sq : ((c:Int)-u)*(c-u) = ↑((c-u)*(c-u)) := by simp [Int.ofNat_sub le]
  unfold floorCost over
  rw [sq,← Int.natCast_mul]
  omega

private theorem aggregate {M O L R n P i : Int} (hn : 0 ≤ n) (hn' : n < 16)
    (hi : 0 ≤ i) (ex : 1200*M ≤ 1200*O + L + 400*i)
    (sum : (16-n)*16*(n*M+(32-n)*O) ≤ P+(16-n)*768)
    (pay : 1200*P + (16-n)*16*(32-n)*L ≤ (16-n)*16*32*(R-1800)) :
    1200*M ≤ R + 400*i := by
  have pos : 0 < 16-n := by omega
  have h := Int.mul_le_mul_of_nonneg_left ex (show 0 ≤ 32-n by omega)
  have h' := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt pos)
  have s := Int.mul_nonneg (Int.le_of_lt pos) (Int.mul_nonneg hn hi)
  apply Int.le_of_mul_le_mul_left _ pos
  grind

def Priced (h : Profile) (e : Int) (u : Nat) (both : Bool) :=
  let R := rawCharge h.sum.mass h.sum.c h.sum.d h.dot (h.shift e) (h.shift (3-e)) u both
  300*(h.cycle e (fun i j => G4 i.c j.mass u):Int)+900 ≤ R ∨
    ∃ n : Int, 0 ≤ n ∧ n < 16 ∧
      1200*priceSum h e u n + (16-n)*16*(32-n)*floorCost h.sum.c u ≤ (16-n)*16*32*(R-1800)

theorem priced_charge (h : Profile) (e : Int) (w : Cell) (both : Bool)
    (small : h.sum.c < 100*h.sum.d) (le : w.c ≤ h.sum.c) (p : Priced h e w.c both) :
    Charge h.sum.mass h.sum.c h.sum.d h.dot (h.shift e) (h.shift (3-e)) w.c (h.mainCap e w)
      (over h.sum.c w.c (h.mainCap e w - h.cross e w)) both := by
  rw [charge_iff small (by unfold Cell.mass; omega)]
  rcases p with a|⟨n,h0,h1,pay⟩
  · have := (main_cap h e w).2
    omega
  · exact aggregate h0 h1 (by omega) (floor_excess _ _ _ _ le) (sum_price h e w n h0 h1) pay

end Green24
