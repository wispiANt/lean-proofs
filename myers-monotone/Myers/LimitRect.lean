module

public import Myers.LimitRectData
public import Myers.LimitRectSound
public import Myers.ContinuumProps

@[expose] public section

namespace Myers.K7.Limit

theorem rectangles (o : Bool) (s : ℕ) (hs : 2 ≤ s) (hs' : s ≤ 28) : L4 o s ∧ L5 o s :=
  Rect.Book.sound hs (continuumProps o s hs) (Rect.allBooks o s hs hs')

end Myers.K7.Limit
