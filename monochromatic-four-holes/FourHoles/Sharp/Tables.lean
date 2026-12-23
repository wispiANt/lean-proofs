module
public import FourHoles.Sharp.Database
public import FourHoles.Sharp.Sym0
public import FourHoles.Sharp.Sym1
public import FourHoles.Sharp.Sym2
public import FourHoles.Sharp.Sym3
public import FourHoles.Sharp.Tag0
public import FourHoles.Sharp.Tag1
public import FourHoles.Sharp.Tag2
public import FourHoles.Sharp.Tag3
@[expose] public section
namespace Corner.Frozen
def symbols : Store := .fork (.fork Sym0 Sym2) (.fork Sym1 Sym3)
def tags : Store := .fork (.fork Tag0 Tag2) (.fork Tag1 Tag3)
end Corner.Frozen
