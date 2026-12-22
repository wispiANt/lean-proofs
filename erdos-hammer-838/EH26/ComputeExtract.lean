module

public meta import Lean
public import EH26.ComputeRelation

/-! A certifying extractor.

For a definition `f : T` it writes a program `CodeOf.f`, a relation for the
type `T`, and a theorem `ProofOf.f` saying that the program represents `f`.
Nothing here is trusted. Every program, relation and proof is an ordinary
declaration checked by the kernel, with no new axiom. A mistake in this
file can only make a check fail.

* `RelOf.I` is the representation relation of a type (family) `I`.
* `RelDOf.S x q` is the relation of a structure `S` that hides a type, with
  an explicit relation `q` for the hidden type of `x`.
* If a theorem `SwapOf.f : f = g` exists, the extractor uses `g` for `f`. -/

public meta section
open Lean Meta Elab Command
namespace EH26.ComputeExtract
open ComputeMachine ComputeRelation

def tag (p : String) (n : Name) : Name := Name.str `EH26 p ++ n
def relN := tag "RelOf"
def relDN := tag "RelDOf"
def codeN := tag "CodeOf"
def realN := tag "ProofOf"
def swapN := tag "SwapOf"
def projN (n : Name) (i : Nat) := tag "ProjOf" (n ++ Name.mkSimple s!"p{i}")

def tVal := mkConst ``Val
def tCode := mkConst ``Code
def prop := mkSort .zero
def zeroL := Level.zero
def oneL := Level.succ .zero

/-- What is known about a local variable. -/
structure Entry where
  level : Nat
  field : Option (Nat × Expr) := none
  R : Expr
  h : Expr
  value : Expr
  hidden : Option Expr := none

structure Ctx where
  rels : List (Expr × Expr) := []
  vals : FVarIdMap Entry := {}
  env : Expr
  depth : Nat := 0

/-- A translated term. `pf : Rz env code R e` with `e : T`. -/
structure Res where
  code : Expr
  T : Expr
  R : Expr
  e : Expr
  pf : Expr

/-- `pf : RzD env code (P)` with `P : Val → Prop`. -/
structure ResD where
  code : Expr
  q : Expr
  P : Expr
  pf : Expr

initialize paths : IO.Ref (NameMap (List (Name × Nat))) ← IO.mkRef {}
/-- Definitions that failed in this run. -/
initialize bad : IO.Ref NameSet ← IO.mkRef {}

def Ctx.addRel (c : Ctx) (x r : Expr) : Ctx := {c with rels := (x,r)::c.rels}
def Ctx.push (c : Ctx) (a s : Expr) : Ctx :=
  {c with env := mkApp2 (mkConst ``Val.node) a (mkApp2 (mkConst ``Val.node) s c.env), depth := c.depth+2}
def Ctx.set (c : Ctx) (x : Expr) (en : Entry) : Ctx := {c with vals := c.vals.insert x.fvarId! en}

def mkVar (i : Nat) := mkApp (mkConst ``Code.var) (mkNatLit i)
def codeApp (f a : Expr) := mkApp2 (mkConst ``Code.app) f a
def codeLam (b : Expr) := mkApp (mkConst ``Code.lam) b
def codeLeaf := mkConst ``Code.leaf
def valLeaf := mkConst ``Val.leaf
def listOf (t : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x r => mkApp3 (mkConst ``List.cons [zeroL]) t x r) (mkApp (mkConst ``List.nil [zeroL]) t)
def mkEv (e c v : Expr) := mkApp3 (mkConst ``Ev) e c v

def getLvl (t : Expr) : MetaM Level := do return (← getLevel t).normalize

/-- The sort in which a kind ends. -/
partial def endSort (A : Expr) : MetaM (Option Level) := do
  match A.consumeMData with
  | .sort l => return some l.normalize
  | .fvar _ => return none
  | A => match ← whnf A with
    | .sort l => return some l.normalize
    | .forallE n d b _ => withLocalDeclD n d fun x => endSort (b.instantiate1 x)
    | _ => return none

/-- `A` classifies types or type families. Propositions and predicates are
data without content instead. -/
def isKind (A : Expr) : MetaM Bool := do
  match ← endSort A with
  | some l => return !l.isZero
  | none => return false

/-- The kind ends in `Prop`. -/
def propKind (A : Expr) : MetaM Bool := do
  match ← endSort A with
  | some l => return l.isZero
  | none => return false

/-- The type of relations interpreting `t : K`. -/
partial def kindRel (K t : Expr) : MetaM Expr := do
  match ← whnf K with
  | .sort _ => return mkForall `v .default tVal (mkForall `x .default t prop)
  | .forallE n A B _ =>
    withLocalDeclD n A fun x => do
      let t' := (mkApp t x).headBeta
      if ← isKind A then
        withLocalDeclD (n.appendAfter "R") (← kindRel A x) fun r => do
          mkForallFVars #[x,r] (← kindRel (B.instantiate1 x) t')
      else mkForallFVars #[x] (← kindRel (B.instantiate1 x) t')
  | K => throwError "kindRel: not a kind {K}"

partial def anyFor (t K : Expr) : MetaM Expr := do
  match ← whnf K with
  | .sort l => return mkApp (mkConst ``Any [l]) t
  | .forallE n A B _ =>
    withLocalDeclD n A fun x => do
      let t' := (mkApp t x).headBeta
      if ← isKind A then
        withLocalDeclD (n.appendAfter "R") (← kindRel A x) fun r => do
          mkLambdaFVars #[x,r] (← anyFor t' (B.instantiate1 x))
      else mkLambdaFVars #[x] (← anyFor t' (B.instantiate1 x))
  | K => throwError "anyFor: not a kind {K}"

/-! ## Structures that hide a type -/

partial def hiddenOf (s : Name) : MetaM (List (Name × Nat)) := do
  if let some p := (← paths.get).find? s then return p
  paths.modify (·.insert s [])
  let env ← getEnv
  let some (.inductInfo I) := env.find? s | return []
  unless I.ctors.length == 1 && I.numIndices == 0 && !I.isRec do return []
  if (← forallTelescope I.type fun _ b => return b.isProp) then return []
  let some (.ctorInfo C) := env.find? I.ctors.head! | return []
  let p ← forallBoundedTelescope C.type C.numParams fun _ t =>
    forallTelescope t fun fs _ => do
      let mut out : List (Name × Nat) := []
      for i in [0:fs.size] do
        let A ← inferType fs[i]!
        if ← isKind A then
          unless out.isEmpty do throwError "two hidden types in {s}"
          out := [(s,i)]
        else if !(← isProp A) then
          if let some S := (← whnf A).getAppFn.constName? then
            let q ← hiddenOf S
            unless q.isEmpty do
              unless out.isEmpty do throwError "two hidden types in {s}"
              out := (s,i)::q
      return out
  paths.modify (·.insert s p)
  return p

def hidden (T : Expr) : MetaM (List (Name × Nat)) := do
  if T.isFVar then return []
  let T ← whnf T
  match T.getAppFn.constName? with
  | some s => if isNonRecStructure (← getEnv) s then hiddenOf s else return []
  | none => return []

def pathExpr (x : Expr) (p : List (Name × Nat)) : Expr :=
  p.foldl (fun e (s,i) => .proj s i e) x

def ctorFields? (e : Expr) : MetaM (Option (ConstructorVal × Array Expr)) := do
  let some n := e.getAppFn.constName? | return none
  let some (.ctorInfo C) := (← getEnv).find? n | return none
  let as := e.getAppArgs
  if as.size == C.numParams + C.numFields then return some (C,as) else return none

def projection? (e : Expr) : MetaM (Option (Name × Nat × Expr × Array Expr)) := do
  let some n := e.getAppFn.constName? | return none
  let some info ← getProjectionFnInfo? n | return none
  let some (.ctorInfo C) := (← getEnv).find? info.ctorName | return none
  let as := e.getAppArgs
  if h : info.numParams < as.size then
    return some (C.induct,info.i,as[info.numParams],as[info.numParams+1:].toArray)
  else return none

/-- Normalize a structure to a constructor or to projections of a variable. -/
partial def structNorm (e : Expr) : MetaM Expr := do
  let e := e.consumeMData.headBeta
  match e with
  | .fvar id => match ← id.getValue? with
    | some v => structNorm v
    | none => return e
  | .proj s i b =>
    let b ← structNorm b
    match ← ctorFields? b with
    | some (C,as) => structNorm as[C.numParams+i]!
    | none => return .proj s i b
  | .letE _ _ v b _ => structNorm (b.instantiate1 v)
  | _ =>
    if let some (s,i,b,rest) ← projection? e then
      return ← structNorm (mkAppN (.proj s i b) rest)
    if (← ctorFields? e).isSome then return e
    let e' ← whnfCore e
    if e' != e then return ← structNorm e'
    match ← withTransparency .all <| unfoldDefinition? e with
    | some e' => structNorm e'
    | none => return e

def addDef (n : Name) (lps : List Name) (type value : Expr) : MetaM Unit := do
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  let env ← getEnv
  let hints := ReducibilityHints.regular (getMaxHeight env value + 1)
  addDecl (forceExpose := true) <| .defnDecl {name := n, levelParams := lps, type, value, hints, safety := .safe}

def addThm (n : Name) (lps : List Name) (type value : Expr) : MetaM Unit := do
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  addDecl <| .thmDecl {name := n, levelParams := lps, type, value}

def clean {α : Type} (k : MetaM α) : MetaM α :=
  withLCtx {} {} <| withNewMCtxDepth k

/-- Split `h`, a nest of existentials and conjunctions ending in `True`. -/
partial def destruct (h goal : Expr) (k : Array Expr → MetaM Expr) (acc : Array Expr := #[]) :
    MetaM Expr := do
  let ty ← whnfD (← inferType h)
  match ty.getAppFnArgs with
  | (``Exists,#[α,p]) =>
    withLocalDeclD `w α fun w => do
      withLocalDeclD `h (mkApp p w).headBeta fun h' => do
        let b ← destruct h' goal k (acc.push w)
        return mkAppN (mkConst ``Exists.elim [← getLvl α]) #[α,p,goal,h,← mkLambdaFVars #[w,h'] b]
  | (``And,#[a,b]) =>
    destruct (mkApp3 (mkConst ``And.right) a b h) goal k (acc.push (mkApp3 (mkConst ``And.left) a b h))
  | (``True,_) => k acc
  | _ => throwError "destruct: {ty}"

/-- Prove such a nest from a list of witnesses and proofs. Equations hold
by computation. -/
partial def build (goal : Expr) (ws : List Expr) : MetaM Expr := do
  let ty ← whnfD goal
  match ty.getAppFnArgs with
  | (``Exists,#[α,p]) =>
    let w::ws := ws | throwError "build: missing witness for {α}"
    return mkAppN (mkConst ``Exists.intro [← getLvl α]) #[α,p,w,← build (mkApp p w).headBeta ws]
  | (``And,#[a,b]) =>
    match a.getAppFnArgs with
    | (``Eq,#[α,x,_]) =>
      let p := mkApp2 (mkConst ``Eq.refl [← getLvl α]) α x
      return mkAppN (mkConst ``And.intro) #[a,b,p,← build b ws]
    | _ =>
      let w::ws := ws | throwError "build: missing proof of {a}"
      return mkAppN (mkConst ``And.intro) #[a,b,w,← build b ws]
  | (``True,_) => return mkConst ``True.intro
  | _ => throwError "build: {ty}"

/-! ## Type level -/

def Ctx.find (c : Ctx) (e : Expr) : Option Expr := (c.rels.find? (·.1 == e)).map (·.2)

mutual

/-- The relation interpreting a type or type family `t`. -/
partial def rel (c : Ctx) (t : Expr) : MetaM Expr := do
  let t := t.consumeMData
  let K ← inferType t
  if ← propKind K then return ← anyFor t K
  if ← propKind t then return mkApp (mkConst ``Any [← getLvl t]) t
  match t with
  | .fvar id =>
    if let some r := c.find t then return r
    if let some v ← id.getValue? then return ← rel c v
    throwError "rel: unknown variable {t} : {K}"
  | .lam n A b _ =>
    withLocalDeclD n A fun x => do
      if ← isKind A then
        withLocalDeclD (n.appendAfter "R") (← kindRel A x) fun r => do
          mkLambdaFVars #[x,r] (← rel (c.addRel x r) (b.instantiate1 x))
      else mkLambdaFVars #[x] (← rel c (b.instantiate1 x))
  | .forallE n A b _ =>
    withLocalDeclD n A fun x => do
      let B := b.instantiate1 x
      let u ← getLvl A
      let v ← getLvl B
      if ← isKind A then
        let q ← kindRel A x
        let w ← getLvl q
        withLocalDeclD (n.appendAfter "R") q fun r => do
          let Rb ← rel (c.addRel x r) B
          return mkAppN (mkConst ``FnK [u,v,w])
            #[A,← mkLambdaFVars #[x] B,← mkLambdaFVars #[x] q,← mkLambdaFVars #[x,r] Rb]
      else
        let Ra ← rel c A
        let Rb ← rel c B
        return mkAppN (mkConst ``Fn [u,v]) #[A,← mkLambdaFVars #[x] B,Ra,← mkLambdaFVars #[x] Rb]
  | .letE _ _ v b _ => rel c (b.instantiate1 v)
  | .sort _ => throwError "rel: a sort used as data"
  | .proj .. => hiddenRel c t
  | .const .. | .app .. =>
    let f := t.getAppFn
    let as := t.getAppArgs
    if f.isLambda then return ← rel c t.headBeta
    if f.isProj then return ← hiddenRel c t
    if f.isFVar then return ← relApps c (← rel c f) f as
    let some n := f.constName? | throwError "rel: {t}"
    if (← projection? t).isSome then return ← hiddenRel c t
    let env ← getEnv
    if (← isKind (← inferType f)) then
      ensureRel n
      return ← relApps c (mkConst (relN n) f.constLevels!) f as
    let t' ← whnfCore t
    if t' != t then return ← rel c t'
    if let some (.recInfo r) := env.find? n then return ← typeRec c t r
    match ← withTransparency .all <| unfoldDefinition? t with
    | some t' => rel c t'
    | none => throwError "rel: stuck type {t}"
  | _ => throwError "rel: {t}"

partial def relApps (c : Ctx) (r f : Expr) (as : Array Expr) : MetaM Expr := do
  let mut r := r
  let mut ty ← inferType f
  for a in as do
    let .forallE _ A B _ ← whnf ty | throwError "relApps: {ty}"
    r := mkApp r a
    if ← isKind A then r := mkApp r (← rel c a)
    ty := B.instantiate1 a
  return r.headBeta

/-- The relation of a hidden type. -/
partial def hiddenRel (c : Ctx) (t : Expr) : MetaM Expr := do
  let t' ← structNorm t
  if let some r := c.find t' then return r
  if t' == t || t'.isProj then throwError "hiddenRel: no relation for {t'}"
  if t'.isApp && t'.getAppFn.isProj then throwError "hiddenRel: applied {t'}"
  rel c t'

/-- Recursion into types. -/
partial def typeRec (c : Ctx) (t : Expr) (r : RecursorVal) : MetaM Expr := do
  let f := t.getAppFn
  let as := t.getAppArgs
  let np := r.numParams
  let nm := r.numMinors
  let total := r.getMajorIdx + 1
  unless r.numMotives == 1 && as.size ≥ total do throwError "typeRec: {t}"
  let ps := as[:np].toArray
  let M := as[np]!
  let ms := as[np+1:np+1+nm].toArray
  let rest := as[np+1+nm:total].toArray
  let recAt (xs : Array Expr) := mkAppN f (ps ++ #[M] ++ ms ++ xs)
  -- the new motive
  let Mty ← inferType M
  let (M',lvl) ← forallBoundedTelescope Mty (some (r.numIndices+1)) fun xs _ => do
    let k ← kindRel (mkAppN M xs).headBeta (recAt xs)
    return (← mkLambdaFVars xs k,← getLvl k)
  let us := match f.constLevels! with
    | _::us => lvl::us
    | [] => []
  let mut ms' := #[]
  let mut ty ← inferType (mkAppN (mkConst r.name us) (ps ++ #[M']))
  for j in [0:nm] do
    let .forallE _ m B _ ← whnf ty | throwError "typeRec: minor"
    ty := B
    let some rule := r.rules[j]? | throwError "typeRec: rule"
    let nf := rule.nfields
    let mj ← forallBoundedTelescope m nf fun fs tgt => do
      -- recursive fields, in order
      let mut recs := #[]
      for x in fs do
        let k ← forallTelescope (← whnf (← inferType x)) fun _ b => return b.getAppFn.constName? == some r.getMajorInduct
        if k then recs := recs.push x
      let old ← instantiateForall (← inferType ms[j]!) fs
      let ohs ← forallBoundedTelescope old recs.size fun ihs _ => ihs.mapM fun i => inferType i
      withLocalDeclsD (ohs.mapIdx fun i t => ((`ih).appendIndexAfter i,fun _ => pure t)) fun ihs => do
        let mut news := #[]
        for i in ihs do news := news.push (← kindRel (← inferType i) i)
        withLocalDeclsD (news.mapIdx fun i t => ((`ihR).appendIndexAfter i,fun _ => pure t)) fun ihRs => do
          let c' := {c with rels := (ihs.zip ihRs).toList ++ c.rels}
          let b ← rel c' (mkAppN ms[j]! (fs ++ ihs)).headBeta
          let b ← mkLambdaFVars ihRs b
          -- the old recursive values
          let vals ← recs.mapM fun x => do
            forallTelescope (← whnf (← inferType x)) fun ys b => do
              let idx := b.getAppArgs[np:].toArray
              mkLambdaFVars ys (recAt (idx.push (mkAppN x ys)))
          let _ := tgt
          mkLambdaFVars fs (b.replaceFVars ihs vals)
    ms' := ms'.push mj
  let out := mkAppN (mkConst r.name us) (ps ++ #[M'] ++ ms' ++ rest)
  relApps c out (mkAppN f as[:total]) as[total:].toArray

/-- Make sure `RelOf.n` exists. -/
partial def ensureRel (n : Name) : MetaM Unit := do
  if (← getEnv).contains (relN n) then return
  let some info := (← getEnv).find? n | throwError "ensureRel: {n}"
  let us := info.levelParams.map mkLevelParam
  match info with
  | .inductInfo I => clean <| genInd I
  | .defnInfo d => clean do
    let r ← try rel {env := valLeaf} d.value
      catch ex => throwError "relation of {n}:\n{ex.toMessageData}"
    addDef (relN n) d.levelParams (← kindRel d.type (mkConst n us)) r
  | _ => throwError "ensureRel: {n} is not a type definition"

/-- Introduce binders together with relation variables. -/
partial def tele {α : Type} (c : Ctx) (ty : Expr) (n : Nat)
    (k : Ctx → Array Expr → Array Expr → Expr → MetaM α)
    (xs : Array Expr := #[]) (all : Array Expr := #[]) : MetaM α := do
  if n == 0 then return ← k c xs all ty
  let .forallE nm A B _ ← whnf ty | throwError "tele: {ty}"
  withLocalDeclD nm A fun x => do
    if ← isKind A then
      withLocalDeclD (nm.appendAfter "R") (← kindRel A x) fun r =>
        tele (c.addRel x r) (B.instantiate1 x) (n-1) k (xs.push x) (all ++ #[x,r])
    else tele c (B.instantiate1 x) (n-1) k (xs.push x) (all.push x)

/-- The relation for a recursive field: use the recursive value. -/
partial def recRel (c : Ctx) (A f ih : Expr) (np : Nat) : MetaM Expr := do
  match ← whnf A with
  | .forallE n D B _ =>
    withLocalDeclD n D fun y => do
      if ← isKind D then throwError "recRel: type argument"
      let B := B.instantiate1 y
      let Rb ← recRel c B (mkApp f y) (mkApp ih y) np
      return mkAppN (mkConst ``Fn [← getLvl D,← getLvl B])
        #[D,← mkLambdaFVars #[y] B,← rel c D,← mkLambdaFVars #[y] Rb]
  | A => do
    let some I := A.getAppFn.constName? | throwError "recRel"
    let idx := A.getAppArgs[np:].toArray
    let some (.inductInfo info) := (← getEnv).find? I | throwError "recRel"
    let mut rs := #[]
    let mut ty ← instantiateForall info.type A.getAppArgs[:np]
    for i in idx do
      let .forallE _ D B _ ← whnf ty | throwError "recRel"
      if ← isKind D then rs := rs.push (← rel c i)
      ty := B.instantiate1 i
    withLocalDeclD `w tVal fun w => withLocalDeclD `x A fun x =>
      mkLambdaFVars #[w,x] (mkAppN ih (rs.push w))

partial def genInd (I : InductiveVal) : MetaM Unit := do
  let us := I.levelParams.map mkLevelParam
  if I.all.length > 1 || I.isNested then throwError "genInd: {I.name} is mutual or nested"
  let path ← hiddenOf I.name
  let some (.recInfo R) := (← getEnv).find? (mkRecName I.name) | throwError "no recursor"
  tele {env := valLeaf} I.type I.numParams fun c ps psAll ty =>
  tele c ty I.numIndices fun _ idx idxAll _ => do
  let idxR := idxAll.filter fun x => !idx.contains x
  let T := mkAppN (mkConst I.name us) (ps ++ idx)
  withLocalDeclD `x T fun x => withLocalDeclD `v tVal fun v => do
  let withQ (k : Array Expr → MetaM Unit) : MetaM Unit := do
    if path.isEmpty then k #[] else
      let p := pathExpr x path
      withLocalDeclD `q (← kindRel (← inferType p) p) fun q => k #[q]
  withQ fun qs => do
  let cod ← mkForallFVars (idxR ++ qs ++ #[v]) prop
  let motive ← mkLambdaFVars (idx.push x) cod
  let recC := mkConst R.name ((← getLvl cod)::us)
  let base := mkAppN recC (ps.push motive)
  let mut ty ← inferType base
  let mut minors := #[]
  for j in [0:I.ctors.length] do
    let .forallE _ m B _ ← whnf ty | throwError "genInd: minor"
    ty := B
    let some (.ctorInfo C) := (← getEnv).find? I.ctors[j]! | throwError "genInd: ctor"
    let mj ← forallBoundedTelescope m C.numFields fun fs t => do
      let mut recs : Array Nat := #[]
      for i in [0:fs.size] do
        let k ← forallTelescopeReducing (← inferType fs[i]!) fun _ b =>
          return b.getAppFn.constName? == some I.name
        if k then recs := recs.push i
      forallBoundedTelescope t recs.size fun ihs t => do
      forallTelescope t.headBeta fun ex _ => do
        let v' := ex.back!
        let q' := if path.isEmpty then none else ex[ex.size-2]?
        let idxR' := ex[:idxR.size].toArray
        let ct ← instantiateForall C.type (ps ++ fs)
        let idxE := ct.getAppArgs[I.numParams:].toArray
        -- walk through the fields
        let rec go (i : Nat) (c : Ctx) (ex rs conj : Array Expr) : MetaM Expr := do
          if h : i < fs.size then
            let f := fs[i]
            let A ← inferType f
            if ← isKind A then
              match q', path with
              | some q, [(s,k)] =>
                if s == I.name && k == i then
                  return ← withLocalDeclD `r tVal fun r =>
                    go (i+1) (c.addRel f q) (ex.push r) (rs.push r) conj
              | _, _ => pure ()
              withLocalDeclD `Rf (← kindRel A f) fun Rf => withLocalDeclD `r tVal fun r =>
                go (i+1) (c.addRel f Rf) (ex ++ #[Rf,r]) (rs.push r) conj
            else
              let p ← hidden A
              if !p.isEmpty && !(← isProp A) then
                let key := pathExpr f p
                let q ← match q' with
                  | some q => pure q
                  | none => throwError "genInd: hidden field in {I.name}"
                withLocalDeclD `r tVal fun r => do
                  let P ← relD c f A q
                  go (i+1) (c.addRel key q) (ex.push r) (rs.push r) (conj.push (mkApp P r).headBeta)
              else withLocalDeclD `r tVal fun r => do
                let Rf ← match recs.idxOf? i with
                  | some k => recRel c A f ihs[k]! I.numParams
                  | none => rel c A
                go (i+1) c (ex.push r) (rs.push r) (conj.push (mkApp2 Rf r f).headBeta)
          else
            let mut body := mkConst ``True
            for p in conj.reverse do body := mkApp2 (mkConst ``And) p body
            let mut k := 0
            let mut eqs := #[]
            for t in idxE do
              if ← isKind (← inferType t) then
                let l := idxR'[k]!
                let α ← inferType l
                eqs := eqs.push (mkApp3 (mkConst ``Eq [← getLvl α]) α l (← rel c t))
                k := k+1
            for p in eqs.reverse do body := mkApp2 (mkConst ``And) p body
            let val := mkApp2 (mkConst ``con) (mkNatLit j) (listOf tVal rs.toList)
            body := mkApp2 (mkConst ``And) (mkApp3 (mkConst ``Eq [oneL]) tVal v' val) body
            for x in ex.reverse do
              let α ← inferType x
              body := mkApp2 (mkConst ``Exists [← getLvl α]) α (← mkLambdaFVars #[x] body)
            return body
        let b ← go 0 c #[] #[] #[]
        mkLambdaFVars (fs ++ ihs ++ ex) b
    minors := minors.push mj
  let core := mkAppN base (minors ++ idx ++ #[x] ++ idxR ++ qs ++ #[v])
  if path.isEmpty then
    let val ← mkLambdaFVars (psAll ++ idxAll ++ #[v,x]) core
    addDef (relN I.name) I.levelParams (← inferType val) val
  else
    let val ← mkLambdaFVars (psAll ++ #[x] ++ qs ++ #[v]) core
    addDef (relDN I.name) I.levelParams (← inferType val) val
    let q := qs[0]!
    let α ← inferType q
    let b := mkAppN (mkConst (relDN I.name) us) (psAll ++ #[x,q,v])
    let val ← mkLambdaFVars (psAll ++ #[v,x])
      (mkApp2 (mkConst ``Exists [← getLvl α]) α (← mkLambdaFVars #[q] b))
    addDef (relN I.name) I.levelParams (← inferType val) val

/-- The parameters of a type with their relations. -/
partial def paramsAll (c : Ctx) (T : Expr) : MetaM (Expr × Array Expr) := do
  let T ← whnf T
  let f := T.getAppFn
  let mut ty ← inferType f
  let mut out := #[]
  for a in T.getAppArgs do
    let .forallE _ A B _ ← whnf ty | throwError "paramsAll"
    out := out.push a
    if ← isKind A then out := out.push (← rel c a)
    ty := B.instantiate1 a
  return (f,out)

/-- The relation `Val → Prop` of `x : A` with hidden relation `q`. -/
partial def relD (c : Ctx) (x A q : Expr) : MetaM Expr := do
  let (f,ps) ← paramsAll c A
  ensureRel f.constName!
  return mkAppN (mkConst (relDN f.constName!) f.constLevels!) (ps ++ #[x,q])

end

/-- The parts of a function relation. -/
inductive Shape where
  | data (us : List Level) (A B Ra Rb : Expr)
  | kind (us : List Level) (K B Q Rb : Expr)

partial def shape (R : Expr) : MetaM Shape := do
  let R := R.headBeta
  match R.getAppFn, R.getAppArgs with
  | .const ``Fn us, #[A,B,Ra,Rb] => return .data us A B Ra Rb
  | .const ``FnK us, #[A,B,Q,Rb] => return .kind us A B Q Rb
  | _, _ =>
    let R' ← whnfCore R
    if R' != R then return ← shape R'
    match ← withTransparency .all <| unfoldDefinition? R with
    | some R' => shape R'
    | none => throwError "shape: {R}"

/-- Position, evaluation and value of a variable. -/
def Ctx.access (c : Ctx) (en : Entry) : Expr × Expr :=
  let i := c.depth - 1 - en.level
  let ev := mkApp2 (mkConst ``Ev.var) c.env (mkNatLit i)
  match en.field with
  | none => (mkVar i,ev)
  | some (k,vs) => (mkApp2 (mkConst ``fld) (mkNatLit k) (mkVar i),
      mkAppN (mkConst ``evFld) #[c.env,mkVar i,mkNatLit k,vs,ev])

/-- The type of `f` depends on a type hidden in an argument. -/
def needsInline (T : Expr) : MetaM Bool :=
  forallTelescope T fun xs b => do
    let mut hid : Array Expr := #[]
    for x in xs do
      let A ← inferType x
      if !(← isKind A) && !(← isProp A) && !(← hidden A).isEmpty then hid := hid.push x
    if hid.isEmpty then return false
    let mut tys := #[b]
    for x in xs do
      let A ← inferType x
      unless ← isProp A do tys := tys.push A
    for t in tys do
      if (t.find? fun e => match e with
        | .proj _ _ x => hid.contains x
        | .app _ x => hid.contains x
        | _ => false).isSome then return true
    return false

mutual

/-- Translate `fun x : A => ...`. -/
partial def intro (c : Ctx) (n : Name) (A : Expr) (k : Ctx → Expr → MetaM Res) : MetaM Res := do
  withLocalDeclD n A fun x => withLocalDeclD `s tVal fun s => withLocalDeclD `a tVal fun a => do
    let c' := c.push a s
    let u ← getLvl A
    if ← isKind A then
      let Q ← kindRel A x
      let w ← getLvl Q
      withLocalDeclD (n.appendAfter "R") Q fun r => do
        let res ← k (c'.addRel x r) x
        let v ← getLvl res.T
        let B ← mkLambdaFVars #[x] res.T
        let Q ← mkLambdaFVars #[x] Q
        let Rb ← mkLambdaFVars #[x,r] res.R
        let f ← mkLambdaFVars #[x] res.e
        return {
          code := codeLam res.code
          T := ← mkForallFVars #[x] res.T
          R := mkAppN (mkConst ``FnK [u,v,w]) #[A,B,Q,Rb]
          e := f
          pf := mkAppN (mkConst ``Rz.lamK [u,v,w])
            #[c.env,A,B,Q,Rb,f,res.code,← mkLambdaFVars #[s,a,x,r] res.pf] }
    else
      let Ra ← rel c A
      withLocalDeclD `h (mkApp2 Ra a x).headBeta fun h => do
        let res ← opening c' x A {level := c.depth+1, R := Ra, h, value := a} fun c' => k c' x
        let v ← getLvl res.T
        let B ← mkLambdaFVars #[x] res.T
        let Rb ← mkLambdaFVars #[x] res.R
        let f ← mkLambdaFVars #[x] res.e
        return {
          code := codeLam res.code
          T := ← mkForallFVars #[x] res.T
          R := mkAppN (mkConst ``Fn [u,v]) #[A,B,Ra,Rb]
          e := f
          pf := mkAppN (mkConst ``Rz.lam [u,v])
            #[c.env,A,B,Ra,Rb,f,res.code,← mkLambdaFVars #[s,a,x,h] res.pf] }

/-- Register a variable. If its type hides a type, name the relation. -/
partial def opening (c : Ctx) (x A : Expr) (en : Entry) (k : Ctx → MetaM Res) : MetaM Res := do
  let p ← if ← isProp A then pure [] else hidden A
  if p.isEmpty then return ← k (c.set x en)
  let key := pathExpr x p
  let Q ← kindRel (← inferType key) key
  withLocalDeclD `q Q fun q => do
    let P := mkApp (← relD c x A q) en.value
    withLocalDeclD `hq P fun hq => do
      let res ← k ((c.set x {en with h := hq, hidden := some q}).addRel key q)
      if res.R.containsFVar q.fvarId! then throwError "result depends on a hidden type: {res.T}"
      let goal ← inferRz c res
      let pf := mkAppN (mkConst ``Exists.elim [← getLvl Q])
        #[Q,← mkLambdaFVars #[q] P,goal,en.h,← mkLambdaFVars #[q,hq] res.pf]
      return {res with pf}

partial def inferRz (c : Ctx) (r : Res) : MetaM Expr := do
  return mkAppN (mkConst ``Rz [← getLvl r.T]) #[r.T,c.env,r.code,r.R,r.e]

/-- Translate a term. -/
partial def go (c : Ctx) (e : Expr) : MetaM Res := do
  let e := e.consumeMData
  let T ← inferType e
  if (← isProp T) || (← propKind T) then
    let u ← getLvl T
    let R := mkApp (mkConst ``Any [u]) T
    let pf := mkApp3 (mkConst ``Rz.erase [u]) c.env T e
    return {code := codeLeaf, T, e, R, pf}
  match e with
  | .fvar id =>
    match c.vals.get? id with
    | some en =>
      let (code,ev) := c.access en
      let u ← getLvl T
      let h ← match en.hidden with
        | none => pure en.h
        | some q => do
          let Q ← inferType q
          let p ← withLocalDeclD `q Q fun q' => do
            mkLambdaFVars #[q'] (mkApp (← relD c e T q') en.value)
          pure <| mkAppN (mkConst ``Exists.intro [← getLvl Q]) #[Q,p,q,en.h]
      let pf := mkAppN (mkConst ``Rz.mk [u]) #[c.env,T,en.R,e,code,en.value,ev,h]
      return {code, T, e, R := en.R, pf}
    | none => match ← id.getValue? with
      | some v => go c v
      | none => throwError "go: unknown variable {e} : {T}"
  | .lit (.natVal n) =>
    let pf := mkApp2 (mkConst ``Rz.num) c.env (mkNatLit n)
    return {code := mkApp (mkConst ``numC) (mkNatLit n), T, e, R := mkConst ``RNat, pf}
  | .lam n A b _ => intro c n A fun c x => go c (b.instantiate1 x)
  | .letE n A v b _ =>
    if (← isKind A) || (← isProp A) then return ← go c (b.instantiate1 v)
    let hid := !(← hidden A).isEmpty
    let free ← withLocalDeclD n A fun x => do
      if !hid then return true
      try return !(← inferType (b.instantiate1 x)).containsFVar x.fvarId!
      catch _ => return false
    if !free then
      let v' ← structNorm v
      if v'.isFVar || v'.isProj || (← ctorFields? v').isSome then return ← go c (b.instantiate1 v')
    let rv ← go c v
    let k (x : Expr) : MetaM Res :=
      withLocalDeclD `s tVal fun s => withLocalDeclD `a tVal fun a => do
        withLocalDeclD `h (mkApp2 rv.R a x).headBeta fun h => do
          let c' := c.push a s
          let res ← opening c' x A {level := c.depth+1, R := rv.R, h, value := a} fun c' =>
            go c' (b.instantiate1 x)
          let sub (t : Expr) := t.replaceFVar x v
          let T := sub res.T
          let Rb := sub res.R
          let pf ← mkLambdaFVars #[s,a,h] res.pf
          return {
            code := codeApp (codeLam res.code) rv.code
            T, R := Rb, e := sub res.e
            pf := mkAppN (mkConst ``Rz.bind [← getLvl A,← getLvl T])
              #[c.env,A,T,rv.R,Rb,v,sub res.e,rv.code,res.code,rv.pf,sub pf] }
    if hid then withLocalDeclD n A k else withLetDecl n A v k
  | .proj s i b => project c s i b
  | .const .. | .app .. =>
    let f := e.getAppFn
    let as := e.getAppArgs
    if let some b ← stuck as then
      let body := (← kabstract e b)
      let A ← inferType b
      return ← go c (.letE `o A b body false)
    match f with
    | .lam n A b _ =>
      let a := as[0]!
      if as.size > 1 then go c (.letE n A a (mkAppN b as[1:]) false)
      else go c (.letE n A a b false)
    | .const n us =>
      if let some (s,i,b,rest) ← projection? e then
        if !(← hiddenOf s).isEmpty then
          return ← apply c (← project c s i b) rest
      if let some (C,_) ← ctorFields? e then
        if !(← hiddenOf C.induct).isEmpty then return ← generic c e T (← goD c e)
      let info ← getConstInfo n
      if info.isDefinition then
        if ← needsInline info.type then
          return ← go c (← inline (info.instantiateValueLevelParams! us) as)
      ensureReal n
      let some thm := (← getEnv).find? (realN n) | throwError "missing {realN n}"
      let ty := thm.instantiateTypeLevelParams us
      let R := ty.bindingBody!.getAppArgs[3]!
      let pf := mkApp (mkConst (realN n) us) c.env
      let r : Res := {code := mkConst (codeN n), T := ← inferType f, e := f, R, pf}
      apply c r as
    | _ => apply c (← go c f) as
  | _ => throwError "go: {e}"

/-- A structure with a hidden type that a type argument projects from, and
that does not compute to a variable or a constructor. -/
partial def stuck (as : Array Expr) : MetaM (Option Expr) := do
  for a in as do
    if a.isFVar || a.isSort then continue
    unless (a.find? fun e => e.isProj || e.isConst).isSome do continue
    unless ← isKind (← inferType a) do continue
    let found ← IO.mkRef (none : Option Expr)
    let _ ← Meta.transform a (pre := fun e => do
      if (← found.get).isSome then return .done e
      let b? ← match e with
        | .proj s _ b => pure (some (s,b))
        | _ => do pure ((← projection? e).map fun (s,_,b,_) => (s,b))
      if let some (s,b) := b? then
        if !b.hasLooseBVars && !(← hiddenOf s).isEmpty then
          let mut r ← structNorm b
          while r.isProj do r := r.projExpr!
          unless r.isFVar || (← ctorFields? r).isSome do
            found.set (some b)
            return .done e
      return .continue)
    if let some b := ← found.get then return some b
  return none

/-- Unfold a function on a structure with a hidden type. -/
partial def inline (f : Expr) (as : Array Expr) : MetaM Expr := do
  if as.isEmpty then return f
  match f with
  | .lam n A b _ =>
    let a := as[0]!
    let rest := as[1:].toArray
    if (← isKind A) || (← isProp A) || a.isFVar then return ← inline (b.instantiate1 a) rest
    if !(← hidden A).isEmpty then
      let free ← withLocalDeclD n A fun x => do
        return !(← inferType (b.instantiate1 x)).containsFVar x.fvarId!
      if !free then
        let a' ← structNorm a
        if a'.isFVar || a'.isProj || (← ctorFields? a').isSome then
          return ← inline (b.instantiate1 a') rest
      return ← withLocalDeclD n A fun x => do
        return Expr.letE n A a ((← inline (b.instantiate1 x) rest).abstract #[x]) false
    withLetDecl n A a fun x => do
      return Expr.letE n A a ((← inline (b.instantiate1 x) rest).abstract #[x]) false
  | _ => return mkAppN f as

partial def apply (c : Ctx) (r : Res) (as : Array Expr) : MetaM Res := do
  let mut r := r
  for a in as do
    match ← shape r.R with
    | .kind us K B Q Rb =>
      let ra ← rel c a
      let pf := mkAppN (mkConst ``Rz.appK us) #[c.env,K,B,Q,Rb,r.e,r.code,r.pf,a,ra]
      let T := (mkApp B a).headBeta
      let R := (mkApp2 Rb a ra).headBeta
      r := {code := codeApp r.code codeLeaf, T, e := mkApp r.e a, R, pf}
    | .data us A B Ra Rb =>
      let ra ← go c a
      let pf := mkAppN (mkConst ``Rz.app us) #[c.env,A,B,Ra,Rb,r.e,a,r.code,ra.code,r.pf,ra.pf]
      let T := (mkApp B a).headBeta
      let R := (mkApp Rb a).headBeta
      r := {code := codeApp r.code ra.code, T, e := mkApp r.e a, R, pf}
  return r

/-- Forget the relation of the hidden type. -/
partial def generic (c : Ctx) (e T : Expr) (d : ResD) : MetaM Res := do
  let R ← rel c T
  let u ← getLvl T
  let Q ← inferType d.q
  let goal := mkAppN (mkConst ``Rz [u]) #[T,c.env,d.code,R,e]
  withLocalDeclD `v tVal fun v => withLocalDeclD `ev (mkEv c.env d.code v) fun ev =>
    withLocalDeclD `h (mkApp d.P v).headBeta fun h => do
      let p ← withLocalDeclD `q Q fun q' => do
        mkLambdaFVars #[q'] (mkApp (← relD c e T q') v)
      let ex := mkAppN (mkConst ``Exists.intro [← getLvl Q]) #[Q,p,d.q,h]
      let b := mkAppN (mkConst ``Rz.mk [u]) #[c.env,T,R,e,d.code,v,ev,ex]
      let pf := mkAppN (mkConst ``RzD.elim)
        #[c.env,d.code,d.P,goal,d.pf,← mkLambdaFVars #[v,ev,h] b]
      return {code := d.code, T, R, e, pf}

/-- Translate a structure with its hidden relation. -/
partial def goD (c : Ctx) (e : Expr) : MetaM ResD := do
  let e ← structNorm e
  let T ← inferType e
  let path ← hidden T
  if path.isEmpty then throwError "goD: {T}"
  match e with
  | .fvar id =>
    let some en := c.vals.get? id | throwError "goD: {e}"
    let some q := en.hidden | throwError "goD: {e} is not open"
    let (code,ev) := c.access en
    let P ← relD c e T q
    let pf := mkAppN (mkConst ``RzD.mk) #[c.env,code,P,en.value,ev,en.h]
    return {code, q, P, pf}
  | .proj s i b =>
    let d ← goD c b
    let bT ← inferType b
    let (_,ps) ← paramsAll c bT
    ensureProj s i
    let us := (← whnf bT).getAppFn.constLevels!
    let pf := mkAppN (mkConst (projN s i) us) (ps ++ #[b,d.q,c.env,d.code,d.pf])
    let code := mkApp2 (mkConst ``fld) (mkNatLit i) (mkApp (mkConst ``sndC) d.code)
    let q ← hiddenRel c (pathExpr e path)
    return {code, q, P := ← relD c e T q, pf}
  | _ =>
    let some (C,as) ← ctorFields? e | throwError "goD: stuck {e}"
    let q ← hiddenRel c (pathExpr e path)
    let P ← relD c e T q
    let fs := as[C.numParams:].toArray
    -- translate the fields, then open the results one by one
    let rec walk (i : Nat) (codes vs evs ws hs : Array Expr) (k : Array Expr → Array Expr →
        Array Expr → Array Expr → Array Expr → MetaM Expr) (goal : Expr → Expr) :
        MetaM (Expr × Expr) := do
      if h : i < fs.size then
        let f := fs[i]
        let A ← inferType f
        if ← isKind A then
          let isHidden := path == [(C.induct,i)]
          let ws ← if isHidden then pure (ws.push valLeaf) else do
            pure ((ws.push (← rel c f)).push valLeaf)
          walk (i+1) (codes.push codeLeaf) (vs.push valLeaf)
            (evs.push (mkApp (mkConst ``Ev.leaf) c.env)) ws hs k goal
        else if !(← isProp A) && !(← hidden A).isEmpty then
          let d ← goD c f
          withLocalDeclD `v tVal fun v => withLocalDeclD `ev (mkEv c.env d.code v) fun ev =>
            withLocalDeclD `h (mkApp d.P v).headBeta fun h => do
              let (code,b) ← walk (i+1) (codes.push d.code) (vs.push v) (evs.push ev)
                (ws.push v) (hs.push h) k goal
              return (code,mkAppN (mkConst ``RzD.elim)
                #[c.env,d.code,d.P,goal code,d.pf,← mkLambdaFVars #[v,ev,h] b])
        else
          let r ← go c f
          withLocalDeclD `v tVal fun v => withLocalDeclD `ev (mkEv c.env r.code v) fun ev =>
            withLocalDeclD `h (mkApp2 r.R v f).headBeta fun h => do
              let (code,b) ← walk (i+1) (codes.push r.code) (vs.push v) (evs.push ev)
                (ws.push v) (hs.push h) k goal
              return (code,mkAppN (mkConst ``Rz.elim [← getLvl r.T])
                #[c.env,r.T,r.R,f,r.code,goal code,r.pf,← mkLambdaFVars #[v,ev,h] b])
      else
        let code := mkApp2 (mkConst ``conC) (mkNatLit 0) (listOf tCode codes.toList)
        return (code,← k codes vs evs ws hs)
    let (code,pf) ← walk 0 #[] #[] #[] #[] #[] (goal := fun code =>
        mkAppN (mkConst ``RzD) #[c.env,code,P]) fun codes vs evs ws hs => do
      let vl := listOf tVal vs.toList
      let val := mkApp2 (mkConst ``con) (mkNatLit 0) vl
      let ev := mkAppN (mkConst ``evCon) #[c.env,listOf tCode codes.toList,vl,mkNatLit 0,allEv c codes vs evs]
      let h ← build (mkApp P val) (ws ++ hs).toList
      return mkAppN (mkConst ``RzD.mk)
        #[c.env,mkApp2 (mkConst ``conC) (mkNatLit 0) (listOf tCode codes.toList),P,val,ev,h]
    return {code, q, P, pf}

partial def allEv (c : Ctx) (codes vs evs : Array Expr) : Expr := Id.run do
  let mut out := mkApp (mkConst ``All.nil) c.env
  let mut cs := []
  let mut ws := []
  for i in (List.range codes.size).reverse do
    out := mkAppN (mkConst ``All.cons)
      #[c.env,codes[i]!,vs[i]!,listOf tCode cs,listOf tVal ws,evs[i]!,out]
    cs := codes[i]!::cs
    ws := vs[i]!::ws
  return out

/-- Field `i` of `b`. -/
partial def project (c : Ctx) (s : Name) (i : Nat) (b : Expr) : MetaM Res := do
  if let some (C,as) ← ctorFields? b then return ← go c as[C.numParams+i]!
  let e := Expr.proj s i b
  let T ← inferType e
  let code (x : Expr) := mkApp2 (mkConst ``fld) (mkNatLit i) (mkApp (mkConst ``sndC) x)
  if (← hiddenOf s).isEmpty then
    let r ← go c b
    let bT ← whnf r.T
    let (_,ps) ← paramsAll c bT
    ensureProj s i
    let pf := mkAppN (mkConst (projN s i) bT.getAppFn.constLevels!) (ps ++ #[b,c.env,r.code,r.pf])
    return {code := code r.code, T, e, R := ← conclusion pf, pf}
  let b ← structNorm b
  if let some (C,as) ← ctorFields? b then return ← go c as[C.numParams+i]!
  let e := Expr.proj s i b
  if !(← hidden T).isEmpty then return ← generic c e T (← goD c e)
  let bT ← whnf (← inferType b)
  let (_,ps) ← paramsAll c bT
  ensureProj s i
  let us := bT.getAppFn.constLevels!
  if b.isFVar || b.isProj then
    let d ← goD c b
    let pf := mkAppN (mkConst (projN s i) us) (ps ++ #[b,d.q,c.env,d.code,d.pf])
    return {code := code d.code, T, e, R := ← conclusion pf, pf}
  throwError "project: open {b} first"

partial def conclusion (pf : Expr) : MetaM Expr := do
  let ty ← inferType pf
  return ty.getAppArgs[3]!

/-- The projection theorem for one field. -/
partial def ensureProj (s : Name) (i : Nat) : MetaM Unit := do
  if (← getEnv).contains (projN s i) then return
  ensureRel s
  clean do
  let some (.inductInfo I) := (← getEnv).find? s | throwError "ensureProj"
  let some (.ctorInfo C) := (← getEnv).find? I.ctors.head! | throwError "ensureProj"
  let us := I.levelParams.map mkLevelParam
  let path ← hiddenOf s
  tele {env := valLeaf} I.type I.numParams fun c ps psAll _ => do
  let S := mkAppN (mkConst s us) ps
  withLocalDeclD `x S fun x => withLocalDeclD `e tVal fun e => withLocalDeclD `c tCode fun cd => do
  let c := {c with env := e}
  let fieldTy ← do
    let mut ty ← instantiateForall C.type ps
    for j in [0:i] do
      let .forallE _ _ B _ ← whnf ty | throwError "ensureProj"
      ty := B.instantiate1 (.proj s j x)
    let .forallE _ A _ _ ← whnf ty | throwError "ensureProj"
    pure A
  let fx := Expr.proj s i x
  let code := mkApp2 (mkConst ``fld) (mkNatLit i) (mkApp (mkConst ``sndC) cd)
  -- positions of the witnesses
  let kinds ← forallBoundedTelescope (← instantiateForall C.type ps) C.numFields fun fs _ =>
    fs.mapM fun f => do return ← isKind (← inferType f)
  let onPath (j : Nat) := path == [(s,j)]
  let nw := (List.range kinds.size).foldl
    (fun n j => n + if kinds[j]! && !onPath j then 2 else 1) 0
  let rOf := (List.range kinds.size).foldl (fun (acc : Array Nat × Nat) j =>
    let k := if kinds[j]! && !onPath j then 1 else 0
    (acc.1.push (acc.2+k),acc.2+k+1)) (#[],0)
  let hOf := (List.range i).foldl (fun n j => n + if kinds[j]! then 0 else 1) (nw+1)
  if kinds[i]! then throwError "ensureProj: type field"
  let finish (goal v ev h : Expr) (mk : Expr → Expr → Expr → MetaM Expr) : MetaM Expr :=
    destruct h goal fun acc => do
      let rs := (List.range kinds.size).toArray.map fun j => acc[rOf.1[j]!]!
      let vs := listOf tVal rs.toList
      let ev' := mkAppN (mkConst ``evTup) #[e,cd,v,mkNatLit 0,vs,ev,acc[nw]!]
      mk vs ev' acc[hOf]!
  if path.isEmpty then
    let Rx := mkAppN (mkConst (relN s) us) psAll
    let h0T := mkAppN (mkConst ``Rz [← getLvl S]) #[S,e,cd,Rx,x]
    withLocalDeclD `h h0T fun h0 => do
      let Rf ← rel c fieldTy
      let u ← getLvl fieldTy
      let goal := mkAppN (mkConst ``Rz [u]) #[fieldTy,e,code,Rf,fx]
      withLocalDeclD `v tVal fun v => withLocalDeclD `ev (mkEv e cd v) fun ev =>
        withLocalDeclD `r (mkApp2 Rx v x) fun r => do
          let b ← finish goal v ev r fun vs ev h => do
            let args := #[e,fieldTy,Rf,fx,mkApp (mkConst ``sndC) cd,mkNatLit i,vs,ev,h]
            return mkAppN (mkConst ``Rz.fld [u]) args
          let pf := mkAppN (mkConst ``Rz.elim [← getLvl S])
            #[e,S,Rx,x,cd,goal,h0,← mkLambdaFVars #[v,ev,r] b]
          let xs := psAll ++ #[x,e,cd,h0]
          addThm (projN s i) I.levelParams (← mkForallFVars xs goal) (← mkLambdaFVars xs pf)
  else
    let key := pathExpr x path
    withLocalDeclD `q (← kindRel (← inferType key) key) fun q => do
      let P := mkAppN (mkConst (relDN s) us) (psAll ++ #[x,q])
      withLocalDeclD `h (mkAppN (mkConst ``RzD) #[e,cd,P]) fun h0 => do
        let c := c.addRel key q
        let fieldHidden := !(← hidden fieldTy).isEmpty
        let u ← getLvl fieldTy
        let sub := mkApp (mkConst ``sndC) cd
        let Rf ← if fieldHidden then relD c fx fieldTy q else rel c fieldTy
        let goal := if fieldHidden then mkAppN (mkConst ``RzD) #[e,code,Rf]
          else mkAppN (mkConst ``Rz [u]) #[fieldTy,e,code,Rf,fx]
        let mk (vs ev h : Expr) : MetaM Expr := do
          if fieldHidden then
            let val := mkApp2 (mkConst ``nth) (mkNatLit i) vs
            let ev' := mkAppN (mkConst ``evFld) #[e,sub,mkNatLit i,vs,ev]
            return mkAppN (mkConst ``RzD.mk) #[e,code,Rf,val,ev',h]
          else
            let args := #[e,fieldTy,Rf,fx,sub,mkNatLit i,vs,ev,h]
            return mkAppN (mkConst ``Rz.fld [u]) args
        withLocalDeclD `v tVal fun v => withLocalDeclD `ev (mkEv e cd v) fun ev =>
          withLocalDeclD `r (mkApp P v) fun r => do
            let b ← finish goal v ev r mk
            let pf := mkAppN (mkConst ``RzD.elim) #[e,cd,P,goal,h0,← mkLambdaFVars #[v,ev,r] b]
            let xs := psAll ++ #[x,q,e,cd,h0]
            addThm (projN s i) I.levelParams (← mkForallFVars xs goal) (← mkLambdaFVars xs pf)

partial def introN (c : Ctx) (ty : Expr) (n : Nat) (xs : Array Expr)
    (k : Ctx → Array Expr → Expr → MetaM Res) : MetaM Res := do
  if n == 0 then return ← k c xs ty
  let .forallE nm A B _ ← whnf ty | throwError "introN: {ty}"
  intro c nm A fun c x => introN c (B.instantiate1 x) (n-1) (xs.push x) k

partial def genCtor (C : ConstructorVal) : MetaM Res := do
  let us := C.levelParams.map mkLevelParam
  withLocalDeclD `e tVal fun e => do
  let c : Ctx := {env := e}
  let r ← introN c C.type (C.numParams + C.numFields) #[] fun c xs T => do
    let fs := xs[C.numParams:].toArray
    let mut codes := #[]
    let mut vs := #[]
    let mut evs := #[]
    let mut ws := #[]
    let mut hs := #[]
    for f in fs do
      if ← isKind (← inferType f) then
        codes := codes.push codeLeaf
        vs := vs.push valLeaf
        evs := evs.push (mkApp (mkConst ``Ev.leaf) c.env)
        ws := (ws.push (← rel c f)).push valLeaf
      else
        let some en := c.vals.get? f.fvarId! | throwError "genCtor"
        if en.hidden.isSome then throwError "genCtor: hidden type in {C.name}"
        let (code,ev) := c.access en
        codes := codes.push code
        vs := vs.push en.value
        evs := evs.push ev
        ws := ws.push en.value
        hs := hs.push en.h
    let j := mkNatLit C.cidx
    let code := mkApp2 (mkConst ``conC) j (listOf tCode codes.toList)
    let vl := listOf tVal vs.toList
    let val := mkApp2 (mkConst ``con) j vl
    let ev := mkAppN (mkConst ``evCon) #[c.env,listOf tCode codes.toList,vl,j,allEv c codes vs evs]
    let R ← rel c T
    let ex := mkAppN (mkConst C.name us) xs
    let h ← build (mkApp2 R val ex) (ws ++ hs).toList
    let pf := mkAppN (mkConst ``Rz.mk [← getLvl T]) #[c.env,T,R,ex,code,val,ev,h]
    return {code, T, R, e := ex, pf}
  return {r with pf := ← mkLambdaFVars #[e] r.pf}

partial def genRec (r : RecursorVal) : MetaM Res := do
  let listOfTy (t : Expr) : Expr := mkApp (mkConst ``List [zeroL]) t
  let I := r.getMajorInduct
  let some (.inductInfo info) := (← getEnv).find? I | throwError "genRec"
  unless (← hiddenOf I).isEmpty do throwError "genRec: {I} hides a type"
  if (← forallTelescope info.type fun _ b => return b.isProp) then
    throwError "genRec: {I} is a proposition"
  ensureRel I
  let us := r.levelParams.map mkLevelParam
  let ius := us.drop 1
  let np := r.numParams
  withLocalDeclD `e tVal fun e => do
  let res ← introN {env := e} r.type (np+1+r.numMinors+r.numIndices) #[] fun c xs T => do
    let ps := xs[:np].toArray
    let M := xs[np]!
    let ms := xs[np+1:np+1+r.numMinors].toArray
    let is := xs[np+1+r.numMinors:].toArray
    let some RM := c.find M | throwError "genRec: motive"
    let mut psAll := #[]
    for p in ps do
      psAll := psAll.push p
      if ← isKind (← inferType p) then psAll := psAll.push (← rel c p)
    let split (c : Ctx) (is : Array Expr) : MetaM (Array Expr × Array Expr) := do
      let mut all := #[]
      let mut rs := #[]
      for i in is do
        all := all.push i
        if ← isKind (← inferType i) then
          let r ← rel c i
          all := all.push r
          rs := rs.push r
      return (all,rs)
    let recAt (xs : Array Expr) := mkAppN (mkConst r.name us) (ps ++ #[M] ++ ms ++ xs)
    let relI := mkAppN (mkConst (relN I) ius) psAll
    withLocalDeclD `s tVal fun s => withLocalDeclD `bs (listOfTy tCode) fun bs => do
    -- ∃ w, App s a w ∧ RM is x w (rec x)
    let target (isAll : Array Expr) (is : Array Expr) (a x : Expr) : MetaM Expr := do
      let y := recAt (is.push x)
      withLocalDeclD `w tVal fun w => do
        let b := mkApp2 (mkConst ``And) (mkApp3 (mkConst ``App) s a w)
          (mkApp2 (mkAppN RM (isAll.push x)) w y)
        return mkApp2 (mkConst ``Exists [oneL]) tVal (← mkLambdaFVars #[w] b)
    -- the statement proved by induction
    let iT ← instantiateForall info.type ps
    let motive ← tele c iT r.numIndices fun _ is isAll _ => do
      let rs := isAll.filter (!is.contains ·)
      withLocalDeclD `x (mkAppN (mkConst I ius) (ps ++ is)) fun x => withLocalDeclD `a tVal fun a => do
        withLocalDeclD `h (mkApp2 (mkAppN relI isAll) a x) fun h => do
          mkLambdaFVars (is.push x) (← mkForallFVars (rs ++ #[a,h]) (← target isAll is a x))
    let mut minors := #[]
    let mut codes := #[]
    for j in [0:r.numMinors] do
      let some (.ctorInfo C) := (← getEnv).find? info.ctors[j]! | throwError "genRec"
      let ct ← instantiateForall (C.instantiateTypeLevelParams ius) ps
      let (mj,cj) ← forallBoundedTelescope ct C.numFields fun fs t => do
        let idxE := t.getAppArgs[np:].toArray
        let mut recs := #[]
        for f in fs do
          let k ← forallTelescopeReducing (← inferType f) fun _ b =>
            return b.getAppFn.constName? == some I
          if k then recs := recs.push f
        let ihT ← recs.mapM fun f => do
          forallTelescopeReducing (← inferType f) fun ys b => do
            let idx := b.getAppArgs[np:].toArray
            mkForallFVars ys (mkAppN motive (idx.push (mkAppN f ys))).headBeta
        withLocalDeclsD (ihT.mapIdx fun i t => ((`ih).appendIndexAfter i,fun _ => pure t)) fun ihs => do
        let cx := mkAppN (mkConst C.name ius) (ps ++ fs)
        forallTelescope (mkAppN motive (idxE.push cx)).headBeta fun ex goal => do
          let a := ex[ex.size-2]!
          let h := ex.back!
          let rsF := ex[:ex.size-2].toArray
          let codeRef ← IO.mkRef (none : Option Expr)
          let pf ← destruct h goal fun acc => do
            -- unpack the witnesses
            let mut c2 := {c.push a s with depth := c.depth + 4 + 2*j}
            let mut pos := 0
            let mut rs := #[]
            let mut kinds := #[]
            for f in fs do
              if ← isKind (← inferType f) then
                c2 := c2.addRel f acc[pos]!
                rs := rs.push acc[pos+1]!
                pos := pos+2
                kinds := kinds.push true
              else
                rs := rs.push acc[pos]!
                pos := pos+1
                kinds := kinds.push false
            let vs := listOf tVal rs.toList
            let eq := acc[pos]!
            let env0 := (c.push a s).env
            let env1 := mkApp2 (mkConst ``branch) (mkNatLit j)
              (mkApp2 (mkConst ``Val.node) (mkApp (mkConst ``tup) vs) env0)
            c2 := {c2 with env := env1}
            let eqs := acc[pos+1:pos+1+rsF.size].toArray
            pos := pos+1+rsF.size
            for i in [0:fs.size] do
              if !kinds[i]! then
                let f := fs[i]!
                let A ← inferType f
                let R ← rel c2 A
                let en : Entry := {level := c.depth+2, field := some (i,vs), R, h := acc[pos]!, value := rs[i]!}
                c2 := c2.set f en
                pos := pos+1
            -- the branch applies the minor premise
            let mut out ← apply c2 (← go c2 ms[j]!) fs
            for k in [0:recs.size] do
              let f := recs[k]!
              let A ← inferType f
              let n ← forallTelescopeReducing A fun ys _ => return ys.size
              let ih ← introN c2 A n #[] fun c3 ys b => do
                let arg ← go c3 (mkAppN f ys)
                let idx := b.getAppArgs[np:].toArray
                let (idxAll,idxR) ← split c3 idx
                let si := c3.depth - 1 - c.depth
                let R := mkAppN RM (idxAll.push (mkAppN f ys))
                let y := recAt (idx.push (mkAppN f ys))
                let T := (mkAppN M (idx.push (mkAppN f ys))).headBeta
                let step ← withLocalDeclD `a tVal fun a => do
                  withLocalDeclD `h (mkApp2 arg.R a arg.e).headBeta fun h =>
                    mkLambdaFVars #[a,h] (mkAppN (mkAppN ihs[k]! ys) (idxR ++ #[a,h]))
                let pf := mkAppN (mkConst ``Rz.self [← getLvl arg.T,← getLvl T])
                    #[c3.env,arg.T,T,arg.R,R,arg.e,y,s,mkVar si,arg.code,
                      mkApp2 (mkConst ``Ev.var) c3.env (mkNatLit si),arg.pf,step]
                return {code := codeApp (mkVar si) arg.code, T, R, e := y, pf}
              let .data vs' A' B Ra Rb ← shape out.R | throwError "genRec: minor"
              let pf := mkAppN (mkConst ``Rz.app vs')
                  #[env1,A',B,Ra,Rb,out.e,ih.e,out.code,ih.code,out.pf,ih.pf]
              let T := (mkApp B ih.e).headBeta
              let R := (mkApp Rb ih.e).headBeta
              out := {code := codeApp out.code ih.code, T, e := mkApp out.e ih.e, R, pf}
            codeRef.set (some out.code)
            let len := mkApp2 (mkConst ``List.length [zeroL]) tCode bs
            let lt := mkApp4 (mkConst ``LT.lt [zeroL]) (mkConst ``Nat) (mkConst ``instLTNat) (mkNatLit j) len
            let bt := mkApp2 (mkConst ``Eq.refl [oneL]) (mkConst ``Bool) (mkConst ``Bool.true)
            let lt ← mkExpectedTypeHint
              (mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit (j+1)) (mkNatLit r.numMinors) bt) lt
            let body := mkAppN (mkConst ``Rz.select [← getLvl out.T])
              #[env0,out.T,out.R,out.e,mkVar 0,a,mkNatLit j,vs,bs,
                mkApp2 (mkConst ``Ev.var) env0 (mkNatLit 0),eq,lt,out.pf]
            -- move along the equations for type indices
            let mut body := body
            for i in [0:rsF.size] do
              let R := rsF[i]!
              let ty ← inferType R
              let some (_,_,R0) := (← inferType eqs[i]!).eq? | throwError "genRec: index"
              let u ← getLvl ty
              if rsF.size > 1 then throwError "genRec: several type indices"
              let mut all := #[]
              for t in idxE do
                all := all.push t
                if ← isKind (← inferType t) then all := all.push R
              let g ← target all idxE a cx
              let mot ← mkLambdaFVars #[R] g
              let sym := mkAppN (mkConst ``Eq.symm [u]) #[ty,R,R0,eqs[i]!]
              body := mkAppN (mkConst ``Eq.subst [u]) #[ty,mot,R0,R,sym,body]
            return body
          let some cj ← codeRef.get | throwError "genRec: code"
          return (← mkLambdaFVars (fs ++ ihs ++ ex) pf,cj)
      minors := minors.push mj
      codes := codes.push cj
    let bsV := listOf tCode codes.toList
    let body := mkApp2 (mkConst ``dispatch) (mkVar 0) bsV
    let self := mkApp2 (mkConst ``Val.clo) c.env body
    let ind := mkAppN (mkConst r.name (zeroL::ius)) (ps ++ #[motive] ++ minors)
    let ind := (ind.replaceFVar bs bsV).replaceFVar s self
    let (isAll,rs) ← split c is
    let .forallE nm A B _ ← whnf T | throwError "genRec: major"
    withLocalDeclD nm A fun x => withLocalDeclD `a tVal fun a => do
      let Ra := mkAppN relI isAll
      withLocalDeclD `h (mkApp2 Ra a x) fun h => do
        let Bx := B.instantiate1 x
        let R := mkAppN RM (isAll.push x)
        let u ← getLvl A
        let v ← getLvl Bx
        let f ← mkLambdaFVars #[x] (recAt (is.push x))
        let B ← mkLambdaFVars #[x] Bx
        let Rb ← mkLambdaFVars #[x] R
        let step ← mkLambdaFVars #[a,x,h] (mkAppN ind (is ++ #[x] ++ rs ++ #[a,h]))
        return {
          code := codeLam body, T, e := f
          R := mkAppN (mkConst ``Fn [u,v]) #[A,B,Ra,Rb]
          pf := mkAppN (mkConst ``Rz.fix [u,v]) #[c.env,A,B,Ra,Rb,f,body,step] }
  return {res with pf := ← mkLambdaFVars #[e] res.pf}

/-- Make sure `CodeOf.n` and `ProofOf.n` exist. -/
partial def ensureReal (n : Name) : MetaM Unit := do
  if (← getEnv).contains (realN n) then return
  if (← bad.get).contains n then throwError "{n} failed before"
  bad.modify (·.insert n)
  let some info := (← getEnv).find? n | throwError "ensureReal: {n}"
  let us := info.levelParams.map mkLevelParam
  clean do
    let res : Res ← try
        if let some sw := (← getEnv).find? (swapN n) then
          let ty := sw.instantiateTypeLevelParams us
          let some (T,l,rhs) := ty.eq? | throwError "swap: {ty}"
          unless l == mkConst n us do throwError "swap for {n} has left side {l}"
          withLocalDeclD `e tVal fun e => do
            let r ← go {env := e} rhs
            let u ← getLvl T
            let f := mkConst n us
            let mot ← withLocalDeclD `f T fun f => do
              mkLambdaFVars #[f] (mkAppN (mkConst ``Rz [u]) #[T,e,r.code,r.R,f])
            let sym := mkAppN (mkConst ``Eq.symm [u]) #[T,f,rhs,mkConst (swapN n) us]
            let pf := mkAppN (mkConst ``Eq.subst [u]) #[T,mot,rhs,f,sym,r.pf]
            return {r with e := f, pf := ← mkLambdaFVars #[e] pf}
        else match info with
        | .ctorInfo C => genCtor C
        | .recInfo r => genRec r
        | .defnInfo d => withLocalDeclD `e tVal fun e => do
          let r ← go {env := e} d.value
          return {r with pf := ← mkLambdaFVars #[e] r.pf}
        | _ => throwError "{n} has no definition to translate"
      catch ex => throwError "{n}:\n{ex.toMessageData}"
    if res.code.hasFVar then throwError "{n}: open code"
    addDef (codeN n) [] tCode res.code
    let R ← rel {env := valLeaf} info.type
    let u ← getLvl info.type
    let ty ← withLocalDeclD `e tVal fun e =>
      mkForallFVars #[e] (mkAppN (mkConst ``Rz [u])
        #[info.type,e,mkConst (codeN n),R,mkConst n us])
    try addThm (realN n) info.levelParams ty res.pf
    catch ex => throwError "kernel rejects {n}:\n{ex.toMessageData}"
  bad.modify (·.erase n)

end

/-! ## Order of work -/

/-- Which arguments of a constant carry data. -/
def relevant (n : Name) (cache : IO.Ref (NameMap (Array Bool))) : MetaM (Array Bool) := do
  if let some r := (← cache.get).find? n then return r
  let r ← forallTelescope (← getConstInfo n).type fun xs _ => xs.mapM fun x => do
    let A ← inferType x
    return !((← isKind A) || (← isProp A) || (← propKind A))
  cache.modify (·.insert n r)
  return r

/-- The definitions that the program for `n` calls, up to some extra ones. -/
partial def calls (e : Expr) (cache : IO.Ref (NameMap (Array Bool))) (out : IO.Ref NameSet) :
    MetaM Unit := do
  match e with
  | .const n _ => out.modify (·.insert n)
  | .app .. =>
    let f := e.getAppFn
    let as := e.getAppArgs
    if let .const n _ := f then
      let r ← relevant n cache
      out.modify (·.insert n)
      for i in [0:as.size] do if r.getD i true then calls as[i]! cache out
    else
      calls f cache out
      for a in as do calls a cache out
  | .lam _ _ b _ => calls b cache out
  | .letE _ _ v b _ => calls v cache out; calls b cache out
  | .mdata _ b => calls b cache out
  | .proj _ _ b => calls b cache out
  | _ => return ()

/-- Translate the definitions below `root`, callees first. This keeps the
recursion shallow and changes nothing else. -/
partial def ensureAll (root : Name) : MetaM Unit := do
  let cache ← IO.mkRef {}
  bad.set {}
  let mut seen : NameSet := {}
  let mut todo : List (Name × Bool) := [(root,false)]
  repeat
    let (n,ready)::rest := todo | break
    todo := rest
    if ready then
      if n != root then try ensureReal n catch _ => pure ()
      continue
    if seen.contains n || (← getEnv).contains (realN n) then continue
    seen := seen.insert n
    let some (.defnInfo d) := (← getEnv).find? n | continue
    if (← isKind d.type) || (← isProp d.type) then continue
    let body ← match (← getEnv).find? (swapN n) with
      | some sw => pure (sw.type.eq?.map fun (_,_,r) => r).get!
      | none => pure d.value
    let out ← IO.mkRef {}
    calls body cache out
    let inl ← needsInline d.type
    todo := (← out.get).toList.map (·,false) ++ (if inl then [] else [(n,true)]) ++ todo
  ensureReal root

/-- `extract f` writes and checks the program for `f` and everything it uses. -/
elab "extract " ids:ident+ : command => liftTermElabM do
  for i in ids do
    let n ← realizeGlobalConstNoOverloadWithInfo i
    ensureAll n

elab "rel% " t:term : term => do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  rel {env := valLeaf} (← inferType e)

end EH26.ComputeExtract
