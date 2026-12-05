import Lean

/-!
`#assumptions T` prints what the proof of `T` rests on: its hypotheses, marking those
the proof never uses, and the unproved steps it reaches (every axiom other than Lean's
own three).

`#same_physics A B` fails unless `A` and `B` prove the same statement, use the same
assumptions and reach the same unproved steps. On success it prints that common record.

A hypothesis is a physical assumption if its head constant lives in `Assume.<Stage>`,
and a mathematical side condition if it lives in `Regular`.
-/

open Lean Meta Elab Command

namespace AssumptionMap

def stageRank (s : String) : Nat :=
  let order := ["Gravity", "Symmetry", "Content"]
  (order.idxOf? s).getD order.length

structure Hyp where
  name : String
  category : String
  stage : String
  statement : String
  used : Bool

def classify (n : Name) : String × String :=
  let cs := n.components.map toString
  match cs.idxOf? "Assume" with
  | some i => ("assumption", ".".intercalate ((cs.drop (i + 1)).dropLast))
  | none => if cs.contains "Regular" then ("regularity", "") else ("other", "")

/-- The `Prop` hypotheses of a theorem. `used` is syntactic: does the proof term mention it. -/
def hypsOf (info : ConstantInfo) : MetaM (Array Hyp) :=
  forallTelescope info.type fun xs _ => do
    let body := match info with
      | .thmInfo t => t.value.beta xs
      | _ => mkConst ``True
    let mut out : Array Hyp := #[]
    for x in xs do
      let ty ← instantiateMVars (← inferType x)
      if ← isProp ty then
        let (category, stage) := match ty.getAppFn.constName? with
          | some c => classify c
          | none => ("other", "")
        out := out.push {
          name := (← x.fvarId!.getDecl).userName.toString, category, stage,
          statement := toString (← ppExpr ty), used := body.containsFVar x.fvarId! }
    return out

def unprovedSteps (n : Name) : CoreM (List Name) := do
  let core := [``propext, ``Classical.choice, ``Quot.sound]
  return ((← collectAxioms n).toList.filter (!core.contains ·)).mergeSort
    (·.toString ≤ ·.toString)

def hypLine (h : Hyp) : String :=
  let tag := match h.category with
    | "assumption" => s!"[{h.stage}] "
    | "regularity" => "[regularity] "
    | _ => "[not in vocabulary] "
  s!"  {tag}({h.name}) {h.statement}{if h.used then "" else "   <-- UNUSED"}"

elab "#assumptions " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let hyps ← liftTermElabM <| hypsOf (← getConstInfo n)
  let sorted := hyps.qsort fun a b => stageRank a.stage < stageRank b.stage
  let steps ← liftCoreM <| unprovedSteps n
  logInfo m!"{n}\nunproved steps: {steps}\nhypotheses:\n{
    "\n".intercalate (sorted.toList.map hypLine)}"

elab "#same_physics " a:ident b:ident : command => do
  let na ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let nb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let ia ← getConstInfo na
  let ib ← getConstInfo nb
  unless ← liftTermElabM (isDefEq ia.type ib.type) do
    throwError "#same_physics: {na} and {nb} do not prove the same statement"
  let ha ← liftTermElabM <| hypsOf ia
  let hb ← liftTermElabM <| hypsOf ib
  let sa ← liftCoreM <| unprovedSteps na
  let sb ← liftCoreM <| unprovedSteps nb
  let mut problems : Array String := #[]
  if sa != sb then
    problems := problems.push s!"unproved steps differ:\n    {na}: {sa}\n    {nb}: {sb}"
  for (x, y) in ha.zip hb do
    if x.category == "other" then
      problems := problems.push s!"hypothesis ({x.name}) {x.statement} is not in the vocabulary"
    if x.category == "assumption" && x.used != y.used then
      problems := problems.push
        s!"assumption ({x.name}) {x.statement} used by {if x.used then na else nb} only"
  unless problems.isEmpty do
    throwError "#same_physics FAILED for {na} vs {nb}:\n  {"\n  ".intercalate problems.toList}"
  let assum := (ha.filter (·.category == "assumption")).qsort
    fun x y => stageRank x.stage < stageRank y.stage
  let regDiff := (ha.zip hb).filter (fun (x, y) => x.category == "regularity" && x.used != y.used)
  let regLines := regDiff.toList.map fun (x, _) =>
    s!"  ({x.name}) {x.statement}: used by {if x.used then na else nb} only"
  logInfo m!"#same_physics OK: {na} and {nb}\nunproved steps: {sa}\nassumptions, by stage:\n{
    "\n".intercalate (assum.toList.map hypLine)}\nregularity conditions differing between the proofs:\n{
    if regLines.isEmpty then "  none" else "\n".intercalate regLines}"

end AssumptionMap
