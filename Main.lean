import Goldbach

open Goldbach

private partial def runRange (cur hi verified maxP maxN : Nat) : IO UInt32 := do
  if cur > hi then
    IO.println s!"Verified {verified} even integers up to {hi}."
    IO.println s!"Largest minimal Goldbach prime observed: p({maxN}) = {maxP} ({maxP} + {maxN - maxP} = {maxN})"
    return 0
  else
    match findGoldbachPrime cur with
    | some p =>
      let (nextMaxP, nextMaxN) :=
        if p > maxP then (p, cur) else (maxP, maxN)
      runRange (cur + 2) hi (verified + 1) nextMaxP nextMaxN
    | none =>
      IO.eprintln s!"UNEXPECTED FAILURE at n = {cur}!"
      return 1

private def parseArgs (args : List String) : Except String (Nat × Nat) :=
  match args with
  | [] => .ok (4, 10000)
  | [hiStr] =>
    match hiStr.toNat? with
    | some hi => .ok (4, hi)
    | none => .error s!"Invalid upper bound: {hiStr}"
  | [loStr, hiStr] =>
    match loStr.toNat?, hiStr.toNat? with
    | some lo, some hi => .ok (lo, hi)
    | _, _ => .error s!"Invalid bounds: {loStr} {hiStr}"
  | _ => .error "Usage: goldbach_check [end] | goldbach_check <start> <end>"

def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error msg =>
    IO.eprintln msg
    return 2
  | .ok (lo, hi) =>
    let start := if lo < 4 then 4 else if lo % 2 = 0 then lo else lo + 1
    if hi < start then
      IO.println s!"Empty even interval [{lo}, {hi}]."
      return 0
    else
      IO.println s!"Running formally verified Goldbach checker on even integers in [{start}, {hi}]..."
      runRange start hi 0 0 0
