import OPR14.Accelerated
import OPR14.Anchors
import OPR14.Approximation
import OPR14.CRT
import OPR14.Capacity
import OPR14.Cells
import OPR14.Challenge
import OPR14.Clipped
import OPR14.Cover
import OPR14.DP
import OPR14.Decisions
import OPR14.EncodingModel
import OPR14.Estimate
import OPR14.Exact
import OPR14.Family
import OPR14.Flat
import OPR14.Gadget
import OPR14.Game
import OPR14.GameModel
import OPR14.Gap
import OPR14.Geometric
import OPR14.Hardness
import OPR14.Intervals
import OPR14.Joint
import OPR14.Labels
import OPR14.Model
import OPR14.Options
import OPR14.Pairs
import OPR14.Polyhedral
import OPR14.Primes
import OPR14.Projection
import OPR14.Purchase
import OPR14.Refill
import OPR14.Relabel
import OPR14.RelaxationModel
import OPR14.Relaxed
import OPR14.Saddle
import OPR14.Scan
import OPR14.ScanModel
import OPR14.Scheme
import OPR14.Segments
import OPR14.Separation
import OPR14.Static
import OPR14.Stride
import OPR14.Support
import OPR14.Threshold
import OPR14.Triples
import OPR14.Vectors
import Statement
import Lean.Util.CollectAxioms

#print axioms OPR14.Statement.reduction
#print axioms OPR14.Statement.scan
#print axioms OPR14.Statement.approximation
#print axioms OPR14.Statement.sharp_comparison

/- Check the full module data, including private names, recursors and generated auxiliaries.
   The 43 original modules are retained. Four model splits, Challenge and Statement
   account for six more modules. Counts are for this pinned compiler and source tree. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let expected : List (Name × Nat) := [
    (`OPR14.Accelerated, 2),
    (`OPR14.Anchors, 27),
    (`OPR14.Approximation, 7),
    (`OPR14.CRT, 25),
    (`OPR14.Capacity, 19),
    (`OPR14.Cells, 17),
    (`OPR14.Challenge, 4),
    (`OPR14.Clipped, 10),
    (`OPR14.Cover, 27),
    (`OPR14.DP, 32),
    (`OPR14.Decisions, 13),
    (`OPR14.EncodingModel, 173),
    (`OPR14.Estimate, 12),
    (`OPR14.Exact, 2),
    (`OPR14.Family, 62),
    (`OPR14.Flat, 16),
    (`OPR14.Gadget, 32),
    (`OPR14.Game, 8),
    (`OPR14.GameModel, 113),
    (`OPR14.Gap, 6),
    (`OPR14.Geometric, 65),
    (`OPR14.Hardness, 38),
    (`OPR14.Intervals, 14),
    (`OPR14.Joint, 4),
    (`OPR14.Labels, 51),
    (`OPR14.Model, 53),
    (`OPR14.Options, 20),
    (`OPR14.Pairs, 13),
    (`OPR14.Polyhedral, 6),
    (`OPR14.Primes, 17),
    (`OPR14.Projection, 30),
    (`OPR14.Purchase, 8),
    (`OPR14.Refill, 17),
    (`OPR14.Relabel, 9),
    (`OPR14.RelaxationModel, 41),
    (`OPR14.Relaxed, 21),
    (`OPR14.Saddle, 25),
    (`OPR14.Scan, 8),
    (`OPR14.ScanModel, 116),
    (`OPR14.Scheme, 11),
    (`OPR14.Segments, 33),
    (`OPR14.Separation, 21),
    (`OPR14.Static, 10),
    (`OPR14.Stride, 8),
    (`OPR14.Support, 3),
    (`OPR14.Threshold, 14),
    (`OPR14.Triples, 26),
    (`OPR14.Vectors, 6),
    (`Statement, 4)]
  let mut remaining := expected
  let mut count : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`OPR14).isPrefixOf name || name == `Statement then
      unless remaining.lookup name == some data.constNames.size do
        throwError "Unexpected module or declaration count: {name} ({data.constNames.size})"
      remaining := remaining.filter fun entry => entry.1 != name
      for decl in data.constNames do
        for ax in ← collectAxioms decl do
          unless allowed.contains ax do
            throwError "{decl} depends on forbidden axiom {ax}"
        count := count + 1
  unless remaining.isEmpty && expected.length == 49 && count == 1299 do
    throwError "Incomplete axiom audit: {count} declarations; missing {remaining.map Prod.fst}"
  IO.println s!"Axiom audit passed for {count} local declarations across {expected.length} modules"
