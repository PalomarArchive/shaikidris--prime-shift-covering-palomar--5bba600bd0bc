module
public import Solution
public import Lean.Util.CollectAxioms

@[expose] public section

#print axioms PrimeShifts.minShiftCover_shortInterval_order
#print axioms PrimeShifts.minShiftCover_dyadic_order
#print axioms PrimeShifts.minShiftCover_sharp_fraction
#print axioms PrimeShifts.theorem_1_fixed_fraction_and_several_partner_covers
#print axioms PrimeShifts.theorem_2_complete_cover_grh
#print axioms PrimeShifts.theorem_3_adaptive_obstruction_and_density_one
#print axioms PrimeShifts.theorem_4_common_list_poisson_partner_law

open Lean Elab Command in
run_cmd do
  for root in #[`PrimeShifts.minShiftCover_shortInterval_order,
      `PrimeShifts.minShiftCover_dyadic_order,
      `PrimeShifts.minShiftCover_sharp_fraction,
      `PrimeShifts.theorem_1_fixed_fraction_and_several_partner_covers,
      `PrimeShifts.theorem_2_complete_cover_grh,
      `PrimeShifts.theorem_3_adaptive_obstruction_and_density_one,
      `PrimeShifts.theorem_4_common_list_poisson_partner_law] do
    let declaration ← liftCoreM <| getConstInfo root
    for used in declaration.type.getUsedConstants do
      if used.toString.startsWith (root.toString ++ "._proof_") then
        throwError m!"Generated index proof {used} in compared type {root}"
    let deps ← liftCoreM root.transitivelyUsedConstants
    if deps.contains `Lean.ofReduceBool then
      throwError m!"Forbidden proof dependency Lean.ofReduceBool in {root}"
