/-
  MatCli.Verification.DiagnosticSoundness

  Kernel-checked guarantees for structured findings. Core checker reflection
  and the contract equivalence remain in Verification.Soundness.
-/
import MatCli.Verification.Soundness

namespace MatCli.Verification.Soundness

open MatCli.Types
open MatCli.Derivation
open MatCli.Verification

universe u v
variable {Fact : Type u} {Action : Type v}
  [DecidableEq Fact] [DecidableEq Action]

/-! Finding generation soundness. -/

theorem enumerateFrom_value_mem {α : Type _}
    (start : Nat) (values : List α) {indexed : Indexed α} :
    indexed ∈ enumerateFrom start values → indexed.value ∈ values := by
  intro hmem
  induction values generalizing start with
  | nil => simp [enumerateFrom] at hmem
  | cons head tail ih =>
      have hcases : indexed = { index := start, value := head } ∨
          indexed ∈ enumerateFrom (start + 1) tail := by
        simpa [enumerateFrom, List.mem_cons] using hmem
      cases hcases with
      | inl heq =>
          subst indexed
          simp
      | inr htail =>
          exact List.mem_cons_of_mem head (ih (start + 1) htail)

theorem enumerate_value_mem {α : Type _}
    (values : List α) {indexed : Indexed α} :
    indexed ∈ enumerate values → indexed.value ∈ values := by
  exact enumerateFrom_value_mem 0 values

theorem missingValues_sound (values declared : List Fact) {value : Fact} :
    value ∈ missingValues values declared →
      value ∈ values ∧ value ∉ declared := by
  intro hmem
  have hparts := List.mem_filter.1 hmem
  refine ⟨hparts.1, ?_⟩
  intro hdeclared
  have htrue := memB_complete hdeclared
  cases hvalue : memB value declared <;> simp [hvalue] at hparts htrue

theorem supportingRules_sound
    (bundle : Bundle Fact Action) (facts : FactSet Fact)
    (verdict : Verdict Action)
    (hderived : memB verdict (derivedVerdicts bundle.rules facts) = true) :
    RulesSupport bundle facts verdict
      (supportingRules bundle.rules facts verdict) := by
  have hverdictMem : verdict ∈ derivedVerdicts bundle.rules facts :=
    memB_sound hderived
  have hmapped : verdict ∈
      (activeRules bundle.rules facts).map (fun rule => rule.out) := by
    simpa [activeRules, derivedVerdicts] using hverdictMem
  rcases List.mem_map.1 hmapped with ⟨witness, hwitnessActive, hout⟩
  have hwitnessSupport :
      witness ∈ supportingRules bundle.rules facts verdict := by
    apply List.mem_filter.2
    exact ⟨hwitnessActive, by simpa [decide_eq_true_iff] using hout⟩
  constructor
  · intro hempty
    rw [hempty] at hwitnessSupport
    cases hwitnessSupport
  · intro rule hrule
    have hsupportParts := List.mem_filter.1 hrule
    have hactiveParts := List.mem_filter.1 hsupportParts.1
    have hchecks := bool_and_eq_true hactiveParts.2
    have hshadowedFalse : shadowedB bundle.rules facts rule = false := by
      cases hvalue : shadowedB bundle.rules facts rule <;>
        simp [hvalue] at hchecks ⊢
    exact ⟨hactiveParts.1, firesB_sound rule facts hchecks.1,
      notShadowed_of_shadowedB_false bundle.rules facts rule hshadowedFalse,
      decide_eq_true_iff.1 hsupportParts.2⟩

theorem ruleFindings_sound
    (bundle : Bundle Fact Action) (indexed : Indexed (Rule Fact Action))
    (hindexed : indexed.value ∈ bundle.rules) {finding : Finding Fact Action} :
    finding ∈ ruleFindings bundle indexed →
      finding.DescribesViolation bundle := by
  intro hfinding
  have hcases :
      finding ∈ (missingValues indexed.value.premises bundle.declaredFacts).map
        (fun fact => Finding.undeclaredRuleFact indexed.index indexed.value fact) ∨
      finding ∈ (if memB (Verdict.action indexed.value.out) bundle.declaredActions
        then [] else [Finding.undeclaredRuleAction indexed.index indexed.value
          (Verdict.action indexed.value.out)]) := by
    simpa [ruleFindings] using List.mem_append.1 hfinding
  cases hcases with
  | inl hfactFinding =>
      rcases List.mem_map.1 hfactFinding with ⟨fact, hmissing, heq⟩
      rw [← heq]
      have hparts := missingValues_sound
        indexed.value.premises bundle.declaredFacts hmissing
      exact ⟨hindexed, hparts.1, hparts.2⟩
  | inr hactionFinding =>
      cases haction : memB (Verdict.action indexed.value.out)
          bundle.declaredActions with
      | true => simp [haction] at hactionFinding
      | false =>
          have heq : finding = Finding.undeclaredRuleAction indexed.index
              indexed.value (Verdict.action indexed.value.out) := by
            simpa [haction] using hactionFinding
          subst finding
          refine ⟨hindexed, rfl, ?_⟩
          intro hdeclared
          have htrue := memB_complete hdeclared
          cases haction ▸ htrue

theorem incompatibleEntryFindings_sound
    (bundle : Bundle Fact Action) (indexed : Indexed (IncompatiblePair Action))
    (hindexed : indexed.value ∈ bundle.incompatibilities)
    {finding : Finding Fact Action} :
    finding ∈ incompatibleEntryFindings bundle indexed →
      finding.DescribesViolation bundle := by
  intro hfinding
  have hcases :
      finding ∈ (if memB indexed.value.left bundle.declaredActions then [] else
        [Finding.undeclaredIncompatibilityAction
          indexed.index indexed.value indexed.value.left]) ∨
      finding ∈ (if memB indexed.value.right bundle.declaredActions ||
          decide (indexed.value.right = indexed.value.left) then [] else
        [Finding.undeclaredIncompatibilityAction
          indexed.index indexed.value indexed.value.right]) := by
    simpa [incompatibleEntryFindings] using List.mem_append.1 hfinding
  cases hcases with
  | inl hleftFinding =>
      cases hleft : memB indexed.value.left bundle.declaredActions with
      | true => simp [hleft] at hleftFinding
      | false =>
          have heq : finding = Finding.undeclaredIncompatibilityAction
              indexed.index indexed.value indexed.value.left := by
            simpa [hleft] using hleftFinding
          subst finding
          refine ⟨hindexed, Or.inl rfl, ?_⟩
          intro hdeclared
          have htrue := memB_complete hdeclared
          cases hleft ▸ htrue
  | inr hrightFinding =>
      cases hright : memB indexed.value.right bundle.declaredActions <;>
        cases hequal : decide (indexed.value.right = indexed.value.left)
      all_goals try simp [hright, hequal] at hrightFinding
      have heq : finding = Finding.undeclaredIncompatibilityAction
          indexed.index indexed.value indexed.value.right := by
        simpa [hright, hequal] using hrightFinding
      subst finding
      refine ⟨hindexed, Or.inr rfl, ?_⟩
      intro hdeclared
      have htrue := memB_complete hdeclared
      cases hright ▸ htrue

theorem infeasibleEntryFindings_sound
    (bundle : Bundle Fact Action)
    (indexed : Indexed (InfeasibleWhen Fact Action))
    (hindexed : indexed.value ∈ bundle.infeasibilities)
    {finding : Finding Fact Action} :
    finding ∈ infeasibleEntryFindings bundle indexed →
      finding.DescribesViolation bundle := by
  intro hfinding
  have hcases :
      finding ∈ (missingValues indexed.value.whenFacts bundle.declaredFacts).map
        (fun fact => Finding.undeclaredInfeasibilityFact
          indexed.index indexed.value fact) ∨
      finding ∈ (if memB indexed.value.action bundle.declaredActions then [] else
        [Finding.undeclaredInfeasibilityAction
          indexed.index indexed.value indexed.value.action]) := by
    simpa [infeasibleEntryFindings] using List.mem_append.1 hfinding
  cases hcases with
  | inl hfactFinding =>
      rcases List.mem_map.1 hfactFinding with ⟨fact, hmissing, heq⟩
      rw [← heq]
      have hparts := missingValues_sound
        indexed.value.whenFacts bundle.declaredFacts hmissing
      exact ⟨hindexed, hparts.1, hparts.2⟩
  | inr hactionFinding =>
      cases haction : memB indexed.value.action bundle.declaredActions with
      | true => simp [haction] at hactionFinding
      | false =>
          have heq : finding = Finding.undeclaredInfeasibilityAction
              indexed.index indexed.value indexed.value.action := by
            simpa [haction] using hactionFinding
          subst finding
          refine ⟨hindexed, rfl, ?_⟩
          intro hdeclared
          have htrue := memB_complete hdeclared
          cases haction ▸ htrue

theorem exclusionFindings_sound
    (bundle : Bundle Fact Action) (indexed : Indexed (List Fact))
    (hindexed : indexed.value ∈ bundle.constraints.exclusionGroups)
    {finding : Finding Fact Action} :
    finding ∈ exclusionFindings bundle indexed →
      finding.DescribesViolation bundle := by
  intro hfinding
  rcases List.mem_map.1 hfinding with ⟨fact, hmissing, heq⟩
  rw [← heq]
  have hparts := missingValues_sound
    indexed.value bundle.declaredFacts hmissing
  exact ⟨hindexed, hparts.1, hparts.2⟩

theorem structuralFindings_sound
    (bundle : Bundle Fact Action) {finding : Finding Fact Action} :
    finding ∈ structuralFindings bundle →
      finding.DescribesViolation bundle := by
  intro hfinding
  change finding ∈
    (((enumerate bundle.rules).flatMap (ruleFindings bundle) ++
      (enumerate bundle.incompatibilities).flatMap
        (incompatibleEntryFindings bundle)) ++
      (enumerate bundle.infeasibilities).flatMap
        (infeasibleEntryFindings bundle)) ++
      (enumerate bundle.constraints.exclusionGroups).flatMap
        (exclusionFindings bundle) at hfinding
  cases List.mem_append.1 hfinding with
  | inr hexclusions =>
      rcases List.mem_flatMap.1 hexclusions with ⟨indexed, hindexed, hitem⟩
      exact exclusionFindings_sound bundle indexed
        (enumerate_value_mem bundle.constraints.exclusionGroups hindexed) hitem
  | inl hfirstThree =>
      cases List.mem_append.1 hfirstThree with
      | inr hinfeasibilities =>
          rcases List.mem_flatMap.1 hinfeasibilities with
            ⟨indexed, hindexed, hitem⟩
          exact infeasibleEntryFindings_sound bundle indexed
            (enumerate_value_mem bundle.infeasibilities hindexed) hitem
      | inl hfirstTwo =>
          cases List.mem_append.1 hfirstTwo with
          | inl hrules =>
              rcases List.mem_flatMap.1 hrules with ⟨indexed, hindexed, hitem⟩
              exact ruleFindings_sound bundle indexed
                (enumerate_value_mem bundle.rules hindexed) hitem
          | inr hincompatibilities =>
              rcases List.mem_flatMap.1 hincompatibilities with
                ⟨indexed, hindexed, hitem⟩
              exact incompatibleEntryFindings_sound bundle indexed
                (enumerate_value_mem bundle.incompatibilities hindexed) hitem

theorem contradictionFindings_sound
    (bundle : Bundle Fact Action) (facts : FactSet Fact)
    (hadmissible : bundle.Admissible facts) {finding : Finding Fact Action} :
    finding ∈ contradictionFindings bundle facts →
      finding.DescribesViolation bundle := by
  intro hfinding
  rcases List.mem_flatMap.1 hfinding with ⟨action, _haction, hitem⟩
  let derived := derivedVerdicts bundle.rules facts
  have hcases :
      finding ∈ (if memB (.Obligated action) derived &&
          memB (.Rejected action) derived then
        [Finding.contradictoryVerdicts facts action .obligatedRejected
          (supportingRules bundle.rules facts (.Obligated action))
          (supportingRules bundle.rules facts (.Rejected action))]
        else []) ∨
      finding ∈ (if memB (.Allowed action) derived &&
          memB (.Rejected action) derived then
        [Finding.contradictoryVerdicts facts action .allowedRejected
          (supportingRules bundle.rules facts (.Allowed action))
          (supportingRules bundle.rules facts (.Rejected action))]
        else []) := by
    simpa [contradictionFindings, derived] using List.mem_append.1 hitem
  cases hcases with
  | inl hobligatedFinding =>
      cases hobligated : memB (.Obligated action) derived <;>
        cases hrejected : memB (.Rejected action) derived
      all_goals try simp [hobligated, hrejected] at hobligatedFinding
      have heq : finding = Finding.contradictoryVerdicts facts action
          .obligatedRejected
          (supportingRules bundle.rules facts (.Obligated action))
          (supportingRules bundle.rules facts (.Rejected action)) := by
        simpa [hobligated, hrejected] using hobligatedFinding
      subst finding
      exact ⟨hadmissible,
        supportingRules_sound bundle facts (.Obligated action) hobligated,
        supportingRules_sound bundle facts (.Rejected action) hrejected⟩
  | inr hallowedFinding =>
      cases hallowed : memB (.Allowed action) derived <;>
        cases hrejected : memB (.Rejected action) derived
      all_goals try simp [hallowed, hrejected] at hallowedFinding
      have heq : finding = Finding.contradictoryVerdicts facts action
          .allowedRejected
          (supportingRules bundle.rules facts (.Allowed action))
          (supportingRules bundle.rules facts (.Rejected action)) := by
        simpa [hallowed, hrejected] using hallowedFinding
      subst finding
      exact ⟨hadmissible,
        supportingRules_sound bundle facts (.Allowed action) hallowed,
        supportingRules_sound bundle facts (.Rejected action) hrejected⟩

theorem incompatibilityFindings_sound
    (bundle : Bundle Fact Action) (facts : FactSet Fact)
    (hadmissible : bundle.Admissible facts) {finding : Finding Fact Action} :
    finding ∈ incompatibilityFindings bundle facts →
      finding.DescribesViolation bundle := by
  intro hfinding
  rcases List.mem_flatMap.1 hfinding with ⟨indexed, hindexed, hitem⟩
  let derived := derivedVerdicts bundle.rules facts
  cases hleft : memB (.Obligated indexed.value.left) derived <;>
    cases hright : memB (.Obligated indexed.value.right) derived
  all_goals try simp [incompatibilityFindings, derived, hleft, hright] at hitem
  have heq : finding = Finding.incompatibleObligations facts
      indexed.value.left indexed.value.right
      (supportingRules bundle.rules facts (.Obligated indexed.value.left))
      (supportingRules bundle.rules facts (.Obligated indexed.value.right))
      indexed.index indexed.value := by
    simpa [incompatibilityFindings, derived, hleft, hright] using hitem
  subst finding
  exact ⟨hadmissible,
    supportingRules_sound bundle facts (.Obligated indexed.value.left) hleft,
    supportingRules_sound bundle facts (.Obligated indexed.value.right) hright,
    enumerate_value_mem bundle.incompatibilities hindexed,
    Or.inl ⟨rfl, rfl⟩⟩

theorem infeasibilityFindings_sound
    (bundle : Bundle Fact Action) (facts : FactSet Fact)
    (hadmissible : bundle.Admissible facts) {finding : Finding Fact Action} :
    finding ∈ infeasibilityFindings bundle facts →
      finding.DescribesViolation bundle := by
  intro hfinding
  rcases List.mem_flatMap.1 hfinding with ⟨indexed, hindexed, hitem⟩
  let derived := derivedVerdicts bundle.rules facts
  cases hobligated : memB (.Obligated indexed.value.action) derived <;>
    cases hpremises : subsetB indexed.value.whenFacts facts
  all_goals try simp [infeasibilityFindings, derived, hobligated, hpremises] at hitem
  have heq : finding = Finding.infeasibleObligation facts indexed.value.action
      (supportingRules bundle.rules facts (.Obligated indexed.value.action))
      indexed.index indexed.value := by
    simpa [infeasibilityFindings, derived, hobligated, hpremises] using hitem
  subst finding
  exact ⟨hadmissible,
    supportingRules_sound bundle facts (.Obligated indexed.value.action) hobligated,
    enumerate_value_mem bundle.infeasibilities hindexed,
    rfl, subsetB_sound indexed.value.whenFacts facts hpremises⟩

theorem contradictionFindingsForStates_sound
    (bundle : Bundle Fact Action) (states : List (FactSet Fact))
    (hstates : ∀ facts, facts ∈ states → bundle.Admissible facts)
    {finding : Finding Fact Action} :
    finding ∈ contradictionFindingsForStates bundle states →
      finding.DescribesViolation bundle := by
  intro hfinding
  rcases List.mem_flatMap.1 hfinding with ⟨facts, hfacts, hitem⟩
  exact contradictionFindings_sound bundle facts (hstates facts hfacts) hitem

theorem incompatibilityFindingsForStates_sound
    (bundle : Bundle Fact Action) (states : List (FactSet Fact))
    (hstates : ∀ facts, facts ∈ states → bundle.Admissible facts)
    {finding : Finding Fact Action} :
    finding ∈ incompatibilityFindingsForStates bundle states →
      finding.DescribesViolation bundle := by
  intro hfinding
  rcases List.mem_flatMap.1 hfinding with ⟨facts, hfacts, hitem⟩
  exact incompatibilityFindings_sound bundle facts (hstates facts hfacts) hitem

theorem infeasibilityFindingsForStates_sound
    (bundle : Bundle Fact Action) (states : List (FactSet Fact))
    (hstates : ∀ facts, facts ∈ states → bundle.Admissible facts)
    {finding : Finding Fact Action} :
    finding ∈ infeasibilityFindingsForStates bundle states →
      finding.DescribesViolation bundle := by
  intro hfinding
  rcases List.mem_flatMap.1 hfinding with ⟨facts, hfacts, hitem⟩
  exact infeasibilityFindings_sound bundle facts (hstates facts hfacts) hitem

theorem safetyFindings_sound
    (bundle : Bundle Fact Action) {finding : Finding Fact Action} :
    finding ∈ safetyFindings bundle (admissibleStates bundle) →
      finding.DescribesViolation bundle := by
  intro hfinding
  let states := admissibleStates bundle
  have hstate : ∀ facts, facts ∈ states → bundle.Admissible facts :=
    fun facts hchecked => checked_state_admissible bundle hchecked
  change finding ∈
    (contradictionFindingsForStates bundle states ++
      incompatibilityFindingsForStates bundle states) ++
      infeasibilityFindingsForStates bundle states at hfinding
  cases List.mem_append.1 hfinding with
  | inr hinfeasible =>
      exact infeasibilityFindingsForStates_sound bundle states hstate hinfeasible
  | inl hfirstTwo =>
      cases List.mem_append.1 hfirstTwo with
      | inl hcontradiction =>
          exact contradictionFindingsForStates_sound bundle states hstate hcontradiction
      | inr hincompatible =>
          exact incompatibilityFindingsForStates_sound bundle states hstate hincompatible

/-! Report-level evidence guarantees. -/

theorem wellFormedB_false_describes_failure (bundle : Bundle Fact Action) :
    wellFormedB bundle = false → ¬ WellFormed bundle := by
  intro hfalse hwell
  have htrue := wellFormedB_complete bundle hwell
  cases hfalse ▸ htrue

theorem noContradictionSweep_false_describes_failure
    (bundle : Bundle Fact Action) :
    (admissibleStates bundle).all (fun facts =>
      noContradictionB bundle.declaredActions
        (derivedVerdicts bundle.rules facts)) = false →
      ¬ ∀ facts, bundle.Admissible facts → NoContradictionAt bundle facts := by
  intro hfalse hsafety
  have htrue : (admissibleStates bundle).all (fun facts =>
      noContradictionB bundle.declaredActions
        (derivedVerdicts bundle.rules facts)) = true := by
    apply all_complete (admissibleStates bundle)
    intro facts hchecked
    exact noContradictionB_complete bundle facts
      (hsafety facts (checked_state_admissible bundle hchecked))
  cases hfalse ▸ htrue

theorem noIncompatibleSweep_false_describes_failure
    (bundle : Bundle Fact Action) :
    (admissibleStates bundle).all (fun facts =>
      noIncompatibleObligationsB bundle
        (derivedVerdicts bundle.rules facts)) = false →
      ¬ ∀ facts, bundle.Admissible facts →
        NoIncompatibleObligationsAt bundle facts := by
  intro hfalse hsafety
  have htrue : (admissibleStates bundle).all (fun facts =>
      noIncompatibleObligationsB bundle
        (derivedVerdicts bundle.rules facts)) = true := by
    apply all_complete (admissibleStates bundle)
    intro facts hchecked
    exact noIncompatibleObligationsB_complete bundle facts
      (hsafety facts (checked_state_admissible bundle hchecked))
  cases hfalse ▸ htrue

theorem oughtImpliesCanSweep_false_describes_failure
    (bundle : Bundle Fact Action) :
    (admissibleStates bundle).all (fun facts =>
      oughtImpliesCanB bundle facts
        (derivedVerdicts bundle.rules facts)) = false →
      ¬ ∀ facts, bundle.Admissible facts → OughtImpliesCanAt bundle facts := by
  intro hfalse hsafety
  have htrue : (admissibleStates bundle).all (fun facts =>
      oughtImpliesCanB bundle facts
        (derivedVerdicts bundle.rules facts)) = true := by
    apply all_complete (admissibleStates bundle)
    intro facts hchecked
    exact oughtImpliesCanB_complete bundle facts
      (hsafety facts (checked_state_admissible bundle hchecked))
  cases hfalse ▸ htrue

theorem ensuredStructuralFindings_sound
    (bundle : Bundle Fact Action) {finding : Finding Fact Action} :
    finding ∈ ensureFindings .wellFormed (wellFormedB bundle)
      (structuralFindings bundle) →
      finding.DescribesViolation bundle := by
  intro hfinding
  cases hpassed : wellFormedB bundle with
  | true =>
      apply structuralFindings_sound bundle
      simpa [ensureFindings, hpassed] using hfinding
  | false =>
      cases hdetails : structuralFindings bundle with
      | nil =>
          have heq : finding = Finding.checkFailure .wellFormed := by
            simpa [ensureFindings, hpassed, hdetails] using hfinding
          subst finding
          exact wellFormedB_false_describes_failure bundle hpassed
      | cons head tail =>
          apply structuralFindings_sound bundle
          simpa [ensureFindings, hpassed, hdetails] using hfinding

theorem ensuredContradictionFindings_sound
    (bundle : Bundle Fact Action) {finding : Finding Fact Action} :
    finding ∈ ensureFindings .noContradiction
      ((admissibleStates bundle).all (fun facts =>
        noContradictionB bundle.declaredActions
          (derivedVerdicts bundle.rules facts)))
      (contradictionFindingsForStates bundle (admissibleStates bundle)) →
      finding.DescribesViolation bundle := by
  intro hfinding
  let passed := (admissibleStates bundle).all (fun facts =>
    noContradictionB bundle.declaredActions
      (derivedVerdicts bundle.rules facts))
  let details := contradictionFindingsForStates bundle (admissibleStates bundle)
  change finding ∈ ensureFindings .noContradiction passed details at hfinding
  cases hpassed : passed with
  | true =>
      apply contradictionFindingsForStates_sound bundle (admissibleStates bundle)
        (fun facts hchecked => checked_state_admissible bundle hchecked)
      simpa [ensureFindings, hpassed] using hfinding
  | false =>
      cases hdetails : details with
      | nil =>
          have heq : finding = Finding.checkFailure .noContradiction := by
            simpa [ensureFindings, hpassed, hdetails] using hfinding
          subst finding
          apply noContradictionSweep_false_describes_failure bundle
          simpa only [passed] using hpassed
      | cons head tail =>
          apply contradictionFindingsForStates_sound bundle (admissibleStates bundle)
            (fun facts hchecked => checked_state_admissible bundle hchecked)
          have hdetail : finding ∈ details := by
            rw [hdetails]
            simpa [ensureFindings, hpassed, hdetails] using hfinding
          exact hdetail

theorem ensuredIncompatibilityFindings_sound
    (bundle : Bundle Fact Action) {finding : Finding Fact Action} :
    finding ∈ ensureFindings .noIncompatibleObligations
      ((admissibleStates bundle).all (fun facts =>
        noIncompatibleObligationsB bundle
          (derivedVerdicts bundle.rules facts)))
      (incompatibilityFindingsForStates bundle (admissibleStates bundle)) →
      finding.DescribesViolation bundle := by
  intro hfinding
  let passed := (admissibleStates bundle).all (fun facts =>
    noIncompatibleObligationsB bundle (derivedVerdicts bundle.rules facts))
  let details := incompatibilityFindingsForStates bundle (admissibleStates bundle)
  change finding ∈ ensureFindings .noIncompatibleObligations passed details at hfinding
  cases hpassed : passed with
  | true =>
      apply incompatibilityFindingsForStates_sound bundle (admissibleStates bundle)
        (fun facts hchecked => checked_state_admissible bundle hchecked)
      simpa [ensureFindings, hpassed] using hfinding
  | false =>
      cases hdetails : details with
      | nil =>
          have heq : finding = Finding.checkFailure .noIncompatibleObligations := by
            simpa [ensureFindings, hpassed, hdetails] using hfinding
          subst finding
          apply noIncompatibleSweep_false_describes_failure bundle
          simpa only [passed] using hpassed
      | cons head tail =>
          apply incompatibilityFindingsForStates_sound bundle (admissibleStates bundle)
            (fun facts hchecked => checked_state_admissible bundle hchecked)
          have hdetail : finding ∈ details := by
            rw [hdetails]
            simpa [ensureFindings, hpassed, hdetails] using hfinding
          exact hdetail

theorem ensuredInfeasibilityFindings_sound
    (bundle : Bundle Fact Action) {finding : Finding Fact Action} :
    finding ∈ ensureFindings .oughtImpliesCan
      ((admissibleStates bundle).all (fun facts =>
        oughtImpliesCanB bundle facts (derivedVerdicts bundle.rules facts)))
      (infeasibilityFindingsForStates bundle (admissibleStates bundle)) →
      finding.DescribesViolation bundle := by
  intro hfinding
  let passed := (admissibleStates bundle).all (fun facts =>
    oughtImpliesCanB bundle facts (derivedVerdicts bundle.rules facts))
  let details := infeasibilityFindingsForStates bundle (admissibleStates bundle)
  change finding ∈ ensureFindings .oughtImpliesCan passed details at hfinding
  cases hpassed : passed with
  | true =>
      apply infeasibilityFindingsForStates_sound bundle (admissibleStates bundle)
        (fun facts hchecked => checked_state_admissible bundle hchecked)
      simpa [ensureFindings, hpassed] using hfinding
  | false =>
      cases hdetails : details with
      | nil =>
          have heq : finding = Finding.checkFailure .oughtImpliesCan := by
            simpa [ensureFindings, hpassed, hdetails] using hfinding
          subst finding
          apply oughtImpliesCanSweep_false_describes_failure bundle
          simpa only [passed] using hpassed
      | cons head tail =>
          apply infeasibilityFindingsForStates_sound bundle (admissibleStates bundle)
            (fun facts hchecked => checked_state_admissible bundle hchecked)
          have hdetail : finding ∈ details := by
            rw [hdetails]
            simpa [ensureFindings, hpassed, hdetails] using hfinding
          exact hdetail

/-- Every finding retained in the public report describes a real violation. -/
theorem finding_sound
    (bundle : Bundle Fact Action) {finding : Finding Fact Action} :
    finding ∈ (verify bundle).findings →
      finding.DescribesViolation bundle := by
  intro hfinding
  let states := admissibleStates bundle
  let wellFormed := wellFormedB bundle
  let noContradiction := states.all (fun facts =>
    noContradictionB bundle.declaredActions (derivedVerdicts bundle.rules facts))
  let noIncompatible := states.all (fun facts =>
    noIncompatibleObligationsB bundle (derivedVerdicts bundle.rules facts))
  let oughtCan := states.all (fun facts =>
    oughtImpliesCanB bundle facts (derivedVerdicts bundle.rules facts))
  let structural := ensureFindings .wellFormed wellFormed
    (structuralFindings bundle)
  let contradictions := ensureFindings .noContradiction noContradiction
    (contradictionFindingsForStates bundle states)
  let incompatibilities := ensureFindings .noIncompatibleObligations noIncompatible
    (incompatibilityFindingsForStates bundle states)
  let infeasibilities := ensureFindings .oughtImpliesCan oughtCan
    (infeasibilityFindingsForStates bundle states)
  let allFindings := ((structural ++ contradictions) ++ incompatibilities) ++
    infeasibilities
  change finding ∈ allFindings.take findingLimit at hfinding
  have hfull : finding ∈ allFindings :=
    List.take_subset findingLimit allFindings hfinding
  change finding ∈
    ((structural ++ contradictions) ++ incompatibilities) ++ infeasibilities at hfull
  cases List.mem_append.1 hfull with
  | inr hinfeasible =>
      exact ensuredInfeasibilityFindings_sound bundle hinfeasible
  | inl hfirstThree =>
      cases List.mem_append.1 hfirstThree with
      | inr hincompatible =>
          exact ensuredIncompatibilityFindings_sound bundle hincompatible
      | inl hfirstTwo =>
          cases List.mem_append.1 hfirstTwo with
          | inl hstructural =>
              exact ensuredStructuralFindings_sound bundle hstructural
          | inr hcontradiction =>
              exact ensuredContradictionFindings_sound bundle hcontradiction

theorem and4_eq_false_cases {a b c d : Bool} :
    (a && b && c && d) = false →
      a = false ∨ b = false ∨ c = false ∨ d = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp

omit [DecidableEq Fact] [DecidableEq Action] in
theorem ensureFindings_exists_of_failed
    (check : Check) {passed : Bool} (hfailed : passed = false)
    (details : List (Finding Fact Action)) :
    ∃ finding, finding ∈ ensureFindings check passed details := by
  subst passed
  cases details with
  | nil => exact ⟨.checkFailure check, by simp [ensureFindings]⟩
  | cons head tail => exact ⟨head, by simp [ensureFindings]⟩

theorem take_nonempty_of_mem {α : Type _} {limit : Nat}
    (hlimit : limit ≠ 0) {value : α} {values : List α}
    (hmem : value ∈ values) : values.take limit ≠ [] := by
  intro hempty
  cases List.take_eq_nil_iff.1 hempty with
  | inl hzero => exact hlimit hzero
  | inr hvalues =>
      rw [hvalues] at hmem
      cases hmem

/-- A failed public report always retains at least one structured finding. -/
theorem failed_has_finding (bundle : Bundle Fact Action) :
    (verify bundle).passed = false → (verify bundle).findings ≠ [] := by
  intro hfailed
  let states := admissibleStates bundle
  let wellFormed := wellFormedB bundle
  let noContradiction := states.all (fun facts =>
    noContradictionB bundle.declaredActions (derivedVerdicts bundle.rules facts))
  let noIncompatible := states.all (fun facts =>
    noIncompatibleObligationsB bundle (derivedVerdicts bundle.rules facts))
  let oughtCan := states.all (fun facts =>
    oughtImpliesCanB bundle facts (derivedVerdicts bundle.rules facts))
  let structural := ensureFindings .wellFormed wellFormed
    (structuralFindings bundle)
  let contradictions := ensureFindings .noContradiction noContradiction
    (contradictionFindingsForStates bundle states)
  let incompatibilities := ensureFindings .noIncompatibleObligations noIncompatible
    (incompatibilityFindingsForStates bundle states)
  let infeasibilities := ensureFindings .oughtImpliesCan oughtCan
    (infeasibilityFindingsForStates bundle states)
  let allFindings := ((structural ++ contradictions) ++ incompatibilities) ++
    infeasibilities
  change (wellFormed && noContradiction && noIncompatible && oughtCan) = false
    at hfailed
  change allFindings.take findingLimit ≠ []
  have hcases := and4_eq_false_cases hfailed
  have hexists : ∃ finding, finding ∈ allFindings := by
    rcases hcases with hwell | hcontradiction | hincompatible | hinfeasible
    · rcases ensureFindings_exists_of_failed .wellFormed hwell
          (structuralFindings bundle) with ⟨finding, hmem⟩
      refine ⟨finding, List.mem_append.2 (Or.inl ?_)⟩
      exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl hmem)))
    · rcases ensureFindings_exists_of_failed .noContradiction hcontradiction
          (contradictionFindingsForStates bundle states) with ⟨finding, hmem⟩
      refine ⟨finding, List.mem_append.2 (Or.inl ?_)⟩
      exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr hmem)))
    · rcases ensureFindings_exists_of_failed .noIncompatibleObligations hincompatible
          (incompatibilityFindingsForStates bundle states) with ⟨finding, hmem⟩
      refine ⟨finding, List.mem_append.2 (Or.inl ?_)⟩
      exact List.mem_append.2 (Or.inr hmem)
    · rcases ensureFindings_exists_of_failed .oughtImpliesCan hinfeasible
          (infeasibilityFindingsForStates bundle states) with ⟨finding, hmem⟩
      exact ⟨finding, List.mem_append.2 (Or.inr hmem)⟩
  rcases hexists with ⟨finding, hmem⟩
  exact take_nonempty_of_mem (by decide) hmem

omit [DecidableEq Fact] [DecidableEq Action] in
theorem rulesSupport_derive
    (bundle : Bundle Fact Action) (facts : FactSet Fact)
    (verdict : Verdict Action) (rules : List (Rule Fact Action)) :
    RulesSupport bundle facts verdict rules → Derive bundle.rules facts verdict := by
  intro hsupport
  cases rules with
  | nil => exact False.elim (hsupport.1 rfl)
  | cons rule rest =>
      have hrule := hsupport.2 rule (by simp)
      exact ⟨rule, hrule.1, hrule.2.1, hrule.2.2.1, hrule.2.2.2⟩

/-- A bundle satisfying the contract cannot have any sound finding. -/
theorem contract_excludes_finding
    (bundle : Bundle Fact Action) (hcontract : ContractHolds bundle)
    (finding : Finding Fact Action) :
    ¬ finding.DescribesViolation bundle := by
  intro hviolation
  cases finding with
  | checkFailure check =>
      cases check with
      | wellFormed => exact hviolation hcontract.wellFormed
      | noContradiction =>
          exact hviolation (fun facts hadmissible =>
            (hcontract.safe facts hadmissible).noContradiction)
      | noIncompatibleObligations =>
          exact hviolation (fun facts hadmissible =>
            (hcontract.safe facts hadmissible).noIncompatibleObligations)
      | oughtImpliesCan =>
          exact hviolation (fun facts hadmissible =>
            (hcontract.safe facts hadmissible).oughtImpliesCan)
  | undeclaredRuleFact _ rule fact =>
      exact hviolation.2.2 ((hcontract.wellFormed.rules rule hviolation.1).1
        hviolation.2.1)
  | undeclaredRuleAction _ rule action =>
      have hdeclared := (hcontract.wellFormed.rules rule hviolation.1).2
      exact hviolation.2.2 (by simpa [hviolation.2.1] using hdeclared)
  | undeclaredIncompatibilityAction _ entry action =>
      have hdeclared := hcontract.wellFormed.incompatibilities entry hviolation.1
      cases hviolation.2.1 with
      | inl hleft => exact hviolation.2.2 (by simpa [hleft] using hdeclared.1)
      | inr hright => exact hviolation.2.2 (by simpa [hright] using hdeclared.2)
  | undeclaredInfeasibilityFact _ entry fact =>
      exact hviolation.2.2
        ((hcontract.wellFormed.infeasibilities entry hviolation.1).2
          hviolation.2.1)
  | undeclaredInfeasibilityAction _ entry action =>
      have hdeclared := (hcontract.wellFormed.infeasibilities entry hviolation.1).1
      exact hviolation.2.2 (by simpa [hviolation.2.1] using hdeclared)
  | undeclaredExclusionFact _ group fact =>
      exact hviolation.2.2
        (hcontract.wellFormed.exclusions group hviolation.1 hviolation.2.1)
  | contradictoryVerdicts facts action kind positiveRules rejectedRules =>
      have hsafety := hcontract.safe facts hviolation.1
      have hrejected := rulesSupport_derive bundle facts (.Rejected action)
        rejectedRules hviolation.2.2
      cases kind with
      | obligatedRejected =>
          have hpositive := rulesSupport_derive bundle facts (.Obligated action)
            positiveRules hviolation.2.1
          exact (hsafety.noContradiction action).1 ⟨hpositive, hrejected⟩
      | allowedRejected =>
          have hpositive := rulesSupport_derive bundle facts (.Allowed action)
            positiveRules hviolation.2.1
          exact (hsafety.noContradiction action).2 ⟨hpositive, hrejected⟩
  | incompatibleObligations facts left right leftRules rightRules _ entry =>
      have hsafety := hcontract.safe facts hviolation.1
      apply hsafety.noIncompatibleObligations
      exact ⟨left, right,
        rulesSupport_derive bundle facts (.Obligated left) leftRules
          hviolation.2.1,
        rulesSupport_derive bundle facts (.Obligated right) rightRules
          hviolation.2.2.1,
        ⟨entry, hviolation.2.2.2.1, hviolation.2.2.2.2⟩⟩
  | infeasibleObligation facts action rules _ entry =>
      have hsafety := hcontract.safe facts hviolation.1
      have hobligated := rulesSupport_derive bundle facts (.Obligated action)
        rules hviolation.2.1
      apply hsafety.oughtImpliesCan action hobligated
      exact ⟨entry, hviolation.2.2.1, hviolation.2.2.2.1,
        hviolation.2.2.2.2⟩

/-- `passed` and an empty retained finding list cannot drift apart. -/
theorem passed_iff_findings_empty (bundle : Bundle Fact Action) :
    (verify bundle).passed = true ↔ (verify bundle).findings = [] := by
  constructor
  · intro hpassed
    have hcontract := verify_sound bundle hpassed
    cases hfindings : (verify bundle).findings with
    | nil => rfl
    | cons finding rest =>
        have hmem : finding ∈ (verify bundle).findings := by
          simp [hfindings]
        exact False.elim
          (contract_excludes_finding bundle hcontract finding
            (finding_sound bundle hmem))
  · intro hempty
    cases hpassed : (verify bundle).passed with
    | true => rfl
    | false => exact False.elim ((failed_has_finding bundle hpassed) hempty)

end MatCli.Verification.Soundness

