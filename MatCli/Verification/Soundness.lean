/-
  MatCli.Verification.Soundness

  Kernel-checked reflection from the executable verifier to the unified
  contract. `verify_iff_contract` proves that a report passes exactly when the
  contract holds, with no model-agreement or coverage hypotheses.
-/
import MatCli.Verification.Checker

namespace MatCli.Verification.Soundness

open MatCli.Types
open MatCli.Derivation
open MatCli.Verification

universe u v
variable {Fact : Type u} {Action : Type v}
  [DecidableEq Fact] [DecidableEq Action]

/-! Bool and list reflection helpers. -/

theorem bool_and_eq_true {left right : Bool} :
    (left && right) = true → left = true ∧ right = true := by
  cases left <;> cases right <;> simp

theorem and4_eq_true {a b c d : Bool} :
    (a && b && c && d) = true →
      a = true ∧ b = true ∧ c = true ∧ d = true := by
  intro h
  have habc_d := bool_and_eq_true h
  have hab_c := bool_and_eq_true habc_d.1
  have ha_b := bool_and_eq_true hab_c.1
  exact ⟨ha_b.1, ha_b.2, hab_c.2, habc_d.2⟩

theorem any_eq_true_exists {α : Type _} (values : List α) (predicate : α → Bool) :
    values.any predicate = true →
      ∃ value, value ∈ values ∧ predicate value = true := by
  intro h
  induction values with
  | nil => simp at h
  | cons head tail ih =>
      have h' : (predicate head || tail.any predicate) = true := by
        simpa [List.any] using h
      cases hp : predicate head <;> cases ht : tail.any predicate <;>
        simp [hp, ht] at h' ⊢
      rcases ih ht with ⟨value, hmem, hpValue⟩
      exact ⟨value, by simp [hmem], hpValue⟩

theorem any_complete {α : Type _} (values : List α) (predicate : α → Bool) :
    (∃ value, value ∈ values ∧ predicate value = true) →
      values.any predicate = true := by
  rintro ⟨value, hmem, hp⟩
  induction values with
  | nil => cases hmem
  | cons head tail ih =>
      have hcases : value = head ∨ value ∈ tail := by
        simpa [List.mem_cons] using hmem
      cases hcases with
      | inl heq =>
          subst value
          simp [List.any, hp]
      | inr htail =>
          have htailAny := ih htail
          cases hhead : predicate head <;> simp [List.any, hhead, htailAny]

theorem all_eq_true_of_mem {α : Type _} (values : List α) (predicate : α → Bool) :
    values.all predicate = true → ∀ {value}, value ∈ values → predicate value = true := by
  intro hall value hmem
  induction values with
  | nil => cases hmem
  | cons head tail ih =>
      have hparts : predicate head = true ∧ tail.all predicate = true :=
        bool_and_eq_true (by simpa [List.all] using hall)
      have hcases : value = head ∨ value ∈ tail := by
        simpa [List.mem_cons] using hmem
      cases hcases with
      | inl heq => simpa [heq] using hparts.1
      | inr htail => exact ih hparts.2 htail

theorem all_complete {α : Type _} (values : List α) (predicate : α → Bool) :
    (∀ value, value ∈ values → predicate value = true) →
      values.all predicate = true := by
  intro h
  induction values with
  | nil => rfl
  | cons head tail ih =>
      have hhead : predicate head = true := h head (by simp)
      have htail : tail.all predicate = true :=
        ih (fun value hmem => h value (by simp [hmem]))
      simp [List.all, hhead, htail]

theorem memB_sound {α : Type _} [DecidableEq α] {value : α} {values : List α} :
    memB value values = true → value ∈ values := by
  intro h
  rcases any_eq_true_exists values (fun candidate => decide (candidate = value))
      (by simpa [memB] using h) with ⟨candidate, hmem, heqB⟩
  have heq : candidate = value := by
    simpa [decide_eq_true_iff] using heqB
  simpa [heq] using hmem

theorem memB_complete {α : Type _} [DecidableEq α] {value : α} {values : List α} :
    value ∈ values → memB value values = true := by
  intro hmem
  apply any_complete values (fun candidate => decide (candidate = value))
  exact ⟨value, hmem, by simp⟩

theorem memB_eq_decide_mem {α : Type _} [DecidableEq α]
    (value : α) (values : List α) :
    memB value values = decide (value ∈ values) := by
  apply Bool.eq_iff_iff.2
  exact ⟨fun h => decide_eq_true_iff.2 (memB_sound h),
    fun h => memB_complete (decide_eq_true_iff.1 h)⟩

theorem subsetB_sound (left right : List Fact) :
    subsetB left right = true → List.Subset left right := by
  intro h value hmem
  have hvalue := all_eq_true_of_mem left (fun item => memB item right) h hmem
  exact memB_sound hvalue

theorem subsetB_complete (left right : List Fact) :
    List.Subset left right → subsetB left right = true := by
  intro hsubset
  apply all_complete left
  intro value hmem
  exact memB_complete (hsubset hmem)

theorem subsetB_false_of_notSubset (left right : List Fact) :
    ¬ List.Subset left right → subsetB left right = false := by
  intro hnot
  cases hvalue : subsetB left right with
  | false => rfl
  | true => exact False.elim (hnot (subsetB_sound left right hvalue))

/-! Executable derivation is extensionally equal to the Prop semantics. -/

omit [DecidableEq Action] in
theorem firesB_sound (rule : Rule Fact Action) (facts : FactSet Fact) :
    firesB rule facts = true → Fires rule facts := by
  intro h
  exact subsetB_sound rule.premises facts h

omit [DecidableEq Action] in
theorem firesB_complete (rule : Rule Fact Action) (facts : FactSet Fact) :
    Fires rule facts → firesB rule facts = true := by
  intro h
  exact subsetB_complete rule.premises facts h

theorem sameActionB_sound (left right : Verdict Action) :
    sameActionB left right = true → Verdict.action left = Verdict.action right := by
  simp [sameActionB, decide_eq_true_iff]

theorem sameActionB_complete (left right : Verdict Action) :
    Verdict.action left = Verdict.action right → sameActionB left right = true := by
  intro h
  simp [sameActionB, h]

theorem conflictingB_sound (left right : Verdict Action) :
    conflictingB left right = true → Verdict.conflicting left right := by
  intro h
  cases left <;> cases right <;>
    simp [conflictingB, Verdict.conflicting, decide_eq_true_iff] at h ⊢
  all_goals simpa using h

theorem conflictingB_complete (left right : Verdict Action) :
    Verdict.conflicting left right → conflictingB left right = true := by
  intro h
  cases left <;> cases right <;>
    simp [conflictingB, Verdict.conflicting] at h ⊢
  all_goals simp [h]

theorem strictSubsetB_sound (left right : List Fact) :
    strictSubsetB left right = true →
      List.Subset left right ∧ ¬ List.Subset right left := by
  intro h
  have hparts :
      subsetB left right = true ∧ subsetB right left = false := by
    cases hleft : subsetB left right <;>
      cases hright : subsetB right left <;>
      simp [strictSubsetB, hleft, hright] at h ⊢
  have hleft := subsetB_sound left right hparts.1
  refine ⟨hleft, ?_⟩
  intro hright
  have hrightTrue := subsetB_complete right left hright
  cases hparts.2 ▸ hrightTrue

theorem strictSubsetB_complete (left right : List Fact) :
    (List.Subset left right ∧ ¬ List.Subset right left) →
      strictSubsetB left right = true := by
  rintro ⟨hleft, hright⟩
  have hleftB := subsetB_complete left right hleft
  have hrightB := subsetB_false_of_notSubset right left hright
  simp [strictSubsetB, hleftB, hrightB]

theorem shadowedB_sound (rules : List (Rule Fact Action))
    (facts : FactSet Fact) (rule : Rule Fact Action) :
    rule ∈ rules → shadowedB rules facts rule = true → Shadowed rules facts rule := by
  intro hrule hshadowed
  cases hfireB : firesB rule facts with
  | false => simp [shadowedB, hfireB] at hshadowed
  | true =>
      have hfire : Fires rule facts := firesB_sound rule facts hfireB
      have hexists :
          ∃ stronger, stronger ∈ rules ∧
            (((firesB stronger facts = true ∧
              sameActionB rule.out stronger.out = true) ∧
              strictSubsetB rule.premises stronger.premises = true) ∧
              conflictingB rule.out stronger.out = true) := by
        simpa [shadowedB, hfireB] using hshadowed
      rcases hexists with ⟨stronger, hstronger, hchecks⟩
      have hstrongerFire := firesB_sound stronger facts hchecks.1.1.1
      have hsame := sameActionB_sound rule.out stronger.out hchecks.1.1.2
      have hmoreRaw := strictSubsetB_sound
        rule.premises stronger.premises hchecks.1.2
      have hmore : MoreSpecific rule stronger := hmoreRaw
      have hconflict := conflictingB_sound rule.out stronger.out hchecks.2
      exact ⟨hrule, hfire,
        ⟨stronger, hstronger, hstrongerFire, hsame, hmore, hconflict⟩⟩

theorem shadowedB_complete (rules : List (Rule Fact Action))
    (facts : FactSet Fact) (rule : Rule Fact Action) :
    Shadowed rules facts rule → shadowedB rules facts rule = true := by
  rintro ⟨_hrule, hfire, stronger, hstronger, hstrongerFire,
    hsame, hmore, hconflict⟩
  have hfireB := firesB_complete rule facts hfire
  have hstrongerFireB := firesB_complete stronger facts hstrongerFire
  have hsameB := sameActionB_complete rule.out stronger.out hsame
  have hmoreB := strictSubsetB_complete rule.premises stronger.premises hmore
  have hconflictB := conflictingB_complete rule.out stronger.out hconflict
  let predicate : Rule Fact Action → Bool := fun candidate =>
    firesB candidate facts &&
    sameActionB rule.out candidate.out &&
    strictSubsetB rule.premises candidate.premises &&
    conflictingB rule.out candidate.out
  have hp : predicate stronger = true := by
    simp [predicate, hstrongerFireB, hsameB, hmoreB, hconflictB]
  have hany : rules.any predicate = true :=
    any_complete rules predicate ⟨stronger, hstronger, hp⟩
  simp [shadowedB, hfireB, predicate, hany]

theorem shadowedB_false_of_notShadowed (rules : List (Rule Fact Action))
    (facts : FactSet Fact) (rule : Rule Fact Action) :
    rule ∈ rules → ¬ Shadowed rules facts rule →
      shadowedB rules facts rule = false := by
  intro hrule hnot
  cases hvalue : shadowedB rules facts rule with
  | false => rfl
  | true => exact False.elim (hnot (shadowedB_sound rules facts rule hrule hvalue))

theorem notShadowed_of_shadowedB_false (rules : List (Rule Fact Action))
    (facts : FactSet Fact) (rule : Rule Fact Action) :
    shadowedB rules facts rule = false → ¬ Shadowed rules facts rule := by
  intro hfalse hshadowed
  have htrue := shadowedB_complete rules facts rule hshadowed
  cases hfalse ▸ htrue

theorem derived_mem_sound (rules : List (Rule Fact Action))
    (facts : FactSet Fact) (verdict : Verdict Action) :
    verdict ∈ derivedVerdicts rules facts → Derive rules facts verdict := by
  intro hmem
  have hmapped : verdict ∈
      (rules.filter (fun rule =>
        firesB rule facts && !(shadowedB rules facts rule))).map
        (fun rule => rule.out) := by
    simpa [derivedVerdicts] using hmem
  rcases List.mem_map.1 hmapped with ⟨rule, hfiltered, rfl⟩
  have hparts : rule ∈ rules ∧
      (firesB rule facts && !(shadowedB rules facts rule)) = true := by
    simpa [List.mem_filter] using hfiltered
  have hchecks := bool_and_eq_true hparts.2
  have hshadowedFalse : shadowedB rules facts rule = false := by
    cases hvalue : shadowedB rules facts rule <;>
      simp [hvalue] at hchecks ⊢
  exact ⟨rule, hparts.1, firesB_sound rule facts hchecks.1,
    notShadowed_of_shadowedB_false rules facts rule hshadowedFalse, rfl⟩

theorem derived_mem_complete (rules : List (Rule Fact Action))
    (facts : FactSet Fact) (verdict : Verdict Action) :
    Derive rules facts verdict → verdict ∈ derivedVerdicts rules facts := by
  rintro ⟨rule, hrule, hfire, hnotShadowed, hout⟩
  have hfireB := firesB_complete rule facts hfire
  have hshadowedB := shadowedB_false_of_notShadowed
    rules facts rule hrule hnotShadowed
  have hpredicate :
      (firesB rule facts && !(shadowedB rules facts rule)) = true := by
    simp [hfireB, hshadowedB]
  have hfiltered : rule ∈ rules.filter (fun candidate =>
      firesB candidate facts && !(shadowedB rules facts candidate)) := by
    simp [List.mem_filter, hrule, hpredicate]
  have hmapped : verdict ∈
      (rules.filter (fun candidate =>
        firesB candidate facts && !(shadowedB rules facts candidate))).map
        (fun candidate => candidate.out) := by
    apply List.mem_map.2
    exact ⟨rule, hfiltered, by simpa using hout⟩
  simpa [derivedVerdicts] using hmapped

/-! The finite state enumeration covers every declared fact set up to set equality. -/

def SameFacts (left right : FactSet Fact) : Prop :=
  ∀ fact, fact ∈ left ↔ fact ∈ right

theorem filter_mem_allSubsets {α : Type _}
    (values : List α) (predicate : α → Bool) :
    values.filter predicate ∈ allSubsets values := by
  induction values with
  | nil => simp [allSubsets]
  | cons head tail ih =>
      cases hhead : predicate head <;>
        simp [allSubsets, hhead, ih]

theorem allSubsets_sound {α : Type _} (values state : List α) :
    state ∈ allSubsets values → List.Subset state values := by
  intro hstate
  induction values generalizing state with
  | nil =>
      have : state = [] := by simpa [allSubsets] using hstate
      subst state
      intro value hmem
      cases hmem
  | cons head tail ih =>
      change state ∈
        allSubsets tail ++ (allSubsets tail).map (head :: ·) at hstate
      cases List.mem_append.1 hstate with
      | inl htail =>
          intro value hmem
          exact List.mem_cons_of_mem head (ih state htail hmem)
      | inr hwithHead =>
          rcases List.mem_map.1 hwithHead with ⟨subset, hsubset, rfl⟩
          intro value hmem
          have hcases : value = head ∨ value ∈ subset := by
            simpa [List.mem_cons] using hmem
          cases hcases with
          | inl heq => simp [heq]
          | inr htail => exact List.mem_cons_of_mem head (ih subset hsubset htail)

def canonicalFacts (bundle : Bundle Fact Action) (facts : FactSet Fact) : FactSet Fact :=
  bundle.declaredFacts.filter (fun fact => memB fact facts)

omit [DecidableEq Action] in
theorem canonicalFacts_same
    (bundle : Bundle Fact Action) (facts : FactSet Fact)
    (hsubset : List.Subset facts bundle.declaredFacts) :
    SameFacts facts (canonicalFacts bundle facts) := by
  intro fact
  constructor
  · intro hfact
    apply List.mem_filter.2
    exact ⟨hsubset hfact, memB_complete hfact⟩
  · intro hfact
    exact memB_sound (List.mem_filter.1 hfact).2

omit [DecidableEq Fact] in
theorem subset_right_iff_of_sameFacts
    {left right : FactSet Fact} (hsame : SameFacts left right)
    (premises : FactSet Fact) :
    List.Subset premises left ↔ List.Subset premises right := by
  constructor
  · intro hsubset fact hfact
    exact (hsame fact).1 (hsubset hfact)
  · intro hsubset fact hfact
    exact (hsame fact).2 (hsubset hfact)

theorem respectsGroup_iff_of_sameFacts
    {left right : FactSet Fact} (hsame : SameFacts left right)
    (group : List Fact) :
    FactConstraints.respectsGroup group left ↔
      FactConstraints.respectsGroup group right := by
  have hpredicates :
      (fun fact => decide (fact ∈ left)) =
      (fun fact => decide (fact ∈ right)) := by
    funext fact
    apply Bool.eq_iff_iff.2
    simpa [decide_eq_true_iff] using hsame fact
  simp [FactConstraints.respectsGroup, hpredicates]

theorem valid_iff_of_sameFacts
    (constraints : FactConstraints Fact) {left right : FactSet Fact}
    (hsame : SameFacts left right) :
    constraints.valid left ↔ constraints.valid right := by
  constructor
  · intro hvalid group hgroup
    exact (respectsGroup_iff_of_sameFacts hsame group).1 (hvalid group hgroup)
  · intro hvalid group hgroup
    exact (respectsGroup_iff_of_sameFacts hsame group).2 (hvalid group hgroup)

omit [DecidableEq Fact] [DecidableEq Action] in
theorem fires_iff_of_sameFacts
    {left right : FactSet Fact} (hsame : SameFacts left right)
    (rule : Rule Fact Action) :
    Fires rule left ↔ Fires rule right :=
  subset_right_iff_of_sameFacts hsame rule.premises

omit [DecidableEq Fact] [DecidableEq Action] in
theorem shadowed_iff_of_sameFacts
    {left right : FactSet Fact} (hsame : SameFacts left right)
    (rules : List (Rule Fact Action)) (rule : Rule Fact Action) :
    Shadowed rules left rule ↔ Shadowed rules right rule := by
  constructor
  · rintro ⟨hrule, hfire, stronger, hstronger, hstrongerFire, hrest⟩
    exact ⟨hrule, (fires_iff_of_sameFacts hsame rule).1 hfire,
      stronger, hstronger,
      (fires_iff_of_sameFacts hsame stronger).1 hstrongerFire, hrest⟩
  · rintro ⟨hrule, hfire, stronger, hstronger, hstrongerFire, hrest⟩
    exact ⟨hrule, (fires_iff_of_sameFacts hsame rule).2 hfire,
      stronger, hstronger,
      (fires_iff_of_sameFacts hsame stronger).2 hstrongerFire, hrest⟩

omit [DecidableEq Fact] [DecidableEq Action] in
theorem derive_iff_of_sameFacts
    {left right : FactSet Fact} (hsame : SameFacts left right)
    (rules : List (Rule Fact Action)) (verdict : Verdict Action) :
    Derive rules left verdict ↔ Derive rules right verdict := by
  constructor
  · rintro ⟨rule, hrule, hfire, hnotShadowed, hout⟩
    refine ⟨rule, hrule, (fires_iff_of_sameFacts hsame rule).1 hfire, ?_, hout⟩
    intro hshadowed
    exact hnotShadowed ((shadowed_iff_of_sameFacts hsame rules rule).2 hshadowed)
  · rintro ⟨rule, hrule, hfire, hnotShadowed, hout⟩
    refine ⟨rule, hrule, (fires_iff_of_sameFacts hsame rule).2 hfire, ?_, hout⟩
    intro hshadowed
    exact hnotShadowed ((shadowed_iff_of_sameFacts hsame rules rule).1 hshadowed)

omit [DecidableEq Fact] [DecidableEq Action] in
theorem infeasible_iff_of_sameFacts
    (bundle : Bundle Fact Action) {left right : FactSet Fact}
    (hsame : SameFacts left right) (action : Action) :
    bundle.Infeasible action left ↔ bundle.Infeasible action right := by
  constructor
  · rintro ⟨entry, hentry, haction, hpremises⟩
    exact ⟨entry, hentry, haction,
      (subset_right_iff_of_sameFacts hsame entry.whenFacts).1 hpremises⟩
  · rintro ⟨entry, hentry, haction, hpremises⟩
    exact ⟨entry, hentry, haction,
      (subset_right_iff_of_sameFacts hsame entry.whenFacts).2 hpremises⟩

theorem respectsGroupB_iff (group : List Fact) (facts : FactSet Fact) :
    respectsGroupB group facts = true ↔
      FactConstraints.respectsGroup group facts := by
  have hpredicates :
      (fun fact => memB fact facts) =
      (fun fact => decide (fact ∈ facts)) := by
    funext fact
    exact memB_eq_decide_mem fact facts
  simp [respectsGroupB, FactConstraints.respectsGroup, hpredicates,
    decide_eq_true_iff]

theorem validFactsB_iff (constraints : FactConstraints Fact) (facts : FactSet Fact) :
    validFactsB constraints facts = true ↔ constraints.valid facts := by
  constructor
  · intro hall group hgroup
    apply (respectsGroupB_iff group facts).1
    exact all_eq_true_of_mem constraints.exclusionGroups
      (fun checked => respectsGroupB checked facts) hall hgroup
  · intro hvalid
    apply all_complete constraints.exclusionGroups
    intro group hgroup
    exact (respectsGroupB_iff group facts).2 (hvalid group hgroup)

omit [DecidableEq Action] in
/-- Every admissible state has a set-equivalent state checked by `verify`. -/
theorem admissible_has_checked_representative
    (bundle : Bundle Fact Action) (facts : FactSet Fact) :
    bundle.Admissible facts →
      ∃ checked, checked ∈ admissibleStates bundle ∧ SameFacts facts checked := by
  rintro ⟨hsubset, hvalid⟩
  let checked := canonicalFacts bundle facts
  have hsame : SameFacts facts checked := canonicalFacts_same bundle facts hsubset
  have hsubsetList : checked ∈ allSubsets bundle.declaredFacts := by
    exact filter_mem_allSubsets bundle.declaredFacts (fun fact => memB fact facts)
  have hcheckedValid : bundle.constraints.valid checked :=
    (valid_iff_of_sameFacts bundle.constraints hsame).1 hvalid
  have hcheckedValidB : validFactsB bundle.constraints checked = true :=
    (validFactsB_iff bundle.constraints checked).2 hcheckedValid
  refine ⟨checked, ?_, hsame⟩
  exact List.mem_filter.2 ⟨hsubsetList, hcheckedValidB⟩

omit [DecidableEq Action] in
theorem checked_state_admissible
    (bundle : Bundle Fact Action) {facts : FactSet Fact} :
    facts ∈ admissibleStates bundle → bundle.Admissible facts := by
  intro hchecked
  have hparts := List.mem_filter.1 hchecked
  exact ⟨allSubsets_sound bundle.declaredFacts facts hparts.1,
    (validFactsB_iff bundle.constraints facts).1 hparts.2⟩

/-! Executable relationship tables and structural checks reflect the same bundle. -/

omit [DecidableEq Fact] in
theorem incompatibleB_iff (bundle : Bundle Fact Action) (left right : Action) :
    incompatibleB bundle left right = true ↔ bundle.Incompatible left right := by
  constructor
  · intro h
    rcases any_eq_true_exists bundle.incompatibilities
        (fun pair => decide ((pair.left = left ∧ pair.right = right) ∨
          (pair.left = right ∧ pair.right = left)))
        (by simpa [incompatibleB] using h) with
      ⟨pair, hpair, hrelationB⟩
    have hrelation := decide_eq_true_iff.1 hrelationB
    exact ⟨pair, hpair, hrelation⟩
  · rintro ⟨pair, hpair, hrelation⟩
    apply any_complete bundle.incompatibilities
      (fun candidate => decide
        ((candidate.left = left ∧ candidate.right = right) ∨
         (candidate.left = right ∧ candidate.right = left)))
    exact ⟨pair, hpair, decide_eq_true_iff.2 hrelation⟩

theorem infeasibleB_iff (bundle : Bundle Fact Action)
    (action : Action) (facts : FactSet Fact) :
    infeasibleB bundle action facts = true ↔ bundle.Infeasible action facts := by
  constructor
  · intro h
    rcases any_eq_true_exists bundle.infeasibilities
        (fun entry => decide (entry.action = action) && subsetB entry.whenFacts facts)
        (by simpa [infeasibleB] using h) with
      ⟨entry, hentry, hchecks⟩
    have hparts := bool_and_eq_true hchecks
    exact ⟨entry, hentry, decide_eq_true_iff.1 hparts.1,
      subsetB_sound entry.whenFacts facts hparts.2⟩
  · rintro ⟨entry, hentry, haction, hpremises⟩
    apply any_complete bundle.infeasibilities
      (fun candidate =>
        decide (candidate.action = action) && subsetB candidate.whenFacts facts)
    refine ⟨entry, hentry, ?_⟩
    simp [decide_eq_true_iff.2 haction,
      subsetB_complete entry.whenFacts facts hpremises]

theorem wellFormedB_sound (bundle : Bundle Fact Action) :
    wellFormedB bundle = true → WellFormed bundle := by
  intro h
  change
    (bundle.rules.all (fun rule =>
        subsetB rule.premises bundle.declaredFacts &&
        memB (Verdict.action rule.out) bundle.declaredActions) &&
      bundle.incompatibilities.all (fun pair =>
        memB pair.left bundle.declaredActions &&
        memB pair.right bundle.declaredActions) &&
      bundle.infeasibilities.all (fun entry =>
        memB entry.action bundle.declaredActions &&
        subsetB entry.whenFacts bundle.declaredFacts) &&
      bundle.constraints.exclusionGroups.all (fun group =>
        subsetB group bundle.declaredFacts)) = true at h
  have hparts := and4_eq_true h
  constructor
  · intro rule hrule
    have hcheck := all_eq_true_of_mem bundle.rules _ hparts.1 hrule
    have hruleParts := bool_and_eq_true hcheck
    exact ⟨subsetB_sound rule.premises bundle.declaredFacts hruleParts.1,
      memB_sound hruleParts.2⟩
  · intro pair hpair
    have hcheck := all_eq_true_of_mem bundle.incompatibilities _ hparts.2.1 hpair
    have hpairParts := bool_and_eq_true hcheck
    exact ⟨memB_sound hpairParts.1, memB_sound hpairParts.2⟩
  · intro entry hentry
    have hcheck := all_eq_true_of_mem bundle.infeasibilities _ hparts.2.2.1 hentry
    have hentryParts := bool_and_eq_true hcheck
    exact ⟨memB_sound hentryParts.1,
      subsetB_sound entry.whenFacts bundle.declaredFacts hentryParts.2⟩
  · intro group hgroup
    have hcheck := all_eq_true_of_mem bundle.constraints.exclusionGroups _
      hparts.2.2.2 hgroup
    exact subsetB_sound group bundle.declaredFacts hcheck

theorem wellFormedB_complete (bundle : Bundle Fact Action) :
    WellFormed bundle → wellFormedB bundle = true := by
  intro hwell
  have hrules : bundle.rules.all (fun rule =>
      subsetB rule.premises bundle.declaredFacts &&
      memB (Verdict.action rule.out) bundle.declaredActions) = true := by
    apply all_complete bundle.rules
    intro rule hrule
    have hparts := hwell.rules rule hrule
    simp [subsetB_complete rule.premises bundle.declaredFacts hparts.1,
      memB_complete hparts.2]
  have hincompatibilities : bundle.incompatibilities.all (fun pair =>
      memB pair.left bundle.declaredActions &&
      memB pair.right bundle.declaredActions) = true := by
    apply all_complete bundle.incompatibilities
    intro pair hpair
    have hparts := hwell.incompatibilities pair hpair
    simp [memB_complete hparts.1, memB_complete hparts.2]
  have hinfeasibilities : bundle.infeasibilities.all (fun entry =>
      memB entry.action bundle.declaredActions &&
      subsetB entry.whenFacts bundle.declaredFacts) = true := by
    apply all_complete bundle.infeasibilities
    intro entry hentry
    have hparts := hwell.infeasibilities entry hentry
    simp [memB_complete hparts.1,
      subsetB_complete entry.whenFacts bundle.declaredFacts hparts.2]
  have hexclusions : bundle.constraints.exclusionGroups.all (fun group =>
      subsetB group bundle.declaredFacts) = true := by
    apply all_complete bundle.constraints.exclusionGroups
    intro group hgroup
    exact subsetB_complete group bundle.declaredFacts
      (hwell.exclusions group hgroup)
  simp [wellFormedB, hrules, hincompatibilities, hinfeasibilities, hexclusions]

/-! State-check soundness and the unified end-to-end theorem. -/

theorem derived_action_declared
    (bundle : Bundle Fact Action) (hwell : WellFormed bundle)
    {facts : FactSet Fact} {verdict : Verdict Action} :
    Derive bundle.rules facts verdict →
      Verdict.action verdict ∈ bundle.declaredActions := by
  rintro ⟨rule, hrule, _hfire, _hshadowed, hout⟩
  simpa [hout] using (hwell.rules rule hrule).2

theorem noContradictionB_sound
    (bundle : Bundle Fact Action) (facts : FactSet Fact)
    (hwell : WellFormed bundle) :
    noContradictionB bundle.declaredActions
      (derivedVerdicts bundle.rules facts) = true →
      NoContradictionAt bundle facts := by
  intro hcheck action
  have hall : bundle.declaredActions.all (fun checkedAction =>
      !(memB (.Obligated checkedAction) (derivedVerdicts bundle.rules facts) &&
        memB (.Rejected checkedAction) (derivedVerdicts bundle.rules facts)) &&
      !(memB (.Allowed checkedAction) (derivedVerdicts bundle.rules facts) &&
        memB (.Rejected checkedAction) (derivedVerdicts bundle.rules facts))) = true := by
    exact hcheck
  constructor
  · rintro ⟨hobligated, hrejected⟩
    have haction : action ∈ bundle.declaredActions := by
      simpa using derived_action_declared bundle hwell hobligated
    have hat := all_eq_true_of_mem bundle.declaredActions _ hall haction
    have hnot := (bool_and_eq_true hat).1
    have hobligatedB :
        memB (.Obligated action) (derivedVerdicts bundle.rules facts) = true :=
      memB_complete (derived_mem_complete bundle.rules facts _ hobligated)
    have hrejectedB :
        memB (.Rejected action) (derivedVerdicts bundle.rules facts) = true :=
      memB_complete (derived_mem_complete bundle.rules facts _ hrejected)
    simp [hobligatedB, hrejectedB] at hnot
  · rintro ⟨hallowed, hrejected⟩
    have haction : action ∈ bundle.declaredActions := by
      simpa using derived_action_declared bundle hwell hallowed
    have hat := all_eq_true_of_mem bundle.declaredActions _ hall haction
    have hnot := (bool_and_eq_true hat).2
    have hallowedB :
        memB (.Allowed action) (derivedVerdicts bundle.rules facts) = true :=
      memB_complete (derived_mem_complete bundle.rules facts _ hallowed)
    have hrejectedB :
        memB (.Rejected action) (derivedVerdicts bundle.rules facts) = true :=
      memB_complete (derived_mem_complete bundle.rules facts _ hrejected)
    simp [hallowedB, hrejectedB] at hnot

theorem noIncompatibleObligationsB_sound
    (bundle : Bundle Fact Action) (facts : FactSet Fact)
    (hwell : WellFormed bundle) :
    noIncompatibleObligationsB bundle
      (derivedVerdicts bundle.rules facts) = true →
      NoIncompatibleObligationsAt bundle facts := by
  intro hcheck
  rintro ⟨left, right, hleft, hright, hincompatible⟩
  let obligated := bundle.declaredActions.filter (fun action =>
    memB (.Obligated action) (derivedVerdicts bundle.rules facts))
  have hleftDeclared := derived_action_declared bundle hwell hleft
  have hrightDeclared := derived_action_declared bundle hwell hright
  have hleftB :
      memB (.Obligated left) (derivedVerdicts bundle.rules facts) = true :=
    memB_complete (derived_mem_complete bundle.rules facts _ hleft)
  have hrightB :
      memB (.Obligated right) (derivedVerdicts bundle.rules facts) = true :=
    memB_complete (derived_mem_complete bundle.rules facts _ hright)
  have hleftMem : left ∈ obligated := by
    exact List.mem_filter.2 ⟨hleftDeclared, hleftB⟩
  have hrightMem : right ∈ obligated := by
    exact List.mem_filter.2 ⟨hrightDeclared, hrightB⟩
  have hincompatibleB : incompatibleB bundle left right = true :=
    (incompatibleB_iff bundle left right).2 hincompatible
  have hinner : obligated.any (fun action =>
      incompatibleB bundle left action) = true :=
    any_complete obligated _ ⟨right, hrightMem, hincompatibleB⟩
  have houter : obligated.any (fun action =>
      obligated.any (fun other => incompatibleB bundle action other)) = true :=
    any_complete obligated _ ⟨left, hleftMem, hinner⟩
  have hnone : !(obligated.any (fun action =>
      obligated.any (fun other => incompatibleB bundle action other))) = true := by
    simpa [noIncompatibleObligationsB, obligated] using hcheck
  simp [houter] at hnone

theorem oughtImpliesCanB_sound
    (bundle : Bundle Fact Action) (facts : FactSet Fact)
    (hwell : WellFormed bundle) :
    oughtImpliesCanB bundle facts (derivedVerdicts bundle.rules facts) = true →
      OughtImpliesCanAt bundle facts := by
  intro hcheck action hobligated hinfeasible
  have haction : action ∈ bundle.declaredActions := by
    simpa using derived_action_declared bundle hwell hobligated
  have hat := all_eq_true_of_mem bundle.declaredActions _ hcheck haction
  have hobligatedB :
      memB (.Obligated action) (derivedVerdicts bundle.rules facts) = true :=
    memB_complete (derived_mem_complete bundle.rules facts _ hobligated)
  have hinfeasibleB : infeasibleB bundle action facts = true :=
    (infeasibleB_iff bundle action facts).2 hinfeasible
  simp [hobligatedB, hinfeasibleB] at hat

omit [DecidableEq Fact] [DecidableEq Action] in
theorem stateSafety_of_sameFacts
    (bundle : Bundle Fact Action) {left right : FactSet Fact}
    (hsame : SameFacts left right) :
    StateSafety bundle right → StateSafety bundle left := by
  intro hsafety
  constructor
  · intro action
    constructor
    · rintro ⟨hobligated, hrejected⟩
      exact (hsafety.noContradiction action).1 ⟨
        (derive_iff_of_sameFacts hsame bundle.rules _).1 hobligated,
        (derive_iff_of_sameFacts hsame bundle.rules _).1 hrejected⟩
    · rintro ⟨hallowed, hrejected⟩
      exact (hsafety.noContradiction action).2 ⟨
        (derive_iff_of_sameFacts hsame bundle.rules _).1 hallowed,
        (derive_iff_of_sameFacts hsame bundle.rules _).1 hrejected⟩
  · rintro ⟨first, second, hfirst, hsecond, hincompatible⟩
    exact hsafety.noIncompatibleObligations ⟨first, second,
      (derive_iff_of_sameFacts hsame bundle.rules _).1 hfirst,
      (derive_iff_of_sameFacts hsame bundle.rules _).1 hsecond,
      hincompatible⟩
  · intro action hobligated hinfeasible
    exact hsafety.oughtImpliesCan action
      ((derive_iff_of_sameFacts hsame bundle.rules _).1 hobligated)
      ((infeasible_iff_of_sameFacts bundle hsame action).1 hinfeasible)

/--
The executable package entry point is sound for the complete unified contract.
No external coverage, agreement, or well-formedness hypothesis is required.
-/
theorem verify_sound (bundle : Bundle Fact Action) :
    (verify bundle).passed = true → ContractHolds bundle := by
  intro hpassed
  change
    ((verify bundle).wellFormed &&
      (verify bundle).noContradiction &&
      (verify bundle).noIncompatibleObligations &&
      (verify bundle).oughtImpliesCan) = true at hpassed
  have hparts := and4_eq_true hpassed
  have hwellFormedB : wellFormedB bundle = true := by
    simpa [verify] using hparts.1
  have hnoContradiction :
      (admissibleStates bundle).all (fun facts =>
        noContradictionB bundle.declaredActions
          (derivedVerdicts bundle.rules facts)) = true := by
    simpa [verify] using hparts.2.1
  have hnoIncompatible :
      (admissibleStates bundle).all (fun facts =>
        noIncompatibleObligationsB bundle
          (derivedVerdicts bundle.rules facts)) = true := by
    simpa [verify] using hparts.2.2.1
  have houghtCan :
      (admissibleStates bundle).all (fun facts =>
        oughtImpliesCanB bundle facts
          (derivedVerdicts bundle.rules facts)) = true := by
    simpa [verify] using hparts.2.2.2
  have hwellFormed : WellFormed bundle := wellFormedB_sound bundle hwellFormedB
  constructor
  · exact hwellFormed
  · intro facts hadmissible
    rcases admissible_has_checked_representative bundle facts hadmissible with
      ⟨checked, hchecked, hsame⟩
    have hcheckedSafety : StateSafety bundle checked := by
      constructor
      · apply noContradictionB_sound bundle checked hwellFormed
        exact all_eq_true_of_mem (admissibleStates bundle) _
          hnoContradiction hchecked
      · apply noIncompatibleObligationsB_sound bundle checked hwellFormed
        exact all_eq_true_of_mem (admissibleStates bundle) _
          hnoIncompatible hchecked
      · apply oughtImpliesCanB_sound bundle checked hwellFormed
        exact all_eq_true_of_mem (admissibleStates bundle) _
          houghtCan hchecked
    exact stateSafety_of_sameFacts bundle hsame hcheckedSafety

theorem bool_and_eq_false_of_not_both {left right : Bool}
    (hnot : ¬ (left = true ∧ right = true)) :
    (left && right) = false := by
  cases left <;> cases right <;> simp at hnot ⊢

theorem noContradictionB_complete
    (bundle : Bundle Fact Action) (facts : FactSet Fact) :
    NoContradictionAt bundle facts →
      noContradictionB bundle.declaredActions
        (derivedVerdicts bundle.rules facts) = true := by
  intro hsafety
  apply all_complete bundle.declaredActions
  intro action _haction
  have hnoObligatedRejected : ¬ (
      memB (.Obligated action) (derivedVerdicts bundle.rules facts) = true ∧
      memB (.Rejected action) (derivedVerdicts bundle.rules facts) = true) := by
    rintro ⟨hobligatedB, hrejectedB⟩
    apply (hsafety action).1
    exact ⟨
      derived_mem_sound bundle.rules facts _ (memB_sound hobligatedB),
      derived_mem_sound bundle.rules facts _ (memB_sound hrejectedB)⟩
  have hnoAllowedRejected : ¬ (
      memB (.Allowed action) (derivedVerdicts bundle.rules facts) = true ∧
      memB (.Rejected action) (derivedVerdicts bundle.rules facts) = true) := by
    rintro ⟨hallowedB, hrejectedB⟩
    apply (hsafety action).2
    exact ⟨
      derived_mem_sound bundle.rules facts _ (memB_sound hallowedB),
      derived_mem_sound bundle.rules facts _ (memB_sound hrejectedB)⟩
  have hfirst := bool_and_eq_false_of_not_both hnoObligatedRejected
  have hsecond := bool_and_eq_false_of_not_both hnoAllowedRejected
  simp [hfirst, hsecond]

theorem noIncompatibleObligationsB_complete
    (bundle : Bundle Fact Action) (facts : FactSet Fact) :
    NoIncompatibleObligationsAt bundle facts →
      noIncompatibleObligationsB bundle
        (derivedVerdicts bundle.rules facts) = true := by
  intro hsafety
  let obligated := bundle.declaredActions.filter (fun action =>
    memB (.Obligated action) (derivedVerdicts bundle.rules facts))
  let conflictFound := obligated.any (fun action =>
    obligated.any (fun other => incompatibleB bundle action other))
  have hnone : conflictFound = false := by
    cases hfound : conflictFound with
    | false => rfl
    | true =>
        have houter : obligated.any (fun action =>
            obligated.any (fun other => incompatibleB bundle action other)) = true := by
          simpa [conflictFound] using hfound
        rcases any_eq_true_exists obligated _ houter with
          ⟨left, hleftMem, hinner⟩
        rcases any_eq_true_exists obligated
            (fun right => incompatibleB bundle left right) hinner with
          ⟨right, hrightMem, hincompatibleB⟩
        have hleftFilter := List.mem_filter.1 hleftMem
        have hrightFilter := List.mem_filter.1 hrightMem
        apply False.elim
        apply hsafety
        exact ⟨left, right,
          derived_mem_sound bundle.rules facts _ (memB_sound hleftFilter.2),
          derived_mem_sound bundle.rules facts _ (memB_sound hrightFilter.2),
          (incompatibleB_iff bundle left right).1 hincompatibleB⟩
  have houterFalse : obligated.any (fun action =>
      obligated.any (fun other => incompatibleB bundle action other)) = false := by
    simpa [conflictFound] using hnone
  change (!(obligated.any (fun action =>
    obligated.any (fun other => incompatibleB bundle action other)))) = true
  simp [houterFalse]

theorem oughtImpliesCanB_complete
    (bundle : Bundle Fact Action) (facts : FactSet Fact) :
    OughtImpliesCanAt bundle facts →
      oughtImpliesCanB bundle facts
        (derivedVerdicts bundle.rules facts) = true := by
  intro hsafety
  apply all_complete bundle.declaredActions
  intro action _haction
  cases hobligatedB :
      memB (.Obligated action) (derivedVerdicts bundle.rules facts) with
  | false => simp [hobligatedB]
  | true =>
      have hobligated : Derive bundle.rules facts (.Obligated action) :=
        derived_mem_sound bundle.rules facts _ (memB_sound hobligatedB)
      have hfeasible := hsafety action hobligated
      have hinfeasibleB : infeasibleB bundle action facts = false := by
        cases hvalue : infeasibleB bundle action facts with
        | false => rfl
        | true =>
            exact False.elim (hfeasible
              ((infeasibleB_iff bundle action facts).1 hvalue))
      simp [hobligatedB, hinfeasibleB]

/-- The executable verifier accepts every bundle satisfying the contract. -/
theorem verify_complete (bundle : Bundle Fact Action) :
    ContractHolds bundle → (verify bundle).passed = true := by
  intro hcontract
  have hwellFormedB : wellFormedB bundle = true :=
    wellFormedB_complete bundle hcontract.wellFormed
  have hnoContradiction :
      (admissibleStates bundle).all (fun facts =>
        noContradictionB bundle.declaredActions
          (derivedVerdicts bundle.rules facts)) = true := by
    apply all_complete (admissibleStates bundle)
    intro facts hchecked
    exact noContradictionB_complete bundle facts
      (hcontract.safe facts (checked_state_admissible bundle hchecked)).noContradiction
  have hnoIncompatible :
      (admissibleStates bundle).all (fun facts =>
        noIncompatibleObligationsB bundle
          (derivedVerdicts bundle.rules facts)) = true := by
    apply all_complete (admissibleStates bundle)
    intro facts hchecked
    exact noIncompatibleObligationsB_complete bundle facts
      (hcontract.safe facts
        (checked_state_admissible bundle hchecked)).noIncompatibleObligations
  have houghtCan :
      (admissibleStates bundle).all (fun facts =>
        oughtImpliesCanB bundle facts
          (derivedVerdicts bundle.rules facts)) = true := by
    apply all_complete (admissibleStates bundle)
    intro facts hchecked
    exact oughtImpliesCanB_complete bundle facts
      (hcontract.safe facts (checked_state_admissible bundle hchecked)).oughtImpliesCan
  simp [Report.passed, verify, hwellFormedB, hnoContradiction,
    hnoIncompatible, houghtCan]

/-- The report passes exactly when the unified contract holds. -/
theorem verify_iff_contract (bundle : Bundle Fact Action) :
    (verify bundle).passed = true ↔ ContractHolds bundle :=
  ⟨verify_sound bundle, verify_complete bundle⟩

end MatCli.Verification.Soundness
