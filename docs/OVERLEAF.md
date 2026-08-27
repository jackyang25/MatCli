\documentclass[11pt]{article}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb}
\usepackage{hyperref}
\usepackage{enumitem}
\usepackage{microtype}
\pdfstringdefDisableCommands{%
  \def\ge{>=}%
}

\title{A Lean-Verified Clinical Hypergraph Universe:\\
Types, Semantics, and System Invariants}
\author{%
\url{https://github.com/jackyang25/cohere}%
}

\begin{document}
\maketitle

\begin{abstract}
This document specifies a verified clinical decision support kernel
built on a hypergraph ruleset.
The kernel has four layers:
\emph{types} (what exists),
\emph{derivation} (how verdicts follow from facts),
\emph{invariants} (what states are forbidden), and
\emph{authoring contract} (how new clinical knowledge enters safely).
Derivation uses \emph{specificity ordering}:
when a general rule and a specific exception both fire,
the more specific rule takes priority.
Lean proves three safety invariants at build time
over all possible fact combinations,
constrained by \emph{mutual exclusion groups}
that eliminate clinically impossible fact sets.
Only a successful proof certificate
can promote a ruleset to the active runtime.
The runtime verifier is deterministic, non-probabilistic,
and non-optimizing.
\end{abstract}

%% ============================================================
\section{Overview}
\label{sec:overview}
%% ============================================================

The system provides a mathematical guarantee:
given a set of patient facts and a proposed clinical action,
is that action justified by the ruleset?
It does not diagnose, rank options, or reason probabilistically.
Clinical soundness of individual rules is a human responsibility;
the system guarantees only that the ruleset
is internally coherent.

\subsection{The components}

The document mirrors the four layers of the Lean library:
\begin{enumerate}[leftmargin=*]
  \item \textbf{Types} (Section~\ref{sec:types})
    define the shapes of data: what kinds of objects exist.
  \item \textbf{Derivation} (Section~\ref{sec:derivation})
    gives those types operational meaning:
    how rules fire, how specificity resolves conflicts,
    and how verdicts are collected.
  \item \textbf{Invariants} (Section~\ref{sec:invariants})
    prove guarantees: the ruleset cannot produce forbidden states.
  \item \textbf{Authoring contract} (Section~\ref{sec:authoring})
    defines how new knowledge enters the system safely:
    specificity handles the common case;
    structured clinical questions handle the rest.
\end{enumerate}

\subsection{Two-phase architecture}

\paragraph{Build time (Lean).}
The clinical ruleset is treated as data (a finite set of hyperedges).
Lean proves that the ruleset satisfies three safety invariants
(Section~\ref{sec:invariants})
over the specificity-aware derivation
(Section~\ref{sec:derivation}),
restricted to fact sets that respect
the mutual exclusion constraints
(Section~\ref{sec:exclusion-groups}).
If a new rule introduces a violation, the build fails.

\paragraph{Runtime (verifier).}
An upstream ontology normalizes patient data
into a finite set of canonical fact tokens.
Given this fact set and a proposed action, the verifier:
\begin{enumerate}
  \item matches hyperedge premises by set inclusion,
  \item applies specificity ordering to resolve shadowed rules,
  \item derives verdicts per the definitions in
        Section~\ref{sec:derivation},
  \item returns \emph{accept} iff the proposal
        is licensed by the verified ruleset.
\end{enumerate}

\paragraph{Promotion policy.}
\label{sec:promotion-policy}
Only a successful proof certificate---where Lean's kernel
compiles all three invariant theorems---can promote
a draft ruleset to the active runtime.
A fast advisory check is available during rule authoring
(Section~\ref{sec:advisory-check}),
but it tests only premise-derived fact combinations
and does not constitute a proof.
Every runtime ruleset carries a machine-checkable guarantee
that the invariants hold universally.

\subsection{System boundaries}

\paragraph{Upstream: ontology.}
The ontology deterministically produces a complete,
transitively expanded set of canonical facts
(synonym normalization, subclass closure,
diagnosis-attribute expansion,
monotonic discretization of continuous values).
The verifier receives only the materialized fact set.

\paragraph{Downstream: utility (optional).}
The verifier may output multiple compatible actions.
A downstream, untrusted layer may rank
these already-verified outputs
(e.g., resource-aware triage, UI prioritization).
This is the appropriate place to address decision fatigue.
It does not change the formal meaning of the ruleset.

\paragraph{Trusted kernel.}
The trusted kernel consists of:
the definition of $\mathsf{Derive}$
(including specificity ordering),
the action algebra interfaces
($\mathsf{Incompatible}$, $\mathsf{Infeasible}$),
the mutual exclusion constraints
($\mathsf{MutuallyExclusive}$),
and the build-time proofs of the three invariants.
Everything else---ontology, UI, conflict resolution interface,
downstream ranking, advisory check---is untrusted.

%% ============================================================
\section{Running Clinical Examples}
\label{sec:examples}
%% ============================================================

All examples are illustrative placeholders, not clinical advice.
Examples~D through~F illustrate the authoring contract
(Section~\ref{sec:authoring}) and specificity ordering
(Section~\ref{sec:specificity});
readers may revisit them after those sections.

\subsection{%
  \texorpdfstring{Example A: Severe preeclampsia at $\ge 34$ weeks}%
  {Example A: Severe preeclampsia at >= 34 weeks}}

\paragraph{Ontology output (canonical facts).}
\begin{quote}\small
\texttt{DxAttr.Preeclampsia.Severe},\quad
\texttt{Dx.Preeclampsia},\quad
\texttt{Dx.HypertensiveDisorder},\\
\texttt{Ctx.GA\_\ensuremath{\ge}28w},\quad
\texttt{Ctx.GA\_\ensuremath{\ge}34w}
\end{quote}

\paragraph{Rule.}
$\{\texttt{Preeclampsia.Severe},\;
  \texttt{GA\_\ensuremath{\ge}34w}\}
  \rightarrow \texttt{Obligated(Deliver)}$

\paragraph{Runtime.}
All premises are present.
The verifier derives \texttt{Obligated(Deliver)}
and can certify a proposal to deliver.

\subsection{Example B: Harmless co-firing}

\begin{quote}\small
\begin{tabular}{@{}l@{}}
R1: $\{\texttt{Preeclampsia.Severe},\;\texttt{GA\_\ensuremath{\ge}34w}\}\rightarrow \texttt{Obligated(Deliver)}$\\
R2: $\{\texttt{FetalStatus\_Reassuring}\}\rightarrow \texttt{Allowed(Wait)}$
\end{tabular}
\end{quote}
Both may fire simultaneously.
This is not an error:
their verdicts target different actions
and do not contradict.

\subsection{Example C: Invariant violation}
\label{sec:example-violation}

\begin{quote}\small
\begin{tabular}{@{}l@{}}
R1: $\{\texttt{Preeclampsia.Severe},\;\texttt{GA\_\ensuremath{\ge}34w}\}\rightarrow \texttt{Obligated(Deliver)}$\\
R2: $\{\texttt{Placenta.Previa}\}\rightarrow \texttt{Rejected(Deliver)}$
\end{tabular}
\end{quote}
These rules have independent premises:
neither premise set is a subset of the other.
A patient with severe preeclampsia at $\ge 34$ weeks
\emph{and} placenta previa would satisfy both premise sets,
producing $\texttt{Obligated(Deliver)}$
and $\texttt{Rejected(Deliver)}$---a contradiction.

Because the premises are independent,
specificity ordering cannot resolve this conflict.
Neither rule shadows the other.
The ruleset is rejected at build time.

No actual patient is needed.
Lean constructs the hypothetical fact set
\[
\{\,\texttt{Preeclampsia.Severe},\;
  \texttt{GA\_\ensuremath{\ge}34w},\;
  \texttt{Placenta.Previa}\,\}
\]
as a proof witness
and shows that a contradiction is possible.

Examples D and E show how the authoring contract (Section~\ref{sec:authoring}) resolves this by producing a new rule whose premises are a superset of both, introducing a specificity relationship that shadows the contradiction.

\subsection{Example D: Specificity resolution}
\label{sec:example-specificity}

Suppose R1 exists and a clinician tries to add R2:
\begin{quote}\small
\begin{tabular}{@{}l@{}}
R1: $\{\texttt{Preeclampsia.Severe},\;\texttt{GA\_\ensuremath{\ge}34w}\}\rightarrow \texttt{Obligated(Deliver)}$\\
R2: $\{\texttt{Placenta.Previa}\}\rightarrow \texttt{Rejected(Deliver)}$
\end{tabular}
\end{quote}
The build fails: the premises are independent,
and the verdicts contradict on action \texttt{Deliver}.
The system \emph{holds} R2 (it is not permanently rejected)
and surfaces the conflict as a clinical question
(see Example~E).

Once the clinician resolves the conflict,
the resolution is encoded as R3:
\begin{quote}\small
\begin{tabular}{@{}l@{}}
R3: $\{\texttt{Preeclampsia.Severe},\;\texttt{GA\_\ensuremath{\ge}34w},$\\
\hspace*{2.5em}$\texttt{Placenta.Previa}\}\rightarrow \texttt{Obligated(Deliver.Cesarean)}$
\end{tabular}
\end{quote}
R2 and R3 are added together.
The build re-runs over the complete ruleset $\{$R1, R2, R3$\}$.

R3's premises are a strict superset
of both R1's and R2's premises.
For any patient with all three facts,
all three rules fire,
but R3 \emph{shadows} R1 and R2
via specificity ordering.
Only R3's verdict reaches the derived verdict set.
No contradiction arises.

R1 continues to apply for patients
with severe preeclampsia at $\ge 34$ weeks
\emph{without} placenta previa.
R2 continues to apply for patients
with placenta previa
\emph{without} severe preeclampsia at $\ge 34$ weeks.
R3 handles the overlap.

\subsection{Example E: Guided conflict resolution}
\label{sec:example-guided}

When the build holds R2 (as in Example~D),
the system surfaces the conflict
as a structured clinical question:
\begin{quote}\small
\textbf{Scenario:}
A patient has severe preeclampsia at $\ge 34$ weeks
\textbf{and} placenta previa.\\
Rule~1 says: delivery is required.\\
Rule~2 says: delivery is ruled out.\\[4pt]
\textbf{What should happen for this patient?}\\
(a) Deliver this patient (obligation applies despite placenta previa).\\
(b) Do not deliver this patient (placenta previa takes priority).\\
(c) Escalate to MFM specialist (neither rule alone is sufficient).
\end{quote}
These three options are always available
because they are derived mechanically
from the conflict structure
(Section~\ref{sec:option-generation}).
If the action ontology supports subtypes,
the system may also suggest refined actions
(e.g., \texttt{Deliver.Cesarean})
as additional options---but the base three
do not depend on ontology knowledge.

The clinician's answer is encoded
as a new rule with premises $P_1 \cup P_2$
and the chosen verdict.
Both the held rule and the resolution rule
enter the ruleset together.
The build re-runs and passes.

\subsection{Example F: Genuine clinical uncertainty}
\label{sec:example-uncertainty}

When the clinician's answer to a surfaced conflict is
``this depends on the specific patient,''
they select option~(c).
The system encodes escalation as an action:
\begin{quote}\small
$\{\texttt{Preeclampsia.Severe},\;
  \texttt{GA\_\ensuremath{\ge}34w},\;
  \texttt{ExtremePrematurity}\}$\\
$\quad\rightarrow \texttt{Obligated(Escalate.MFM)}$
\end{quote}
The conflict resolves by acknowledging
that the combination exceeds guideline coverage
and routing the case to a specialist.
Escalation actions are first-class members
of the $\mathsf{Action}$ type
and participate in all invariant checks.
Genuine clinical uncertainty does not break the model;
it means the action is escalation rather than treatment.

%% ============================================================
\section{Core Types}
\label{sec:types}
%% ============================================================

Types define what can be named,
not what is true or what happens.

\subsection{Facts}
An opaque atomic token from the ontology:
$\mathsf{Fact} : \mathsf{Type}.$

\subsection{Actions}
A canonical token representing a clinical intervention,
plan step, or escalation:
$\mathsf{Action} : \mathsf{Type}.$

Treatment actions
(e.g., \texttt{Deliver}, \texttt{Administer\allowbreak{}(MgSO4)})
and escalation actions
(e.g., \texttt{Escalate.\allowbreak{}MFM},
\texttt{Consult.\allowbreak{}Specialist})
share the same type.

\subsection{Verdicts}
A fixed vocabulary of judgments about actions:
\[
\mathsf{Verdict} \in
\{\,\mathsf{Obligated},\;
    \mathsf{Allowed},\;
    \mathsf{Disallowed},\;
    \mathsf{Rejected}\,\}.
\]
\begin{itemize}[leftmargin=*]
  \item $\mathsf{Obligated}(a)$:
    action $a$ must be taken.
  \item $\mathsf{Allowed}(a)$:
    action $a$ may be taken.
  \item $\mathsf{Disallowed}(a)$:
    action $a$ is not licensed by the ruleset.
    This is the default---actions are disallowed
    unless explicitly allowed or obligated.
  \item $\mathsf{Rejected}(a)$:
    action $a$ is actively ruled out
    (e.g., contraindicated).
\end{itemize}

\subsection{Conflicting verdict pairs}
\label{sec:conflicting-pairs}
Two verdicts on the same action are \emph{conflicting}
iff they form one of the following pairs:
\begin{itemize}[leftmargin=*]
  \item $\mathsf{Obligated}(a)$ and $\mathsf{Rejected}(a)$,
  \item $\mathsf{Allowed}(a)$ and $\mathsf{Rejected}(a)$.
\end{itemize}
All other verdict combinations on the same action
are non-conflicting and may coexist.
This definition is referenced by
the specificity ordering (Section~\ref{sec:specificity})
and the invariants (Section~\ref{sec:invariants}).

\subsection{Rules (hyperedges)}
\label{sec:rules}
A rule pairs a finite set of premises with a verdict:
\[
\mathsf{Rule} \equiv
  \bigl(\mathsf{premises} : \mathcal{P}_f(\mathsf{Fact})\bigr)
  \times
  \bigl(\mathsf{out} : \mathsf{Verdict}(\mathsf{Action})\bigr).
\]
Written as:
$\{p_1,\dots,p_k\} \rightarrow v(a)$.
Each rule maps one premise set to one verdict on one action.

\subsection{Action algebra interfaces}
\label{sec:action-algebra}
Two predicates capture clinical relationships between actions.
Their signatures are declared in the Lean library;
their concrete content comes from versioned data artifacts.

\paragraph{Incompatibility.}
$\mathsf{Incompatible} :
  \mathsf{Action} \to \mathsf{Action} \to \mathsf{Prop}.$\\
Actions $a$ and $b$ cannot both be executed
in the same plan instance.
Actions are considered compatible by default;
only explicit incompatibility entries restrict them.
Content is supplied via a versioned incompatibility table.

\paragraph{Infeasibility.}
$\mathsf{Infeasible} :
  \mathsf{Action} \to \mathcal{P}_f(\mathsf{Fact})
  \to \mathsf{Prop}.$\\
Action $a$ cannot be implemented when facts $F$
are present in the patient's fact set.
An infeasibility entry applies when its fact conditions
are a subset of the patient's fact set,
consistent with the subset-based matching
used throughout the system.
Content is supplied via a versioned infeasibility table
that encodes conditions under which an action
is not possible (e.g., contraindicated,
physically impossible at the modeled abstraction level).
An action is considered feasible by default;
only explicit infeasibility entries restrict it.

\subsection{Mutual exclusion groups}
\label{sec:exclusion-groups}
Certain facts are clinically impossible to hold simultaneously.
For example, a gestational age cannot be both
$\texttt{GA\_<34w}$ and $\texttt{GA\_\ensuremath{\ge}34w}$.
These constraints are encoded as \emph{mutual exclusion groups}:
\[
\mathsf{MutuallyExclusive} :
  \mathcal{P}_f(\mathsf{Fact}) \to \mathsf{Prop}.
\]
A group $\{f_1, \dots, f_n\}$ declares that
at most one of $f_1, \dots, f_n$ may appear
in any valid fact set.
A fact set $F$ is \emph{valid} iff
for every exclusion group $G$,
$|F \cap G| \le 1$.

Exclusion groups serve two purposes:
\begin{itemize}[leftmargin=*]
  \item \textbf{Proof filtering.}
    When proving invariants over all possible fact sets,
    Lean restricts to valid fact sets.
    This eliminates spurious contradictions
    between rules whose premises
    require mutually exclusive facts.
  \item \textbf{Runtime filtering.}
    The same checker validates
    ontology-produced fact sets at runtime,
    catching upstream errors before they reach
    $\mathsf{Derive}$.
\end{itemize}

Exclusion groups are versioned data artifacts
on equal footing with the incompatibility
and infeasibility tables.
They are defined once in the Lean library
as both a $\mathsf{Prop}$-level predicate
(for proofs) and a $\mathsf{Bool}$-level checker
(for executable filtering),
ensuring a single shared mechanism
across both verification paths.

%% ============================================================
\section{Derivation}
\label{sec:derivation}
%% ============================================================

This section defines the operational semantics of the verifier.
These are definitions in the Lean sense:
they give the types their meaning.

\subsection{Rule firing}
A rule $r = (P \rightarrow v(a))$ \emph{fires} iff
$P \subseteq F$.
Firing is purely set-based.

\subsection{Specificity ordering}
\label{sec:specificity}
When multiple fired rules target the same action
with conflicting verdicts
(as defined in Section~\ref{sec:conflicting-pairs}),
the most specific rule takes priority.

A rule $r_2$ is \emph{more specific} than $r_1$
(written $r_1 \prec r_2$)
iff $P_{r_1} \subset P_{r_2}$
(strict subset of premises).

A fired rule $r_1$ targeting action $a$ is \emph{shadowed}
if there exists a fired rule $r_2$ such that:
\begin{enumerate}[leftmargin=*]
  \item $r_2$ also fires ($P_{r_2} \subseteq F$),
  \item $r_2$ targets the same action $a$,
  \item $r_1 \prec r_2$
    ($r_2$ has a strict superset of $r_1$'s premises),
  \item $r_1$ and $r_2$ have conflicting verdicts
    on action $a$.
\end{enumerate}
Shadowed rules do not contribute
to the derived verdict set.

Specificity can only resolve conflicts
where one premise set is a subset of the other.
When premises are independent
(neither is a subset of the other),
specificity does not apply
and the conflict must be resolved
through the authoring contract
(Section~\ref{sec:authoring}).

\subsection{Deriving verdicts}
Let $R$ be the ruleset and $F$ the runtime fact set.
\begin{align*}
\mathsf{Fired}(R,F)
  &= \{\, r \in R \mid P_r \subseteq F \,\}
\\[6pt]
\mathsf{Shadowed}(R,F)
  &= \bigl\{\, r_1 \in \mathsf{Fired}(R,F)
  \;\bigm|\;
  \exists\, r_2 \in \mathsf{Fired}(R,F) \text{ s.t.}
\\
  &\qquad
  \mathsf{sameAction}(r_1, r_2)
  \;\wedge\;
  P_{r_1} \subset P_{r_2}
  \;\wedge\;
  \mathsf{conflicting}(r_1, r_2)
  \,\bigr\}
\\[6pt]
\mathsf{Derive}(R,F)
  &= \bigl\{\, v(a)
  \;\bigm|\;
  (P \rightarrow v(a))
    \in \mathsf{Fired}(R,F)
    \setminus \mathsf{Shadowed}(R,F)
  \,\bigr\}
\end{align*}

Where $\mathsf{conflicting}(r_1, r_2)$ holds iff
$r_1$ and $r_2$ produce a conflicting verdict pair
on the same action
(Section~\ref{sec:conflicting-pairs}).

Two properties hold by construction:
\begin{itemize}[leftmargin=*]
  \item \textbf{Determinism.}
    $\mathsf{Derive}(R,F)$ is a pure function of $(R,F)$.
  \item \textbf{Specificity soundness.}
    A verdict appears in $\mathsf{Derive}$
    only if its rule fires
    and is not shadowed by a more specific rule
    with a conflicting verdict on the same action.
\end{itemize}

\subsection{Action acceptance}
Given a proposed action $a^\star$:
\begin{itemize}[leftmargin=*]
  \item \textbf{Accept} if
    $\mathsf{Obligated}(a^\star) \in \mathsf{Derive}(R,F)$,
    or $\mathsf{Allowed}(a^\star) \in \mathsf{Derive}(R,F)$
    with no rejection.
  \item \textbf{Reject} otherwise.
\end{itemize}

\subsection{Complexity}
Premise matching is
$O(|R| \cdot \overline{|P|})$.\\
With a fact-to-rule index, candidate sets are small
and runtime cost is effectively constant per case.

%% ============================================================
\section{System Invariants}
\label{sec:invariants}
%% ============================================================

Lean proves that ruleset $R$ satisfies three properties
over the specificity-aware $\mathsf{Derive}$,
quantified over all \emph{valid} fact sets
(those respecting mutual exclusion groups,
Section~\ref{sec:exclusion-groups}).
These are proven once per ruleset version at build time.
If any fails, the version is rejected.

\subsection{No contradictory verdicts}
\label{sec:no-contradiction}
For all valid $F$ and $a$,
letting $D = \mathsf{Derive}(R,F)$:
\begin{align}
  &\neg\bigl(
    \mathsf{Obligated}(a) \in D
    \;\wedge\;
    \mathsf{Rejected}(a) \in D
  \bigr)
  \label{eq:contra-obl-rej} \\[4pt]
  &\neg\bigl(
    \mathsf{Allowed}(a) \in D
    \;\wedge\;
    \mathsf{Rejected}(a) \in D
  \bigr)
  \label{eq:contra-all-rej}
\end{align}

\subsection{No incompatible obligations}
\label{sec:no-incompat-obl}
For all valid $F$:
\begin{equation}
  \neg\exists\, a,b,\quad
  \mathsf{Obligated}(a) \in D
  \;\wedge\;
  \mathsf{Obligated}(b) \in D
  \;\wedge\;
  \mathsf{Incompatible}(a,b)
  \label{eq:no-incompat}
\end{equation}

\subsection{Ought implies can}
\label{sec:ought-implies-can}
For all valid $F$ and $a$:
\begin{equation}
  \mathsf{Obligated}(a) \in D
  \;\Rightarrow\;
  \neg\,\mathsf{Infeasible}(a,F)
  \label{eq:ought-can}
\end{equation}
An action may only be obligated
if the infeasibility table does not prohibit it
under the given facts.
Actions are feasible by default;
only explicit infeasibility entries restrict them.

\subsection{Role of specificity in invariant checking}
Specificity ordering reduces the burden on invariant proofs
by eliminating most contradictions
before they reach the checker.
Two rules with a subset relationship on premises
are resolved by specificity within $\mathsf{Derive}$;
Lean only needs to verify the invariants
for rule pairs with independent premises
(neither is a subset of the other).

Mutual exclusion groups further reduce the proof space
by eliminating fact sets that contain
clinically impossible combinations,
preventing spurious invariant violations
between rules whose premises
can never co-fire in practice.

%% ============================================================
\section{Authoring Contract}
\label{sec:authoring}
%% ============================================================

The authoring contract defines how new clinical knowledge
enters the system while preserving coherence at every step.
This is a core layer of the system,
not an implementation convenience.

\subsection{Principle}
Clinicians write simple positive rules
that mirror clinical guidelines.
No negation tokens, guard conditions,
or awareness of other rules is required.
The clinician expresses what they know;
the system determines whether it is globally consistent.

\subsection{Three entry paths}
\label{sec:entry-paths}
When a clinician submits a new rule,
exactly one of three things happens:

\paragraph{Path 1: Clean entry.}
The new rule does not conflict with any existing rule
under any valid fact set.
The build passes.
The rule enters the ruleset directly.

\paragraph{Path 2: Specificity resolution.}
The new rule conflicts with an existing rule,
but a more specific rule already exists
(or the new rule itself is more specific)
whose premises are a superset of both conflicting rules.
Specificity ordering within $\mathsf{Derive}$
shadows the less specific rule.
The build passes without human intervention.

\paragraph{Path 3: Guided resolution.}
The new rule conflicts with an existing rule,
the premises are independent
(neither is a subset of the other),
and no existing specific rule resolves the overlap.
The build fails.
The new rule is \emph{held}---not permanently rejected,
but not yet added to the shipped ruleset.
The system surfaces the conflict
as a clinical question
(Section~\ref{sec:conflict-surfacing}).
Once the clinician answers,
the held rule and the resolution rule
enter the ruleset together.
The build re-runs over the complete ruleset
and must pass all three invariants.

Note: if the conflicting rules' premises
contain mutually exclusive facts,
no valid fact set can satisfy both simultaneously.
In this case the conflict is spurious
and Path~1 applies---the build passes
with no resolution needed.

\subsection{Conflict surfacing}
\label{sec:conflict-surfacing}
When Path~3 is triggered,
the system constructs the hypothetical fact set
$P_1 \cup P_2$ (the union of both rules' premises)
and presents the conflict
as a structured clinical question:

\begin{quote}\small
\textbf{Scenario:}
A patient has [premises of rule~1] \textbf{and} [premises of rule~2].\\
Rule~$X$ says: [verdict~1].
Rule~$Y$ says: [verdict~2].\\[4pt]
\textbf{What should happen for this patient?}\\
(a) [Verdict~1 applies to this combination]\\
(b) [Verdict~2 applies to this combination]\\
(c) Escalate to specialist
\end{quote}

\subsection{Option generation}
\label{sec:option-generation}
The three base options are derived mechanically
from the conflict structure alone,
with no clinical knowledge or ontology lookup required.
Every conflict has the same shape:
Rule~A says verdict~$v_1$ on action $a$,
Rule~B says verdict~$v_2$ on action $a$,
and $v_1$ and $v_2$ are a conflicting pair
(Section~\ref{sec:conflicting-pairs}).

\begin{itemize}[leftmargin=*]
  \item \textbf{Option (a):}
    Rule~A's verdict applies to the overlap.
    Encoded as:
    $P_A \cup P_B \rightarrow v_1(a)$.
  \item \textbf{Option (b):}
    Rule~B's verdict applies to the overlap.
    Encoded as:
    $P_A \cup P_B \rightarrow v_2(a)$.
  \item \textbf{Option (c):}
    Escalate.
    Encoded as:
    $P_A \cup P_B \rightarrow
      \mathsf{Obligated}(\mathsf{Escalate}.\mathit{Specialist})$.
\end{itemize}

These three options are always available.
If the action ontology supports subtypes
(e.g., \texttt{Deliver.Cesarean} as a subtype
of \texttt{Deliver}),
the system may present additional refined options.
Such enhanced options depend on ontology knowledge
and are not guaranteed to be available.

In all cases, the chosen option produces a rule
whose premises are $P_A \cup P_B$---a strict superset
of both conflicting rules' premises.
This ensures that specificity ordering
will shadow the original conflict going forward.

\subsection{Encoding genuine uncertainty}
When the clinician selects option~(c),
the system encodes an obligation to escalate.
The conflict resolves not by choosing a side
but by acknowledging that the combination
exceeds guideline coverage
and must be routed to a specialist.
Genuine clinical uncertainty does not break the model;
it means the action is escalation rather than treatment.

\subsection{Coherence guarantee}
At every point in time,
the shipped ruleset passes all three invariants.
A conflicting rule is held during resolution
and never enters the shipped ruleset
until its resolution rule accompanies it
and the combined ruleset passes the build.
No incoherent ruleset exists in production.

The promotion policy (Section~\ref{sec:promotion-policy})
enforces this: only a full proof certificate
can promote a ruleset to the active runtime.

%% ============================================================
\section{Implementation Notes}
\label{sec:impl}
%% ============================================================

\subsection{Ruleset as versioned data}
\begin{enumerate}[leftmargin=*]
  \item Maintain hyperedges as a versioned data artifact.
  \item Maintain $\mathsf{Incompatible}$, $\mathsf{Infeasible}$,
        and $\mathsf{MutuallyExclusive}$
        as versioned data.
  \item In CI/build, load into Lean and run invariant proofs
        over the specificity-aware $\mathsf{Derive}$,
        restricted to valid fact sets.
  \item If a proof fails,
        hold the new rule and surface the conflict
        via the authoring contract.
  \item Once resolved, add the held rule
        and the resolution rule together,
        re-run the build, and ship
        only upon successful proof certificate.
\end{enumerate}

\subsection{Advisory check}
\label{sec:advisory-check}
During rule authoring,
a fast advisory check tests the new rule
against premise-derived fact combinations
filtered through the mutual exclusion checker.
This provides rapid feedback to clinicians
but does not constitute a proof:
it tests only a subset of fact combinations,
not all valid fact sets.
The advisory check is untrusted
and cannot promote a ruleset to the active runtime.

\subsection{Certificates}
\label{sec:certificates}
An acceptance certificate includes:
the proposed action $a^\star$,
the fact set hash,
the identifiers of fired (unshadowed) rules
that justify the verdict,
and a ruleset version identifier.
The certificate is an auditable runtime trace,
not a Lean proof.

A \emph{proof certificate} is distinct:
it is the successful compilation
of all three invariant theorems by Lean's kernel,
confirming that the invariants hold universally
across all valid fact sets.
Only a proof certificate authorizes
promotion to the active runtime.

\subsection{Proof automation}
As the ruleset grows,
tactic scripts and metaprograms
construct proofs of the three invariants more efficiently.
Incremental checking means a new rule
is checked against existing rules for co-firing violations,
not the entire ruleset from scratch.
Specificity further reduces the proof burden
by resolving subset-related conflicts within $\mathsf{Derive}$,
and mutual exclusion groups eliminate
clinically impossible fact sets from the proof space,
so Lean only needs to verify invariants
for rule pairs with independent premises
over valid fact combinations.

%% ============================================================
\appendix
\section{Formal Reference}
\label{sec:formal}
%% ============================================================

\subsection{Types}
\begin{itemize}[leftmargin=*]
  \item $\mathsf{Fact} : \mathsf{Type}$
  \item $\mathsf{Action} : \mathsf{Type}$
    \quad (includes escalation actions)
  \item $\mathsf{Verdict} \in
    \{\mathsf{Obligated},\,
      \mathsf{Allowed},\,
      \mathsf{Disallowed},\,
      \mathsf{Rejected}\}$
  \item $\mathsf{Rule} \equiv
    \mathcal{P}_f(\mathsf{Fact})
    \times \mathsf{Verdict}(\mathsf{Action})$
  \item $\mathsf{Incompatible} :
    \mathsf{Action} \to \mathsf{Action} \to \mathsf{Prop}$
  \item $\mathsf{Infeasible} :
    \mathsf{Action} \to \mathcal{P}_f(\mathsf{Fact})
    \to \mathsf{Prop}$
  \item $\mathsf{MutuallyExclusive} :
    \mathcal{P}_f(\mathsf{Fact}) \to \mathsf{Prop}$
\end{itemize}

\subsection{Fact set validity}
A fact set $F$ is \emph{valid} iff
for every exclusion group $G$
where $\mathsf{MutuallyExclusive}(G)$ holds:
$|F \cap G| \le 1$.

\subsection{Conflicting verdict pairs}
Two verdicts on the same action $a$ conflict iff they are:
\begin{itemize}[leftmargin=*]
  \item $(\mathsf{Obligated}(a),\, \mathsf{Rejected}(a))$
  \item $(\mathsf{Allowed}(a),\, \mathsf{Rejected}(a))$
\end{itemize}

\subsection{Derivation with specificity}
\begin{align*}
  \mathsf{Fired}(R,F)
    &= \{\, r \in R \mid P_r \subseteq F \,\}
  \\[6pt]
  \mathsf{Shadowed}(R,F)
    &= \bigl\{\, r_1 \in \mathsf{Fired}(R,F)
    \;\bigm|\;
    \exists\, r_2 \in \mathsf{Fired}(R,F) \text{ s.t.}
  \\
    &\qquad
    \mathsf{sameAction}(r_1, r_2)
    \;\wedge\;
    P_{r_1} \subset P_{r_2}
    \;\wedge\;
    \mathsf{conflicting}(r_1, r_2)
    \,\bigr\}
  \\[6pt]
  \mathsf{Derive}(R,F)
    &= \bigl\{\, v(a)
    \;\bigm|\;
    (P \to v(a))
      \in \mathsf{Fired}(R,F)
        \setminus \mathsf{Shadowed}(R,F)
    \,\bigr\}
\end{align*}

\subsection{Invariants}
For all valid $F$, letting $D = \mathsf{Derive}(R,F)$:
\begin{enumerate}[leftmargin=*]
  \item $\forall a:\;
    \neg(\mathsf{Obligated}(a) \in D
      \wedge \mathsf{Rejected}(a) \in D)$
    \;\;and\;\;
    $\neg(\mathsf{Allowed}(a) \in D
      \wedge \mathsf{Rejected}(a) \in D)$

  \item $\neg\exists\, a,b:\;
    \mathsf{Obligated}(a) \in D
    \wedge \mathsf{Obligated}(b) \in D
    \wedge \mathsf{Incompatible}(a,b)$

  \item $\forall a:\;
    \mathsf{Obligated}(a) \in D
    \Rightarrow \neg\,\mathsf{Infeasible}(a,F)$
\end{enumerate}

\end{document}