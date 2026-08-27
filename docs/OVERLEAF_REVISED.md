\documentclass[11pt]{article}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb}
\usepackage{booktabs}
\usepackage{hyperref}
\usepackage{enumitem}
\usepackage{microtype}

\title{MatCli: A Verified Checker for Finite Rule Systems\\
\large Vocabulary, Derivation, Contract, and Mechanical Proof}
\author{\url{https://github.com/jackyang25/MatCli}}
\date{}

\begin{document}
\maketitle

\begin{abstract}
MatCli is a Lean~4 package that mechanically verifies one closed, finite rule
system. A \emph{bundle} declares a finite fact universe, an action universe,
rules, fact exclusion groups, action incompatibilities, and infeasibility
conditions. A rule pairs a premise set with one verdict on one action; a more
specific rule shadows a conflicting general one. MatCli checks every
admissible fact state in the declared universe---it does not sample---and
returns one report covering structural well-formedness and three safety
requirements: no contradictory verdicts, no incompatible obligations, and no
obligation of an infeasible action. One theorem proves the report's pass flag
\emph{equivalent} to the contract, so the checker admits neither false passes
nor false failures. A second proof chain establishes that every returned
finding describes a real violation.
\end{abstract}

%% ============================================================
\section{Scope}
\label{sec:scope}
%% ============================================================

MatCli answers one question about a body of rules, before those rules are
used:

\begin{quote}
Can this rule system, on any state of the world it admits, tell a consumer to
do something contradictory, mutually exclusive, or impossible?
\end{quote}

The answer is exhaustive over the declared domain and mechanical: a passing
report is equivalent to a proposition Lean's kernel has checked
(Section~\ref{sec:main-theorem}). It concerns \emph{internal coherence of the
declared model}, not the world. Section~\ref{sec:boundary} is the single
authority on what a passing report does not imply.

The kernel is parametric in the fact and action types and imports no domain
data, no JSON, and no filesystem code. Fitting it to a subject area is a
separate concern, documented in the repository's domain-integration guide.

\subsection{How to read this document}

Each section covers one orthogonal concern, in dependency order. No definition
appears twice.

\begin{table}[h]
\centering
\begin{tabular}{@{}rll@{}}
\toprule
\S & Concern & Question answered \\
\midrule
\ref{sec:terms}     & Terminology & Which word means what \\
\ref{sec:vocabulary}& Vocabulary  & What can be named \\
\ref{sec:bundle}    & Bundle      & What a particular system declares \\
\ref{sec:derivation}& Derivation  & What follows from one state \\
\ref{sec:contract}  & Contract    & What must hold, everywhere \\
\ref{sec:checker}   & Checker     & How it is established \\
\ref{sec:findings}  & Findings    & What a failure hands back \\
\ref{sec:artifacts} & Artifacts   & How it is packaged and run \\
\ref{sec:runtime}   & Runtime use & What a consumer may do next \\
\ref{sec:boundary}  & Boundary    & What is \emph{not} claimed \\
\bottomrule
\end{tabular}
\end{table}

%% ============================================================
\section{Terminology}
\label{sec:terms}
%% ============================================================

Every term below is used in exactly one sense throughout. The last column
lists wordings that are \emph{not} used, because they name something else or
nothing at all.

\begin{table}[h]
\centering\small
\begin{tabular}{@{}p{0.18\textwidth}p{0.39\textwidth}p{0.17\textwidth}p{0.17\textwidth}@{}}
\toprule
Term & Meaning & Lean name & Not used \\
\midrule
fact state &
  A set of facts describing one situation &
  \texttt{FactSet} &
  ``fact set $F$'' \\
premise set &
  The facts one rule requires &
  \texttt{rule.premises} &
  --- \\
declared universe &
  The finite facts and actions a bundle names &
  \texttt{declaredFacts}, \texttt{declaredActions} &
  ``ontology'' \\
admissible &
  Inside the declared universe \emph{and} respecting every exclusion group &
  \texttt{Bundle.Admissible} &
  ``valid fact set'' \\
exclusion group &
  Facts of which at most one may hold at once &
  \texttt{exclusionGroups} &
  ``mutual exclusion group'' \\
ruleset &
  The rules of a bundle, and only those &
  \texttt{bundle.rules} &
  --- \\
bundle &
  The complete verification input: six fields &
  \texttt{Verification.Bundle} &
  ``ruleset'' (for the whole) \\
shadowed &
  Suppressed by a more specific conflicting rule &
  \texttt{Shadowed} &
  ``overridden'' \\
safety requirement &
  One of the three per-state properties of \S\ref{sec:contract} &
  \texttt{StateSafety} &
  ``invariant'' \\
contract &
  Well-formedness \emph{and} safety at every admissible state &
  \texttt{ContractHolds} &
  ``authoring contract'' \\
report &
  The value \texttt{verify} returns &
  \texttt{Report} &
  ``proof certificate'' \\
finding &
  One typed witness of one violation &
  \texttt{Finding} &
  ``error message'' \\
\bottomrule
\end{tabular}
\end{table}

Two distinctions carry most of the precision that follows. Rules are one of a
bundle's six fields, so ``the bundle'' means all six and ``the ruleset'' means
rules alone; the contract is a property of a bundle, never of a ruleset. And
the \emph{contract} is a proposition while the \emph{report} is a data value:
they are distinct objects, joined by exactly one theorem
(Section~\ref{sec:main-theorem}) and by nothing else.

%% ============================================================
\section{Vocabulary}
\label{sec:vocabulary}
%% ============================================================

Vocabulary fixes what can be \emph{named}. It says nothing about what is true
or what happens.

\subsection{Facts and actions}

$\mathsf{Fact}$ and $\mathsf{Action}$ are opaque type parameters. The kernel
never inspects their structure, so any finite naming scheme works; the JSON
adapter instantiates both as $\mathsf{String}$. A fact state is represented as
a list but carries \emph{set} semantics: membership and subset are the only
operations used, so order and duplicates never change meaning.

\subsection{Verdicts}

A verdict is one judgment about one action, drawn from a fixed vocabulary:
\[
\mathsf{Verdict} \in
\{\,\mathsf{Obligated},\;
    \mathsf{Allowed},\;
    \mathsf{Disallowed},\;
    \mathsf{Rejected}\,\}
\]
For an action $a$, in the same order: $\mathsf{Obligated}(a)$ means $a$ must be
taken; $\mathsf{Allowed}(a)$ that it may be taken; $\mathsf{Disallowed}(a)$
that it is not licensed; $\mathsf{Rejected}(a)$ that it is ruled out.

\paragraph{$\mathsf{Disallowed}$ is inert.}
It participates in no conflict and no safety requirement. A bundle deriving
both $\mathsf{Obligated}(a)$ and $\mathsf{Disallowed}(a)$ in one state passes
verification. It is a verdict a rule may state and a consumer may read; the
kernel attaches no meaning to it.

Absence is likewise not a verdict. If no rule licenses $a$, no verdict on $a$
is derived, which is different from deriving $\mathsf{Disallowed}(a)$. A
consumer must not conflate the two.

\subsection{Conflicting verdicts}
\label{sec:conflicting}

Two verdicts on the \emph{same} action conflict exactly when they form one of
these pairs:
\[
\bigl(\mathsf{Obligated}(a),\,\mathsf{Rejected}(a)\bigr)
\qquad
\bigl(\mathsf{Allowed}(a),\,\mathsf{Rejected}(a)\bigr)
\]
The relation is symmetric. Everything else coexists, including
$\mathsf{Obligated}(a)$ with $\mathsf{Allowed}(a)$, and any pair on different
actions. This definition is reused by shadowing
(Section~\ref{sec:shadowing}) and by the no-contradiction requirement
(Section~\ref{sec:contract}).

\subsection{Rules}
\label{sec:rules}

A rule (a hyperedge, in graph terms) pairs a premise set with one verdict and
carries its own provenance:
\[
\mathsf{Rule} \;\equiv\;
\bigl(
  \mathsf{id},\;
  \mathsf{source},\;
  \mathsf{premises} : \mathcal{P}_f(\mathsf{Fact}),\;
  \mathsf{out} : \mathsf{Verdict}(\mathsf{Action})
\bigr)
\]
written $\{p_1,\dots,p_k\} \rightarrow v(a)$ when provenance is not at issue.

One rule states one verdict on one action; to say two things, write two rules.
Identifier and source are part of the semantic value, not adapter decoration:
findings quote them, so every reported violation names the rules responsible.

%% ============================================================
\section{The Bundle}
\label{sec:bundle}
%% ============================================================

A bundle is the sole input to verification. Executable checks and logical
definitions consume the same value, so there is no second model to keep in
agreement:
\[
\mathsf{Bundle} \equiv
\bigl(
  \mathsf{declaredFacts},\;
  \mathsf{declaredActions},\;
  \mathsf{rules},\;
  \mathsf{constraints},\;
  \mathsf{incompatibilities},\;
  \mathsf{infeasibilities}
\bigr)
\]

The first three fix the universe and the policy. The last three are
\emph{declared assumptions} about the domain: MatCli checks that they refer
only to declared names and are applied consistently, and cannot check whether
they are true of the world.

\subsection{Exclusion groups and admissible states}
\label{sec:admissible}

An exclusion group is a set of facts of which at most one may hold at once,
such as two disjoint amount bands. A fact state is \textbf{admissible} when
every fact in it is declared \emph{and} every exclusion group is respected.

Both halves matter and are easy to conflate. Admissibility is the quantified
domain of the entire contract: the safety requirements are asserted at
admissible states and nowhere else. Exclusion groups therefore \emph{shrink
what must be proved}; they are not a fourth thing that gets checked.

\paragraph{Example.}
The repository's sample bundle declares four facts
(\texttt{Amount.Low}, \texttt{Amount.High}, \texttt{Request.Verified},
\texttt{Request.Flagged}) and one exclusion group
$\{\texttt{Amount.Low}, \texttt{Amount.High}\}$. Four facts give $2^4 = 16$
candidate states; the group removes the four containing both amount bands,
leaving \textbf{12} admissible states. The verifier reports that count.

\subsection{Incompatibility and infeasibility}

An \textbf{incompatibility} entry is an unordered pair of actions that may
never both be obligated in one state. An \textbf{infeasibility} entry pairs an
action with a set of facts, and applies in a state when those facts are a
\emph{subset} of it---the same subset-matching used for rule premises.

Both default to permissive: actions are compatible and feasible unless an
entry says otherwise.

%% ============================================================
\section{Derivation}
\label{sec:derivation}
%% ============================================================

Derivation gives the vocabulary operational meaning: which verdicts follow
from one fact state. It is a pure function of the ruleset and the state.

\subsection{Firing and shadowing}
\label{sec:shadowing}

A rule \emph{fires} in state $F$ when $P_r \subseteq F$. Matching is purely
set-based: no negation tokens, guards, priorities, or ordering.

Rule $r_2$ is \textbf{more specific} than $r_1$ when
$P_{r_1} \subseteq P_{r_2}$ and $P_{r_2} \not\subseteq P_{r_1}$. Specificity
concerns premises only; it does not count facts and does not look at verdicts.

A fired rule $r_1$ is \textbf{shadowed} in $F$ when some rule $r_2$ of the
same ruleset satisfies all four conditions:
\begin{enumerate}[leftmargin=*,nosep]
  \item $r_2$ fires in $F$;
  \item $r_2$ targets the same action as $r_1$;
  \item $r_2$ is more specific than $r_1$;
  \item their verdicts conflict (Section~\ref{sec:conflicting}).
\end{enumerate}
Shadowed rules contribute nothing to the derived verdicts.

\subsection{Derived verdicts}

Let $R$ be the ruleset and $F$ a fact state.
\begin{align*}
\mathsf{Fired}(R,F)
  &= \{\, r \in R \mid P_r \subseteq F \,\}
\\[4pt]
\mathsf{Shadowed}(R,F)
  &= \bigl\{\, r_1 \in \mathsf{Fired}(R,F)
  \;\bigm|\;
  \exists\, r_2 \in \mathsf{Fired}(R,F):
\\
  &\qquad
  \mathsf{sameAction}(r_1,r_2)
  \;\wedge\;
  P_{r_1} \subset P_{r_2}
  \;\wedge\;
  \mathsf{conflicting}(r_1,r_2)
  \,\bigr\}
\\[4pt]
\mathsf{Derive}(R,F)
  &= \bigl\{\, r.\mathsf{out}
  \;\bigm|\;
  r \in \mathsf{Fired}(R,F) \setminus \mathsf{Shadowed}(R,F)
  \,\bigr\}
\end{align*}

$\mathsf{Derive}$ exists in two forms the proofs keep in agreement: a logical
predicate used to state the contract, and an executable list function used by
the checker and available to consumers at runtime
(Section~\ref{sec:runtime}).

\subsection{Three consequences}

Each of the following is a common misreading of the definition above.

\paragraph{Agreement does not shadow.}
Condition~4 requires a conflict. A more specific rule that \emph{agrees} with
a general one---or merely differs without conflicting, such as
$\mathsf{Rejected}$ against $\mathsf{Rejected}$---leaves the general rule
active.

\paragraph{Independent premises cannot be shadowed.}
If neither premise set is a subset of the other, condition~3 fails and
specificity has no effect. Such a conflict is a real contract violation and
must be fixed by editing the ruleset (Section~\ref{sec:resolving}).

\paragraph{Shadowing is one pass, not a fixpoint.}
Condition~1 asks only that $r_2$ fires, not that $r_2$ survives, so a
shadowed rule can still shadow another. With
$r_1 = \{\texttt{P}\} \rightarrow \mathsf{Allowed}(\texttt{A})$,
$r_2 = \{\texttt{P},\texttt{Q}\} \rightarrow \mathsf{Rejected}(\texttt{A})$,
and
$r_3 = \{\texttt{P},\texttt{Q},\texttt{S}\} \rightarrow \mathsf{Obligated}(\texttt{A})$,
the state $\{\texttt{P},\texttt{Q},\texttt{S}\}$ fires all three: $r_3$
shadows $r_2$, $r_2$ shadows $r_1$, and the derived verdicts are
$\{\mathsf{Obligated}(\texttt{A})\}$ alone. The most specific rule wins
outright; verdicts do not accumulate down a chain.

\subsection{Worked example}
\label{sec:derive-example}

From the repository's sample ruleset, in the state
$\{\texttt{Amount.High},\,\texttt{Request.Flagged}\}$. A fifth rule,
\texttt{EX-0001}, requires \texttt{Request.Verified} and does not fire here:

\begin{center}\small
\begin{tabular}{@{}llll@{}}
\toprule
Rule & Premises & Verdict & Outcome \\
\midrule
\texttt{EX-0002} & \texttt{Amount.High} & $\mathsf{Obligated}(\texttt{Approve})$ & shadowed by \texttt{EX-0005} \\
\texttt{EX-0003} & \texttt{Request.Flagged} & $\mathsf{Rejected}(\texttt{Approve})$ & active \\
\texttt{EX-0004} & \texttt{Amount.High}, \texttt{Request.Flagged} & $\mathsf{Obligated}(\texttt{Escalate})$ & active \\
\texttt{EX-0005} & \texttt{Amount.High}, \texttt{Request.Flagged} & $\mathsf{Rejected}(\texttt{Approve})$ & active \\
\bottomrule
\end{tabular}
\end{center}

\texttt{EX-0005} is more specific than \texttt{EX-0002} and conflicts with it,
so the approve obligation is suppressed. \texttt{EX-0003} is \emph{not}
shadowed: \texttt{EX-0005} agrees with it rather than conflicting, and
\texttt{EX-0002}'s premises are not a superset of \texttt{EX-0003}'s. Derived
verdicts are $\mathsf{Rejected}(\texttt{Approve})$ and
$\mathsf{Obligated}(\texttt{Escalate})$. No contradiction arises.

\subsection{Resolving a reported conflict}
\label{sec:resolving}

Suppose two rules $P_1 \rightarrow v_1(a)$ and $P_2 \rightarrow v_2(a)$ have
conflicting verdicts and independent premises, so neither shadows the other.
Adding a third rule
\[
P_1 \cup P_2 \;\rightarrow\; v(a)
\]
for whichever verdict $v$ the domain intends resolves it. The union is a strict
superset of both, so the new rule shadows whichever original conflicts with
$v$; the other agrees with $v$ and stays active. Either way exactly one verdict
on $a$ survives on the overlap, and the two original rules keep their meaning
on states where only one of them fires.

Section~\ref{sec:findings-example} is a concrete instance, and adding
\[
\{\texttt{Amount.High},\,\texttt{Request.Flagged}\} \;\rightarrow\;
\mathsf{Rejected}(\texttt{Approve})
\]
makes that bundle verify.

Which verdict is correct is a domain judgment. MatCli identifies the exact
state and rules in conflict, and confirms that a proposed resolution removes
the violation without introducing another. It does not choose between
candidate resolutions.

%% ============================================================
\section{The Contract}
\label{sec:contract}
%% ============================================================

The contract is the single proposition MatCli establishes. It has two parts.

\subsection{Well-formedness}

Referential integrity for every declared table: each rule's premises and
action, both actions of each incompatibility pair, each infeasibility entry's
action and facts, and every exclusion group member must be declared in the
bundle's universe.

It is checked first and reported separately, because a bundle that references
undeclared names has no meaningful state space to quantify over.

\subsection{Safety at one state}

At a fact state $F$, with $D$ the derived verdicts:

\begin{align*}
\textbf{No contradictory verdicts.}\quad
&\forall a:\;
  \neg\bigl(\mathsf{Obligated}(a) \in D \wedge \mathsf{Rejected}(a) \in D\bigr)
  \\
&\qquad\wedge\;
  \neg\bigl(\mathsf{Allowed}(a) \in D \wedge \mathsf{Rejected}(a) \in D\bigr)
  \\[6pt]
\textbf{No incompatible obligations.}\quad
&\neg\exists\, a,b:\;
  \mathsf{Obligated}(a) \in D \wedge \mathsf{Obligated}(b) \in D
  \wedge \mathsf{Incompatible}(a,b)
  \\[6pt]
\textbf{Ought implies can.}\quad
&\forall a:\;
  \mathsf{Obligated}(a) \in D
  \;\Rightarrow\;
  \neg\,\mathsf{Infeasible}(a, F)
\end{align*}

Write $\mathsf{Safety}(F)$ for the conjunction of the three.

They are independent. Each rules out a distinct way for a coherent-looking
ruleset to issue unusable instructions: self-contradiction, an unsatisfiable
combination, and an impossible demand.

\subsection{The whole contract}

\[
\mathsf{ContractHolds}
\;\equiv\;
\mathsf{WellFormed}
\;\wedge\;
\forall F.\;\mathsf{Admissible}(F) \Rightarrow \mathsf{Safety}(F)
\]

This is the complete formal claim. Four things are reported---well-formedness
and the three safety requirements---and the contract holds exactly when all
four do.

%% ============================================================
\section{The Checker and Its Theorem}
\label{sec:checker}
%% ============================================================

\subsection{What \texttt{verify} does}

\texttt{verify} takes a bundle and returns one report. In a single pass it
enumerates every subset of the declared facts, discards those violating an
exclusion group, checks well-formedness and then each safety requirement at
every remaining state, and collects typed findings for whatever failed.

The report carries the four check results, the number of admissible states
checked, the findings, the uncapped finding total, and a truncation flag. It
\emph{passes} exactly when all four checks pass.

\subsection{Exhaustive coverage}

There is no sampling, no bound on state size, and no heuristic pruning.

Enumeration produces one canonical list per subset, while a state supplied by
a caller may use any order or repeat facts. The proof closes this gap rather
than assuming it away: every admissible state has a set-equivalent
representative in the enumeration, and admissibility, firing, shadowing,
derivation, and infeasibility are each preserved by set equivalence. Checking
the canonical representatives therefore proves the universally quantified
statement, and order or duplication cannot open a coverage hole.

\subsection{Cost}

Work is exponential in the declared fact universe and quadratic in the
ruleset:
\[
O\bigl(2^{n} \cdot |R|^{2} \cdot \overline{|P|}\bigr)
\]
for $n$ declared facts, $|R|$ rules, and mean premise-set size
$\overline{|P|}$. The $2^{n}$ term is enumeration before exclusion filtering;
the $|R|^{2}$ term is shadowing, which compares each fired rule against every
other. Declaring a fact twice changes no result but doubles the work.

Hence one design rule: \textbf{keep the declared fact universe small}.
Exclusion groups help, because they cut states from the checked set, but they
do not change the exponent. Fact count is what decides whether verification is
tractable.

\subsection{The main theorem}
\label{sec:main-theorem}

\begin{quote}
\texttt{verify\_iff\_contract} :
\[
(\texttt{verify}\;\mathit{bundle}).\mathsf{passed} = \mathsf{true}
  \;\longleftrightarrow\;
  \mathsf{ContractHolds}(\mathit{bundle})
\]
\end{quote}

Each direction earns its keep. \textbf{Forward} rules out false passes: a
passing report cannot coexist with a violation. \textbf{Reverse} rules out
false failures: a correct bundle cannot be rejected. Without the reverse
direction a checker could be trivially sound by rejecting everything.

Callers assume nothing. There is no action-coverage premise, no state-coverage
premise, and no hypothesis that the executable checks agree with the logical
definitions---that agreement is itself proved, for each primitive, in both
directions.

Three further theorems constrain the finding channel:

\begin{quote}
\texttt{finding\_sound} : a finding in the report describes a real violation.\\
\texttt{failed\_has\_finding} : a failing report has at least one finding.\\
\texttt{passed\_iff\_findings\_empty} : passing and an empty finding list are
equivalent.
\end{quote}

Together these rule out the three ways a diagnostic channel normally rots: a
fabricated finding, a failure with no explanation, and a status that drifts
from the evidence.

%% ============================================================
\section{Findings}
\label{sec:findings}
%% ============================================================

A failing report is useful only if it says what went wrong. Findings are typed
witnesses, not strings. Each carries the state, action, rule identifiers and
sources, artifact entry index, and a JSON Pointer path where those apply.
Consumers branch on a stable code (Appendix~\ref{sec:codes}) and read typed
fields; they never parse a message. That is what makes source links, audit
records, interface routing, and localization possible without re-deriving
anything.

Findings are capped at 100 \emph{after} all checks have run. The uncapped
total and an explicit truncation flag are both reported. The cap limits output
volume, never verification coverage.

\subsection{Worked example}
\label{sec:findings-example}

Two rules with independent premises, both about \texttt{Approve}:

\begin{quote}\small
\texttt{R-1}: $\{\texttt{Amount.High}\} \rightarrow \mathsf{Obligated}(\texttt{Approve})$ \quad (source: policy 4.1)\\
\texttt{R-2}: $\{\texttt{Request.Flagged}\} \rightarrow \mathsf{Rejected}(\texttt{Approve})$ \quad (source: policy 9.3)
\end{quote}

Neither premise set is a subset of the other, so neither rule can shadow the
other, and no exclusion group separates the two facts. The state containing
both derives conflicting verdicts:

\begin{quote}\small\ttfamily
PASS well\_formed\\
FAIL no\_contradictory\_verdicts\\
PASS no\_incompatible\_obligations\\
PASS ought\_implies\_can\\
FAIL: checked 4 admissible states (ruleset conflict-demo v1.0).\\
Findings: 1 total, 1 returned.\\
\ \ [contradictory\_verdicts] Action 'Approve' is both obligated and\\
\ \ rejected. state=[Amount.High, Request.Flagged]; rules=R-1, R-2
\end{quote}

No real case is needed to find this: the offending state is constructed during
enumeration and reported as the witness. The JSON form carries the same
content in typed fields, including the pointer and source of each rule
involved:

\begin{quote}\small\ttfamily
"code": "contradictory\_verdicts", "check": "noContradiction",\\
"evidence": \{ "facts": ["Amount.High", "Request.Flagged"],\\
\ \ "action": "Approve", "contradiction": "obligatedRejected",\\
\ \ "positiveRules": [\{"id": "R-1", "pointer": "/rules/0",\\
\ \ \ \ "source": "policy 4.1"\}],\\
\ \ "rejectedRules": [\{"id": "R-2", "pointer": "/rules/1",\\
\ \ \ \ "source": "policy 9.3"\}] \}
\end{quote}

Section~\ref{sec:resolving} shows the fix.

%% ============================================================
\section{Artifacts and Command Line}
\label{sec:artifacts}
%% ============================================================

Everything in this section sits outside the proof boundary and is a projection
of the typed result.

A bundle is supplied either as four versioned JSON files---rules,
incompatibilities, infeasibilities, exclusions---or constructed directly as a
typed Lean value. The JSON path is optional; so is the exclusions file, which
defaults to no groups. The loader accepts artifact schema \texttt{1.0} and
rejects empty or duplicate rule identifiers, so provenance references stay
unambiguous. Each artifact's version, notes, and origin are retained and
reported, and a verified result is bound to its input by a proof that its
report is exactly the report of that bundle---so metadata cannot be attached
to another bundle's outcome.

Bad input is data, not an exception: loading returns a typed error with a
stable code, the responsible artifact, an optional path, and a message
(Appendix~\ref{sec:codes}).

\begin{quote}\small\ttfamily
lake env lean -{}-run VerifyMain.lean -{}- -{}-example\\[4pt]
lake env lean -{}-run VerifyMain.lean -{}- \textbackslash\\
\ \ -{}-rules rules.json -{}-incompat incompatible.json \textbackslash\\
\ \ -{}-infeasible infeasible.json -{}-exclusions fact-exclusions.json
\end{quote}

Adding \texttt{-{}-json} emits the versioned report instead of the text
summary. Consumers should branch on its \texttt{schemaVersion}; a breaking
change to the report shape takes a new version. Exit codes distinguish the
outcomes a pipeline cares about:

\begin{center}\small
\begin{tabular}{@{}cl@{}}
\toprule
Code & Meaning \\
\midrule
0 & contract verified \\
1 & well-formed bundle, safety requirement failed \\
2 & invalid arguments \\
3 & load failure, well-formedness failure, or internal error \\
\bottomrule
\end{tabular}
\end{center}

%% ============================================================
\section{Using a Verified Bundle}
\label{sec:runtime}
%% ============================================================

Verification is about a bundle, not a case. A consumer holding a verified
bundle may then evaluate individual fact states against it with the executable
derivation. Two obligations fall on the consumer, and MatCli cannot discharge
either.

\paragraph{The adapter must produce admissible states.}
Whatever converts external records into fact states must confirm that the
result uses only declared facts and respects every exclusion group---both
checkable with the same predicates the verifier uses. A state that is not
admissible falls outside everything the contract proved, so the adapter must
reject unknown, invalid, or ambiguous input rather than guess.

\paragraph{Acceptance policy belongs to the consumer.}
MatCli derives verdicts; it does not decide what to do with them. Whether an
obligation triggers action automatically, how $\mathsf{Allowed}$ is presented,
and what happens when no verdict is derived are consumer decisions with no
formal content in the kernel. Ranking or selecting among several compatible
actions likewise sits downstream and changes no formal meaning.

Deploy the exact bundle that produced the passing report, and re-verify
whenever any of its six fields changes.

%% ============================================================
\section{Boundary}
\label{sec:boundary}
%% ============================================================

A passing report proves exactly $\mathsf{ContractHolds}$: structurally valid
declarations, and all three safety requirements at every admissible state of
the declared universe. That is the complete current scope. It does not imply
any of the following.

\begin{itemize}[leftmargin=*]
  \item \textbf{Truth of the inputs.} That a declared fact is real, a source
        is authoritative, or an incompatibility or infeasibility entry
        correctly describes the world.
  \item \textbf{Correctness of the rules.} That a rule expresses the policy it
        cites, or expresses it faithfully.
  \item \textbf{Completeness.} That the policy covers every situation, or is
        fit for a particular purpose. Silence is not coverage.
  \item \textbf{Reachability or liveness.} That any rule ever fires, that
        rules are non-redundant, or that a useful verdict is ever derived. A
        bundle with no rules verifies.
  \item \textbf{Anything outside the declared universe.} States with
        undeclared facts, or violating an exclusion group, are outside the
        quantified domain.
  \item \textbf{Anything not in the contract.} Properties
        $\mathsf{ContractHolds}$ does not express are not verified, however
        plausible.
\end{itemize}

Extending the guarantee means extending the contract, the checker, the report,
the findings, and the soundness proof \emph{together}. That coupling is
deliberate: it stops a loader or interface feature from quietly becoming an
unproved claim.

%% ============================================================
\appendix
\section{Stable Codes}
\label{sec:codes}
%% ============================================================

Findings, by the check that produced them:

\begin{center}\small
\begin{tabular}{@{}lll@{}}
\toprule
Code & Check & Primary evidence \\
\midrule
\texttt{undeclared\_rule\_fact} & wellFormed & fact, rule \\
\texttt{undeclared\_rule\_action} & wellFormed & action, rule \\
\texttt{undeclared\_incompatibility\_action} & wellFormed & action, pair, entry \\
\texttt{undeclared\_infeasibility\_fact} & wellFormed & fact, action, entry \\
\texttt{undeclared\_infeasibility\_action} & wellFormed & action, entry \\
\texttt{undeclared\_exclusion\_fact} & wellFormed & fact, group, entry \\
\texttt{contradictory\_verdicts} & noContradiction & state, action, rules \\
\texttt{incompatible\_obligations} & noIncompatibleObligations & state, actions, pair \\
\texttt{infeasible\_obligation} & oughtImpliesCan & state, action, entry \\
\texttt{*\_failed} & any & category-level fallback \\
\bottomrule
\end{tabular}
\end{center}

The \texttt{*\_failed} codes are a sound fallback, so no failed check is ever
reported without at least one finding.

Errors, by origin:

\begin{center}\small
\begin{tabular}{@{}ll@{}}
\toprule
Code & Origin \\
\midrule
\texttt{artifact\_read\_error} & loader \\
\texttt{json\_syntax\_error} & loader \\
\texttt{json\_schema\_error} & loader \\
\texttt{unsupported\_artifact\_version} & loader \\
\texttt{artifact\_value\_error} & loader \\
\texttt{invalid\_arguments} & command line \\
\texttt{internal\_error} & command line \\
\bottomrule
\end{tabular}
\end{center}

\end{document}
