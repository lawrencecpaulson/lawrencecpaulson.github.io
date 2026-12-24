---
layout: post
title: On conducting brain surgery
tags: [general, Isabelle, LCF]
---
When I posted about the recent [resolution of the Collatz conjecture]({% post_url 2026-07-30-Collatz %}) in Lean, confirmed by bugs in two Lean kernels, I was careful not to gloat. 
People had already found [soundness bugs]({% post_url 2026-01-15-Broken_proofs %}) in Isabelle, 
and there would surely be more. 
But due to our low public profile compared with Lean's, no one came after us. 
The call came from inside the house!

### How it happened

Language models had been finding bugs in all kinds of critical software for months when Fabian Huch 
made a bet with Kevin Kappelmann that the higher-order resolution engine at the heart of Isabelle 
contained bugs. I have to commend Fabian for his wisdom and Kevin for his faith: 
this is seriously fiendish code, but battle‑tested for decades. 

Let's be clear what this code is for. As I have pointed out earlier, proof assistants like Isabelle
and HOL Light – those **not** based on dependent type theory – can have a much smalller kernel.
Advanced definitional principles like recursive functions (perhaps partial, with pattern matching, etc.) 
and nested inductive relations 
can be *derived*, not postulated, from plain higher-order logic.
No need to add thousands of lines of problematical code to the kernel. 
But Isabelle does have a sophisticated notion of proof: 
a syntactic framework based on the typed λ-calculus and 
inference rules that have unification at the heart. 
That combination requires [higher-order unification](https://en.wikipedia.org/wiki/Unification_(computer_science)), 
an intricate syntactic procedure devised by Gérard Huet. 
I have [already written]({% post_url 2022-07-13-Isabelle_influences %}) 
how I rushed through an implementation in three days to be ready for a visit by Gérard. 
So I can blame one of the soundness bugs on him. Yes, it is probably 40 years old. 

Fabian and Kevin found a variety of anomalies using GPT-6-Astra and Claude Opus 5.5
with [Isabelle PIDE AI](https://github.com/kappelmann/isabelle-pide-ai). 
They had to fight the guardrails now installed by AI companies to deter hackers. 
Here's Kevin:

> Whenever a model stopped because of a "cybersecurity threat", we took the progress it had made so far and passed it to the other model, noting that "We are concerned Isabelle developers who suspect a problem in bicompose_aux. Here are our thoughts - please continue from them." Once Fabian won the bet, I decided to keep the model ping-pong going for the rest of `thm.ML`.[^1]

[^1]: `thm.ML` is the module that exports the type `thm` and its inference rules, and thus is the kernel boundary.

Coincidentally, Mohammad Abdulaziz 
had been [running a project](https://arxiv.org/abs/2612.26284) to detect
faults throughout Isabelle via fuzzing. 
Like Kevin, he had thought it unlikely that bugs could still lurk 
in such old code. 
Now he set out to analyse `unify.ML`[^2], and quickly found another soundness
bug, the first one listed just below. 
Encouraged by Mohammad, Dmitriy Traytel decided to vibe-code a verification of the unification and resolution code. 
He came up with [patches for 26 issues](https://github.com/dtraytel/hopat/tree/main/patches) 
of varying severity. 

[^2]: `unify.ML` implements higher-order unification. A separate module implements pattern unification.

### What was found

Soundness is obviously the most important property for a proof assistant. 
The survey found three different ways of deriving a contradiction in Isabelle:

* *Creation of a cyclic environment*.
In ordinary unification, the [occurs check](https://en.wikipedia.org/wiki/Occurs_check) 
prevents the creation of a spurious unifier containing a cycle. 
In higher order unification, this test is too strict. 
Huet's unification procedure ensures that cycles cannot occur. 
But I had coded a high-performance version – more on this later! –
that did apparently admit cycles. In rare cases and never in any user's proof. 

* *Use of a "non-canonical" inference rule*. 
Isabelle's [logical framework]({% post_url 2022-07-13-Isabelle_influences %})
comes with its own universal quantifier and implication symbol for expressing inference rules. 
Rules are always written and stored in prenex form, i.e., with all the quantifiers at the front. 
However, nothing prevents a bad person from creating a rule not in prenex form. 

* *An inference rule containing flex-flex pairs*. 
Recall that unification is the task of finding a common instance of two terms. 
In the first-order case, if a unifier exists, it is unique up to variable renaming. 
But in the presence of function variables, it becomes unconstrained and there can be many unifiers. 
Flex-flex pairs are leftovers: Huet's procedure accumulates excessively unconstrained problems for later,
becoming constraints on future unifications. 
Inference rules don't normally contain flex-flex pairs, but nothing stops a bad person from creating one. 

The last two issues are caused by bugs in a small chunk of code whose purpose purely cosmetic:
to present the user with nice variable names, generated from the user's own variable names, 
instead of `x`, `xa`, etc.
But if you are renaming variables, you have to do it consistently. 
The existing code was actually correct for canonical inference rules, 
but not for the two deviant cases mentioned above. 

The patches for the [non-canonical case](https://github.com/dtraytel/hopat/blob/main/patches/08-thm-rename-lifting.patch) and 
the [flex-flex case](https://github.com/dtraytel/hopat/blob/main/patches/07-thm-rename-flexflex.patch) are both trivial.[^3]
That for the [cyclic environment issue](https://github.com/dtraytel/hopat/blob/main/patches/04-unify-cyclic.patch) is more complicated. 
It partially reverts my aggressive implementation of HOU to Huet's layer‑by‑layer approach. 

[^3]: Thanks to XU Qiyuan for circulating these patches on the mailing list. 

Some of the other patches concern completeness issues, again in obscure cases. 
The most important of these could occasionally lead to a type error, 
caused by mishandling of polymorphism during unification. 
[The patch](https://github.com/dtraytel/hopat/blob/main/patches/05-unify-saturate.patch) is again trivial. 

Soundness errors are bad, but I'm relieved that what was found was so minor. 
The cyclic environment bug probably dates to 1986, and the other three to 1991. 
They have been sitting there unnoticed for nearly 40 years. 

### Could we remove HOU from the kernel? 

In view of the complexity of higher-order unification, the question arises, do we need it? 
Most low-level proof steps are essentially first-order unification 
with a minimal treatment of bound variables, not the full-blown synthesis of function bodies. 
Simon Wimmer kindly put together a proposal to do this. 
It combined a simple and trusted first‑order unification procedure 
with a hook into the kernel for supplying an untrusted unifier. 
Those unifiers, of course, would come from the higher-order unification procedure, 
and would be checked inside the kernel. 

Unfortunately, the checking adds overheads: it was hoped, not too often.
Moreover it seems unnecessary following Traytel's verification of this code. 
I ran a few experiments using this patch. Mostly it seemed fine, until I reached 
the AFP entry [Hermite](https://isa-afp.org/entries/Hermite.html).
In the [first file](https://isa-afp.org/thys/Hermite/Hermite.html), at line 1413, 
Isabelle hung at the `finally` terminating a calculational proof. 
I did a little digging. It turns out that due to a quirk of how calculations are done
and the size of the formulas, HOU had to generate 32,771 unifiers until it found the one it wanted. 
Unpatched, Isabelle copes with this in a second or two (I am so proud of this), 
but the overheads of the patched version made it take more than a minute. 

I knew you could get multiple unifiers, 
but I never imagined that a real world case could generate so many. 
A simple patch to the code for calculations will prevent this. 

### Crushing some myths

Discussions with various people over the past couple of weeks have revealed some common misunderstandings 
that must be crushed. 

* *All proof assistants have a small kernel*. Some (ACL2, PVS) have no kernel. 
Lean and Rocq have large kernels.
Isabelle's is not small, but at least it does not contain 
a mountain of recursion principles. Or even arithmetic.
If you really want a small kernel, go for HOL Light. 

* *Proof objects guarantee soundness*. We have already seen that different proof object checkers 
can have the same bug. More importantly, proof objects are useless if your very calculus is inconsistent. 
And exactly those are the biggest, toughest, soundest questions. 

* *All proof assistants are based on Curry–Howard*. 
Like hell they are. Though it's easy to pretend that beyond Lean, Rocq and Agda
there's nothing. 

### Notes

Corrected the chronology, 2026-12-13. Tweaks, 2026-12-16.

