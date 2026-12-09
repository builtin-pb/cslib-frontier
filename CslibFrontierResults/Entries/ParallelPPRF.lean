/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelCorrect
import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelEfficiency
import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelPrivacy
import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelPseudorandom

/-!
# Parallel copies of a one-bit programmable PRF with a random pad (Figure 7, Theorem 5.3)
-/

register_result "parallel-pprf" where
  title := "Parallel copies of a one-bit programmable PRF with a random pad (Figure 7) have \
    general functional programming privacy"
  topic := "cryptography"
  sources := [
    { paper := GhoshalZhouShiPeng2025, theorem := "Theorem 5.3",
      locator := "ePrint 2025/300, PDF of 20 February 2025 (46 pp.), Section 5.2, printed p. 14 \
        (PDF p. 17); Figure 7 and the proof in Appendix B.2, printed pp. 30-32 \
        (PDF pp. 33-35)" }
  ]
  theorems := [Cslib.Crypto.ProgrammablePRF.parallel_generalFunctionalProgPrivate]
  corollaries := [Cslib.Crypto.ProgrammablePRF.parallel_functionalProgPrivateWith,
    Cslib.Crypto.ProgrammablePRF.parallel_programmingCorrect,
    Cslib.Crypto.ProgrammablePRF.parallel_isPPT,
    Cslib.Crypto.ProgrammablePRF.parallel_keySizeBounded,
    Cslib.Crypto.ProgrammablePRF.parallel_pseudorandom]
  review := .recorded
  scope := "Figure 7, as in the paper, for any programmable PRF P with one output bit: ℓout = \
    outLen(λ) independent copies of P whose bits are XORed with a uniform ℓout-bit pad, with \
    outLen computable in unary polynomial time where the paper asks only that ℓout be polynomially \
    bounded. The domain is that of P, where Figure 7 assumes {0, …, n − 2}. Programming outputs ⊥ \
    when the programming of some copy does, a case Figure 7 leaves implicit. The hypotheses are \
    the paper's: P is strict PPT, satisfies programming correctness and has δ-XOR functional \
    programming privacy, for an arbitrary δ. The headline is (ℓout·δ)-general functional \
    programming privacy: for every δ′ and every δ′-random-to-random family F of PPT functions on \
    ℓout-bit words, the advantage of every uniform strict-PPT adversary is at most ℓout(λ)·δ(λ) + \
    δ′(λ) plus a negligible function chosen after the adversary, the paper's δ′ + ℓout·δ, with the \
    paper's simulator (ℓout runs of P's simulator and a uniform pad); the error is below one only \
    if δ < 1/ℓout, which is not assumed. Random-to-random is in the chosen-member sense of \
    FunctionFamily.RandomToRandom, against uniform distinguishers a stronger hypothesis on F than \
    the per-member condition of Definition 4.1, and one strict-PPT machine evaluates every member \
    of F from its index (FunctionFamily.IsPPT); with the simulator named \
    (parallel_functionalProgPrivateWith), F need not preserve length. The corollaries state the \
    rest of Theorem 5.3: programming correctness with a negligible error (ℓout polynomially \
    bounded), strict PPT (running times are not stated beyond that), and the key sizes as a \
    transfer from P (keys of P of at most k encoded bits give keys of at most ℓout·(4k + 3) + 1; \
    the paper's O(ℓout·λ) and O(λ·ℓout·log n) refer to Figure 2 on GGM). The last corollary is \
    pseudorandomness, which the paper asserts only by calling Figure 7 a PRF (its caption and \
    Corollary 5.4) and does not prove; in the proof the advantage is at most ℓout times that of a \
    reduction against P plus 2^-λ. Adversaries are uniform strict PPT, where the paper's are \
    non-uniform; a programming point outside the domain makes both privacy experiments output \
    false."
