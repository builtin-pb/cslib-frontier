/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.PuncturablePRF.Security

/-!
# Co-path pseudorandomness of punctured GGM keys
-/

register_result "ggm-punctured-copath" where
  title := "A GGM key punctured at a selectively chosen point is pseudorandom"
  topic := "cryptography"
  sources := [
    { paper := GhoshalZhouShiPeng2025, theorem := "Claim B.2",
      locator := "ePrint 2025/300, PDF of 20 February 2025 (46 pp.), Appendix B.1, in the \
        proof of Corollary 5.2 (stated in Section 5.1), printed p. 29 (PDF p. 32)" }
  ]
  theorems := [Cslib.Crypto.PseudorandomGenerator.ggmCopathSecure]
  scope := "Word-level GGM tree of a deterministic polynomial-time pseudorandom generator whose \
    output has at least 2n bits, truncated to two n-bit child labels, with input length inLen(n) \
    computable in unary polynomial time; points of {0, …, m − 1} are inLen(n)-bit words, read \
    root to leaf. The paper's adversaries are non-uniform PPT (Definition 3.1); here both the \
    generator assumption and the conclusion are uniform strict PPT. Adversaries are two-stage: \
    the first stage chooses the punctured point before the key is sampled, which covers every \
    point sequence computable from 1ⁿ in polynomial time and randomized choices, but not point \
    sequences that are not efficiently computable; the paper fixes the point. The key punctured \
    at that point is computationally indistinguishable from the point with inLen(n) independent \
    uniform n-bit co-path seeds. All labels, including the last co-path seed, are n bits; the \
    paper's shorter leaf labels follow by truncating the last seed, which is not stated here. A \
    point of the wrong length makes both experiments output false."
  review := .agentReviewed
  reviewNote := "Agent source check, not human review: an independent agent in a separate \
    context compared Claim B.2 (ePrint 2025/300, PDF of 20 February 2025, Appendix B.1, printed \
    p. 29, with Definition 3.1 and Section 3.2) with PseudorandomGenerator.ggmCopathSecure, \
    opening GGM.CopathSecure, pprfCopathRealGame, pprfCopathIdealGame, ggmPunctureWord, \
    PuncturedKeyWord, GGM.child and GGM.eval, TwoStage.IsPPT, PseudorandomGenerator, \
    Game.advantage and BitString.sampleList. It found the statement faithful under the \
    library's uniform strict-PPT reading, accepting uniform instead of non-uniform adversaries, \
    a point chosen before the key instead of a fixed point, n-bit leaf labels and a \
    polynomial-time computable inLen."
