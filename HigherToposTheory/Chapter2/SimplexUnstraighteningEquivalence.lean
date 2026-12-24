module

public import HigherToposTheory.Chapter4.CoherentUnstraighteningEquivalence

/-!
# Unstraightening over a simplex is an equivalence of simplicial categories

[HTT Lemma 2.2.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=101)
(April 2017, printed p. 83): for each `n ≥ 0`, the unstraightening functor
`Un_{Δⁿ} : (Set_Δ^{C[Δⁿ]ᵒᵖ})° → RFib(Δⁿ)` is an equivalence of simplicial categories.

HTT Proposition 2.2.3.11 (`coherentUnstraighteningRightFibrationFunctor_isEquivalence`) proves
the same statement over an arbitrary simplicial set `S`, for the original coherent
unstraightening restricted to projectively bifibrant (projectively cofibrant and objectwise
Kan) diagrams on `C[S]`, landing in the full simplicial category of right fibrations over `S`.
The lemma is its specialisation to `S = Δⁿ`.
-/

public section

open CategoryTheory
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- **HTT Lemma 2.2.3.10.** For each `n ≥ 0`, the unstraightening functor
`Un_{Δⁿ} : (Set_Δ^{C[Δⁿ]ᵒᵖ})° → RFib(Δⁿ)` is an equivalence of simplicial categories. -/
theorem simplexUnstraightening_isGeometricEquivalence (n : ℕ) :
    SimplicialFunctor.IsGeometricEquivalence
      (coherentUnstraighteningRightFibrationFunctor (Δ[n] : SSet.{u})) :=
  coherentUnstraighteningRightFibrationFunctor_isEquivalence _

end HigherToposTheory
