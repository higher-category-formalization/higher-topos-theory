module

public import HigherToposTheory.Chapter7.CyclicNerveKernel
public import HigherToposTheory.Chapter7.WielandPolynomialInjectivity

/-!
# Injectivity of reduced cohomology of the cyclic nerve

At the prime two, the basepoint kernel is a retract of the polynomial unstable
module. This gives the untensored extension property on the Sullivan route to
HTT Warning 7.2.2.31. The second formulation keeps the maps in unreduced
cohomology and expresses the kernel condition by restriction to the vertex.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

open ClassifyingSteenrod SimplicialSteenrod

/-- Every map into reduced cohomology extends across a degreewise injection
of unstable modules. -/
theorem positiveNerve_injective (M N : UnstableModule) (i : M.Hom N)
    (hi : ∀ n, Function.Injective (i.map n)) (f : M.Hom positiveNerve) :
    ∃ e : N.Hom positiveNerve, ∀ n x, e.map n (i.map n x) = f.map n x := by
  let p : M.Hom polynomialModule := {
    map n := (toPolynomial.map n).comp ((positiveInclusion.map n).comp (f.map n))
    comm_sq k n x := by
      simp only [LinearMap.comp_apply, f.comm_sq, positiveInclusion.comm_sq, toPolynomial.comm_sq]
  }
  obtain ⟨g, hg⟩ := polynomialModule_injective M N i hi p
  exact extendIntoPositiveNerve i f g hg

/-- A map to cyclic nerve cohomology that vanishes at the basepoint admits
an extension that still vanishes there. -/
theorem extendIntoBasepointKernel {M N : UnstableModule} (i : M.Hom N)
    (hi : ∀ n, Function.Injective (i.map n)) (f : M.Hom nerveModule)
    (hf : ∀ n x, mod2CohomologyMap basepoint n (f.map n x) = 0) :
    ∃ e : N.Hom nerveModule, (∀ n x, e.map n (i.map n x) = f.map n x) ∧
      ∀ n y, mod2CohomologyMap basepoint n (e.map n y) = 0 := by
  let r : M.Hom positiveNerve := {
    map n := (f.map n).codRestrict (positiveGrade n)
      (fun x => (mem_positiveGrade_iff_basepoint n _).mpr (hf n x))
    comm_sq k n x := Subtype.ext (f.comm_sq k n x)
  }
  obtain ⟨e, he⟩ := positiveNerve_injective M N i hi r
  refine ⟨⟨fun n => (positiveInclusion.map n).comp (e.map n), ?_⟩, ?_, ?_⟩
  · intro k n x
    simp only [LinearMap.comp_apply, e.comm_sq, positiveInclusion.comm_sq]
  · exact fun n x => congrArg (positiveInclusion.map n) (he n x)
  · exact fun n y => (mem_positiveGrade_iff_basepoint n _).mp (e.map n y).property

end HigherToposTheory.WielandUnstableSquares
