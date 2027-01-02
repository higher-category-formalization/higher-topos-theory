import HigherToposTheory.Chapter6.UnboundedDerivedPushforwardAdjunction

/-!
# Examples: the global derived pushforward on unbounded complexes of abelian sheaves

Witnesses for `HigherToposTheory.Chapter6.UnboundedDerivedPushforwardAdjunction` (toward HTT
Remark 6.5.4.3), using Mathlib's `HasDerivedCategory.standard` instances.

1. With no resolution hypothesis, the partial right adjoint of `π^*` is defined at the
   K-injective complex `counterexampleComplex` on `S^ℕ × [0, 1]`. Its value there restricts to a
   nonzero object at the point `0`, while `ψ'^* Q(counterexampleComplex)` is zero.
2. The resolution hypothesis can be met: on the empty space every complex of abelian sheaves is
   zero, hence K-injective, so the derived pushforward along `∅ ⟶ Y` exists outright.
3. Categories of abelian sheaves on a topological space are Grothendieck abelian in Mathlib, the
   hypothesis under which lean-formalizations proves that K-injective resolutions exist.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open HigherToposTheory HigherToposTheory.UnboundedDerivedProperBaseChange

namespace UnboundedDerivedPushforwardAdjunctionExamples

universe u

section PartialRightAdjoint

/-- The partial right adjoint of `π^*` at the K-injective counterexample complex is `Q(π_* I)`,
and its restriction to the point `0` is nonzero. The other side of base change,
`ψ'^* Q(I)`, is zero. -/
example :
    letI := HasDerivedCategory.standard (TotalSpace.{u}.Sheaf AddCommGrpCat.{u})
    letI := HasDerivedCategory.standard (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})
    letI := HasDerivedCategory.standard (SeqSpace.{u}.Sheaf AddCommGrpCat.{u})
    letI := HasDerivedCategory.standard (PointSpace.{u}.Sheaf AddCommGrpCat.{u})
    ¬ IsZero ((derivedPullback zeroIncl.{u}).obj
        ((derivedPullback projMap.{u}).partialRightAdjointObj
          ⟨DerivedCategory.Q.obj counterexampleComplex.{u},
            rightAdjointObjIsDefined_derivedPullback projMap.{u} counterexampleComplex.{u}⟩)) ∧
      IsZero ((derivedPullback fiberIncl.{u}).obj
        (DerivedCategory.Q.obj counterexampleComplex.{u})) := by
  let _ := HasDerivedCategory.standard (TotalSpace.{u}.Sheaf AddCommGrpCat.{u})
  let _ := HasDerivedCategory.standard (IntervalSpace.{u}.Sheaf AddCommGrpCat.{u})
  let _ := HasDerivedCategory.standard (SeqSpace.{u}.Sheaf AddCommGrpCat.{u})
  let _ := HasDerivedCategory.standard (PointSpace.{u}.Sheaf AddCommGrpCat.{u})
  refine ⟨fun hZ ↦ ?_, isZero_derivedPullback_fiberIncl_counterexampleComplex⟩
  have : ((derivedPullback projMap.{u}).op ⋙
      yoneda.obj (DerivedCategory.Q.obj counterexampleComplex.{u})).IsRepresentable :=
    rightAdjointObjIsDefined_derivedPullback projMap.{u} counterexampleComplex.{u}
  exact not_isZero_derivedPullback_zeroIncl_pushforward_counterexampleComplex
    (hZ.of_iso ((derivedPullback zeroIncl.{u}).mapIso
      (derivedPullbackRepresentableBy projMap.{u} counterexampleComplex.{u}).isoReprX))

end PartialRightAdjoint

section EmptySpace

/-- The empty topological space. -/
abbrev EmptyTop : TopCat.{u} := TopCat.of PEmpty.{u + 1}

/-- Every abelian sheaf on the empty space is a zero object. -/
theorem isZero_sheaf_emptyTop (F : EmptyTop.{u}.Sheaf AddCommGrpCat.{u}) : IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  ext U : 3
  have hU : unop U = ⊥ := by
    ext x
    exact x.elim
  exact (F.isTerminalOfEqEmpty hU).hom_ext _ _

/-- Every complex of abelian sheaves on the empty space is K-injective. -/
theorem isKInjective_emptyTop (K : CochainComplex (EmptyTop.{u}.Sheaf AddCommGrpCat.{u}) ℤ) :
    K.IsKInjective where
  nonempty_homotopy_zero f _ :=
    ⟨Homotopy.ofEq (by
      ext n : 1
      exact (isZero_sheaf_emptyTop (K.X n)).eq_of_tgt _ _)⟩

/-- The resolution hypothesis holds on the empty space. -/
theorem hasKInjectiveResolutions_emptyTop
    (K : CochainComplex (EmptyTop.{u}.Sheaf AddCommGrpCat.{u}) ℤ) :
    ∃ (I : CochainComplex (EmptyTop.{u}.Sheaf AddCommGrpCat.{u}) ℤ) (_ : I.IsKInjective)
      (i : K ⟶ I), QuasiIso i :=
  ⟨K, isKInjective_emptyTop K, 𝟙 K, inferInstance⟩

/-- So the adjunction `f^* ⊣ Rf_*` exists for every map `f : ∅ ⟶ Y`, and `Rf_*` is computed by
the degreewise pushforward on every complex. -/
example (Y : TopCat.{u}) (f : EmptyTop.{u} ⟶ Y)
    (K : CochainComplex (EmptyTop.{u}.Sheaf AddCommGrpCat.{u}) ℤ) :
    letI := HasDerivedCategory.standard (EmptyTop.{u}.Sheaf AddCommGrpCat.{u})
    letI := HasDerivedCategory.standard (Y.Sheaf AddCommGrpCat.{u})
    Nonempty (derivedPullback f ⊣ derivedPushforward f hasKInjectiveResolutions_emptyTop) ∧
      Nonempty ((derivedPushforward f hasKInjectiveResolutions_emptyTop).obj
          (DerivedCategory.Q.obj K) ≅
        DerivedCategory.Q.obj
          (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).mapHomologicalComplex (.up ℤ)).obj
            K)) := by
  let _ := HasDerivedCategory.standard (EmptyTop.{u}.Sheaf AddCommGrpCat.{u})
  let _ := HasDerivedCategory.standard (Y.Sheaf AddCommGrpCat.{u})
  have := isKInjective_emptyTop K
  exact ⟨⟨derivedPullbackPushforwardAdjunction f hasKInjectiveResolutions_emptyTop⟩,
    ⟨derivedPushforwardObjIso f hasKInjectiveResolutions_emptyTop K⟩⟩

end EmptySpace

section GrothendieckAbelian

/-- Abelian sheaves on any topological space form a Grothendieck abelian category. -/
example (X : TopCat.{u}) : IsGrothendieckAbelian.{u} (X.Sheaf AddCommGrpCat.{u}) :=
  inferInstance

end GrothendieckAbelian

end UnboundedDerivedPushforwardAdjunctionExamples
