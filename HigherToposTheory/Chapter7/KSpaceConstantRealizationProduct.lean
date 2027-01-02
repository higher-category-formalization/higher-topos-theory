module

public import HigherToposTheory.Chapter1.RealizationCompactlyGenerated
public import HigherToposTheory.Chapter7.ConstantRealizationProduct
public import HigherToposTheory.Chapter7.KSpaceRelativeRealization
public import HigherToposTheory.Chapter7.ParacompactConstantSheaf

/-!
# Constant-presheaf relative realization in k-spaces (HTT Remark 7.1.5.4)

[HTT Remark 7.1.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=725) (April 9, 2017,
printed p. 707) observes that working in a suitable category of compactly generated spaces—where
base change has a right adjoint and hence preserves all colimits—avoids the technical difficulty
that `X ⊗ K → X × |K|` need not be a homeomorphism in `Top`, and leads to a proof of
HTT Theorem 7.1.0.1 in the special case where `X` is itself compactly generated.

Building on `HigherToposTheory.KSpaceDependentProduct.piAdj` (right adjoint to base change in
k-spaces over a weakly Hausdorff base) and `HigherToposTheory.KSpaceRelativeRealization`
(strict k-space base-change isomorphism and `isWeakEquivalence_baseChangeComparison_of_compactlyGenerated`),
this module supplies the constant-presheaf specialization along `p : X ⟶ *`:

* `kSpaceRealization`: the geometric realization `|K|` as an object of `CompactlyGenerated.{u, u}`,
  reusing `HigherToposTheory.compactlyGenerated_realization`.
* `isIso_relativeSingularPostcomp_constantRealizationToProduct_of_compactlyGenerated` and
  `isIso_relativeSingularBasisPresheaf_constantRealizationToProduct_of_compactlyGenerated`:
  for any k-space `X` and simplicial set `K`, the comparison
  `constantRealizationToProduct X K : |K_X|_X ⟶ X × |K|` induces an isomorphism on
  `relativeSingularSet _ U` for every open `U ⊆ X` (and hence an isomorphism of simplicial
  presheaves on `paracompactOpens X`), with no paracompactness, Hausdorffness, or projective
  cofibrancy hypothesis.
* `constantRealizationToProduct_weakEquivalence_of_compactlyGenerated`:
  `constantRealizationToProduct X K` is a weak equivalence in
  `spacesOverBaseModelCategory X (paracompactOpens X)` for every k-space `X` and simplicial set
  `K`, derived directly from `isWeakEquivalence_baseChangeComparison_of_compactlyGenerated`
  (without HTT Proposition 7.1.5.1 or projective cofibrancy).
* `homotopyClassesEquivPi0KFunction` and `kFunction_pi0_equiv_paracompact_constantSheaf`:
  for any k-space `X` and simplicial set `K`, `[X, |K|] ≃ π₀(Sing([X, |K|]ₖ))`; when `X` is also
  paracompact Hausdorff and `K` is a Kan complex, combining with `paracompact_constantSheaf_equiv`
  (HTT Theorem 7.1.0.1) identifies `π₀(Sing([X, |K|]ₖ))` with `π₀((p_* p^* K_*)(⊤))`.
-/

public section

open CategoryTheory Convexity HomotopicalAlgebra Limits Opposite SSet TopologicalSpace Topology
open HigherToposTheory.SpacesOverBaseModel
open HigherToposTheory.KSpaceDependentProduct
open HigherToposTheory.KSpaceRelativeRealization
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Geometric realization `|K|` as an object of `CompactlyGenerated.{u, u}`, reusing
`HigherToposTheory.compactlyGenerated_realization`. -/
@[expose] def kSpaceRealization (K : SSet.{u}) : CompactlyGenerated.{u, u} :=
  { toTop := toTop.obj K
    is_compactly_generated := compactlyGenerated_realization K }

/-- `kSpaceRealization K` agrees on the nose with `KSpaceRelativeRealization.kToTop K`. -/
theorem kSpaceRealization_eq_kToTop (K : SSet.{u}) :
    kSpaceRealization K = kToTop K :=
  rfl

section ConstantPresheafKSpace

/-- General factorization of `constantRealizationToProduct X K` through
`BaseChangeRealization.baseChangeComparison` along `X ⟶ *`, requiring no separation,
paracompactness, or cofibrancy assumptions. -/
private theorem constantRealizationToProduct_factorization (X : TopCat.{u}) (K : SSet.{u}) :
    let pt : TopCat.{u} := TopCat.of PUnit.{u + 1}
    let p : X ⟶ pt := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
    let Fpt : (paracompactOpens pt)ᵒᵖ ⥤ SSet.{u} := constantBasisPresheaf pt K
    let FX : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u} := constantBasisPresheaf X K
    let LF : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u} := (BaseChangeRealization.pullbackPresheaf p).obj Fpt
    ∃ (eL : LF ≅ FX)
      (eR : (BaseChangeRealization.pullbackOver p).obj (RelativeRealization.obj Fpt) ≅
        trivialRealizationOver X K),
      (relativeRealizationFunctor X (paracompactOpens X)).map eL.inv ≫
        BaseChangeRealization.baseChangeComparison p Fpt ≫ eR.hom =
        constantRealizationToProduct X K := by
  exact HigherToposTheory.exists_constantRealizationToProduct_factorization X K

private theorem relativeSingularPostcomp_comp' {X : TopCat.{u}} {P Q R : Over X}
    (g : P ⟶ Q) (h : Q ⟶ R) (U : Opens X) :
    relativeSingularPostcomp (g ≫ h) U =
      relativeSingularPostcomp g U ≫ relativeSingularPostcomp h U := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
  apply Subtype.ext; ext z; rfl

private theorem relativeSingularPostcomp_isIso_of_iso {X : TopCat.{u}} {P Q : Over X}
    (e : P ≅ Q) (U : Opens X) :
    IsIso (relativeSingularPostcomp e.hom U) :=
  ⟨relativeSingularPostcomp e.inv U, by
    rw [← relativeSingularPostcomp_comp', e.hom_inv_id]
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
    apply Subtype.ext; ext z; rfl, by
    rw [← relativeSingularPostcomp_comp', e.inv_hom_id]
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
    apply Subtype.ext; ext z; rfl⟩

/-- **HTT Remark 7.1.5.4 (simplicial isomorphism for constant presheaves on a k-space).**
For any compactly generated space `X : TopCat.{u}`, any simplicial set `K : SSet.{u}`, and any
open subset `U : Opens X`, the comparison `constantRealizationToProduct X K : |K_X|_X ⟶ X × |K|`
induces an isomorphism on `relativeSingularSet _ U`, without paracompactness, Hausdorffness, or
projective cofibrancy hypotheses. -/
theorem isIso_relativeSingularPostcomp_constantRealizationToProduct_of_compactlyGenerated
    {X : TopCat.{u}} [UCompactlyGeneratedSpace.{u} X] (K : SSet.{u}) (U : Opens X) :
    IsIso (relativeSingularPostcomp (constantRealizationToProduct X K) U) := by
  let kX : CompactlyGenerated.{u, u} := CompactlyGenerated.of X
  let Fpt : (paracompactOpens (kPoint.{u}).toTop)ᵒᵖ ⥤ SSet.{u} :=
    constantBasisPresheaf (kPoint.{u}).toTop K
  obtain ⟨eL, eR, hcomm⟩ := constantRealizationToProduct_factorization X K
  rw [← hcomm, relativeSingularPostcomp_comp', relativeSingularPostcomp_comp']
  have h1 : IsIso (relativeSingularPostcomp
      ((relativeRealizationFunctor X (paracompactOpens X)).map eL.inv) U) :=
    relativeSingularPostcomp_isIso_of_iso
      ((relativeRealizationFunctor X (paracompactOpens X)).mapIso eL.symm) U
  have h2 : IsIso (relativeSingularPostcomp
      (BaseChangeRealization.baseChangeComparison (TopCat.ofHom (kMap (kToPoint kX))) Fpt) U) :=
    isIso_relativeSingularPostcomp_baseChangeComparison_of_compactlyGenerated
      isWeakHausdorff_kPoint (kToPoint kX) Fpt U
  have h3 : IsIso (relativeSingularPostcomp eR.hom U) :=
    relativeSingularPostcomp_isIso_of_iso eR U
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (@IsIso.comp_isIso _ _ _ _ _ _ _ h2 h3)

/-- On the open `F_σ` basis of a k-space `X`, `constantRealizationToProduct X K` induces a natural
isomorphism of simplicial presheaves `Sing_X(|K_X|_X)|_B ⟶ Sing_X(X × |K|)|_B`. -/
theorem isIso_relativeSingularBasisPresheaf_constantRealizationToProduct_of_compactlyGenerated
    {X : TopCat.{u}} [UCompactlyGeneratedSpace.{u} X] (K : SSet.{u}) :
    IsIso (Functor.whiskerLeft (RelativeRealization.inclusion (paracompactOpens X)).op
      ((relativeSingularPresheafFunctor X).map (constantRealizationToProduct X K))) := by
  have hApp : ∀ U : (paracompactOpens X)ᵒᵖ,
      IsIso ((Functor.whiskerLeft (RelativeRealization.inclusion (paracompactOpens X)).op
        ((relativeSingularPresheafFunctor X).map (constantRealizationToProduct X K))).app U) :=
    fun U ↦ isIso_relativeSingularPostcomp_constantRealizationToProduct_of_compactlyGenerated
      K U.unop.1
  exact NatIso.isIso_of_isIso_app _

/-- **HTT Remark 7.1.5.4 (constant-presheaf base-change weak equivalence in k-spaces).**
For any compactly generated space `X : TopCat.{u}` and any simplicial set `K : SSet.{u}`,
`constantRealizationToProduct X K : |K_X|_X ⟶ X × |K|` is a weak equivalence in
`spacesOverBaseModelCategory X (paracompactOpens X)`, proved directly from k-space base change
(`isWeakEquivalence_baseChangeComparison_of_compactlyGenerated`) with no projective cofibrancy,
paracompactness, or Hausdorffness hypothesis. -/
theorem constantRealizationToProduct_weakEquivalence_of_compactlyGenerated {X : TopCat.{u}}
    [UCompactlyGeneratedSpace.{u} X] (K : SSet.{u}) :
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    WeakEquivalence (constantRealizationToProduct X K) := by
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let kX : CompactlyGenerated.{u, u} := CompactlyGenerated.of X
  let Fpt : (paracompactOpens (kPoint.{u}).toTop)ᵒᵖ ⥤ SSet.{u} :=
    constantBasisPresheaf (kPoint.{u}).toTop K
  have h1 : WeakEquivalence (BaseChangeRealization.baseChangeComparison
      (TopCat.ofHom (ContinuousMap.const (↑X) PUnit.unit))
      (constantBasisPresheaf (TopCat.of PUnit.{u + 1}) K)) :=
    isWeakEquivalence_baseChangeComparison_of_compactlyGenerated
      isWeakHausdorff_kPoint (kToPoint kX) Fpt
  obtain ⟨eL, eR, hcomm⟩ := constantRealizationToProduct_factorization X K
  rw [← hcomm]
  have : IsIso ((relativeRealizationFunctor X (paracompactOpens X)).map eL.inv) :=
    ((relativeRealizationFunctor X (paracompactOpens X)).mapIso eL.symm).isIso_hom
  have : WeakEquivalence ((relativeRealizationFunctor X (paracompactOpens X)).map eL.inv) :=
    inferInstance
  have : WeakEquivalence eR.hom := inferInstance
  infer_instance

end ConstantPresheafKSpace

section KSpaceTheorem7101Connection

/-- For any compactly generated space `X` and simplicial set `K`, homotopy classes of continuous
maps `X → |K|` are canonically in bijection with `π₀(Sing([X, |K|]ₖ))`, using
`compactlyGenerated_realization K` and `globalSectionsProdRealizationIso`. -/
def homotopyClassesEquivPi0KFunction (X : Type u) [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{u} X] (K : SSet.{u}) :
    ContinuousMapHomotopyClasses X |K| ≃
      π₀ (TopCat.toSSet.obj
        (kFunction (CompactlyGenerated.of X) (kSpaceRealization K)).toTop) :=
  (homotopyClassesEquivPi0RelativeSingular X K).trans
    (SSet.π₀Functor.mapIso
      (globalSectionsProdRealizationIso (CompactlyGenerated.of X) K)).toEquiv

/-- **HTT Remark 7.1.5.4 + Theorem 7.1.0.1 (compactly generated paracompact Hausdorff case).**
When `X` is compactly generated, paracompact, and Hausdorff and `K` is a Kan complex, combining
the k-space global-sections isomorphism `Sing_X(X × |K|)(⊤) ≅ Sing([X, |K|]ₖ)` (using
`compactlyGenerated_realization K`) with `paracompact_constantSheaf_equiv` yields a canonical
bijection between `π₀(Sing([X, |K|]ₖ))` and `π₀((p_* p^* K_*)(⊤))`. -/
def kFunction_pi0_equiv_paracompact_constantSheaf (X : Type u) [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{u} X] [T2Space X] [ParacompactSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K))) :
    π₀ (TopCat.toSSet.obj
        (kFunction (CompactlyGenerated.of X) (kSpaceRealization K)).toTop) ≃
      π₀ (sheafSections
        ((sheafDirectImage (projectionToPoint X) spaces.{u}).app (Opposite.op ⦋0⦌)
          (pStar.app (Opposite.op ⦋0⦌) K_pt)) ⊤) :=
  (homotopyClassesEquivPi0KFunction X K).symm.trans
    (paracompact_constantSheaf_equiv X adj K K_pt i)

/-- Compatibility of `kFunction_pi0_equiv_paracompact_constantSheaf` with
`paracompact_constantSheaf_equiv` and `homotopyClassesEquivPi0KFunction`. -/
theorem kFunction_pi0_equiv_paracompact_constantSheaf_comp (X : Type u) [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{u} X] [T2Space X] [ParacompactSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K)))
    (f : ContinuousMapHomotopyClasses X |K|) :
    kFunction_pi0_equiv_paracompact_constantSheaf X adj K K_pt i
        (homotopyClassesEquivPi0KFunction X K f) =
      paracompact_constantSheaf_equiv X adj K K_pt i f := by
  simp [kFunction_pi0_equiv_paracompact_constantSheaf]

end KSpaceTheorem7101Connection

end

end HigherToposTheory
