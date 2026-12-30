module

public import HigherToposTheory.Chapter7.ClassicalProperBaseChangeBridge
public import HigherToposTheory.Chapter7.ClassicalProperBaseChangeUnconditional
public import HigherToposTheory.Chapter7.ProperBaseChangeGeneral
public import HigherToposTheory.Chapter7.TopologicalProperMaps

/-!
# Section 1 Wrapper Forms for Nonabelian Arbitrary-Base Proper Base Change (HTT Remark 7.3.1.19, partial)

This follow-up leaf module completes the Deliverable 1 wrapper matrix for the unconditional
nonabelian (spaces-valued) arbitrary-base proper base change theorems of
`HigherToposTheory.Chapter7.ClassicalProperBaseChangeUnconditional` (Section 1), discharging
`ClassicalProperBaseChangeBridge` via `HigherToposTheory.Chapter7.ProperBaseChangeGeneral`
(HTT Corollary 7.3.1.18, Book PR `#2235`) across all four requested topological input families:

1. **`u`-small `Type (u + 1)` `TopCat.IsPullback` forms (`[T35Space X]`, `IsProperMap p`)**:
   - `unconditional_truncatedObjects_baseChange_of_isPullback_t35Space_small`
   - `unconditional_eilenbergMacLane_baseChange_of_isPullback_t35Space_small`
   - `unconditional_cohomology_baseChange_equiv_of_isPullback_t35Space_small`
   - `unconditional_homotopySheaf_inverseImage_baseChange_of_isPullback_t35Space_small`
2. **`Type u` (`uliftContinuousMap`, locally compact Hausdorff `X`) homotopy-sheaf form**:
   - `unconditional_homotopySheaf_inverseImage_baseChange`
3. **`IsUniversallyClosed` variants (HTT Definition 7.3.1.14, both `u`-small `T35Space` and `Type u`
   locally compact Hausdorff)**:
   - `unconditional_truncatedObjects_baseChange_of_isUniversallyClosed_t35Space_small`
   - `unconditional_eilenbergMacLane_baseChange_of_isUniversallyClosed_t35Space_small`
   - `unconditional_cohomology_baseChange_equiv_of_isUniversallyClosed_t35Space_small`
   - `unconditional_homotopySheaf_inverseImage_baseChange_of_isUniversallyClosed_t35Space_small`
   - `unconditional_truncatedObjects_baseChange_of_isUniversallyClosed`
   - `unconditional_eilenbergMacLane_baseChange_of_isUniversallyClosed`
   - `unconditional_cohomology_baseChange_equiv_of_isUniversallyClosed`
   - `unconditional_homotopySheaf_inverseImage_baseChange_of_isUniversallyClosed`
4. **`PullbackSpace p q` truncated and homotopy-sheaf variants (`Type u`, locally compact Hausdorff)**:
   - `unconditional_pullbackSpace_truncatedObjects_baseChange`
   - `unconditional_pullbackSpace_homotopySheaf_inverseImage_baseChange`

## Attribution & Review Provenance

Addresses the blocking Deliverable 1 wrapper finding by **osboxer** in
[Hub #4661 comment 8107336181](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4661#issuecomment-8107336181)
(directly reusing the tested `IsUniversallyClosed` specialization there) and the post-merge
acceptance check by **kotonagusi** in
[Hub #4661 comment 8129313161](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4661#issuecomment-8129313161)
on merged `HigherToposTheory/Chapter7/ClassicalProperBaseChangeUnconditional.lean` (Book PR `#2277`).

## Scope Note

All declarations in this module concern nonabelian (spaces-valued) sheaves: `k`-truncated sheaves,
degree-`n` Eilenberg–MacLane sheaves, sheaf cohomology `Hom(1, -)`, and relative sphere homotopy
groups. The abelian derived-category statement (`D^+(Z) ⊆ hShv(Z; C)` for `C = N(A°)` of unbounded
chain complexes of abelian groups) in HTT Remark 7.3.1.19 remains separate under Hub `#3917`, so
row `7.3.1.19` in `docs/ledger.csv` remains `planned`.
-/

public section

open CategoryTheory Limits Opposite SSet TopologicalSpace Topology
open HigherToposTheory.ClassicalProperBaseChangeBridge
open HigherToposTheory.ClassicalProperBaseChangeUnconditional
open HigherToposTheory.ProperBaseChangeGeneral
open HigherToposTheory.TopologicalProperMaps
open LeanFormalizations.Quasicategories (IsFinal arrowVertexOfEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.ClassicalProperBaseChangeWrappers

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: `u`-Small `Type (u + 1)` `TopCat.IsPullback` Wrappers (`[T35Space X]`) -/

section SmallIsPullbackForms

variable {X' X Y' Y : Type (u + 1)}
  [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
  [Small.{u} X'] [Small.{u} X] [Small.{u} Y'] [Small.{u} Y]
  [T35Space X]

/-- **Unconditional arbitrary-base truncated-sheaf proper base change
(`u`-small `T35Space`, `TopCat.IsPullback` form).** -/
theorem unconditional_truncatedObjects_baseChange_of_isPullback_t35Space_small
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    (k : ℤ) :
    let hComm := (isPullback_topCat_data hPB).1
    let PX' := truncatedObjectProperty k (sheavesOfSpace X' spaces.{u} : SSet.{u + 1})
    let PX := truncatedObjectProperty k (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
    let PY' := truncatedObjectProperty k (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1})
    let PY := truncatedObjectProperty k (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})
    let η := strictSquareIso (sheafDirectImage_square spaces.{u} hComm)
    IsLeftAdjointable
      (NatIso.ofComponents
        (fun x : PX'.FullSubcategory ↦ ObjectProperty.isoMk PY (η.app x.obj))
        (fun f ↦ by
          ext
          exact η.hom.naturality f.hom) :
        PX.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage q' spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism q') k x.property) ⋙
          PY.lift (PX.ι ⋙ mapHomotopyCategory (sheafDirectImage p spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism p) k x.property) ≅
        PY'.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage p' spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism p') k x.property) ⋙
          PY.lift (PY'.ι ⋙ mapHomotopyCategory (sheafDirectImage q spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism q) k x.property)) :=
  let ⟨hComm, hEmb, hSurj⟩ := isPullback_topCat_data hPB
  unconditional_truncatedObjects_baseChange_small hp hComm hEmb hSurj k

/-- **Unconditional arbitrary-base Eilenberg–MacLane proper base change
(`u`-small `T35Space`, `TopCat.IsPullback` form).** -/
theorem unconditional_eilenbergMacLane_baseChange_of_isPullback_t35Space_small
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    (adjQ : mapHomotopyCategory (sheafPullback q) ⊣
      mapHomotopyCategory (sheafDirectImage q spaces.{u}))
    (adjQ' : mapHomotopyCategory (sheafPullback q') ⊣
      mapHomotopyCategory (sheafDirectImage q' spaces.{u}))
    {n : ℕ} {t K : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {e : Edge t K}
    (he : IsEilenbergMacLaneObject n (arrowVertexOfEdge e)) :
    let hAdj := isLeftAdjointableSquare_sheafDirectImage_of_isPullback_t35Space_small hp hPB
    IsEilenbergMacLaneObject n (arrowVertexOfEdge (e.map (sheafPullback q'))) ∧
      IsTruncatedObject (n : ℤ)
        ((sheafPullback q).app (op ⦋0⦌) ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) K)) ∧
      IsTruncatedObject (n : ℤ)
        ((sheafDirectImage p' spaces.{u}).app (op ⦋0⦌) ((sheafPullback q').app (op ⦋0⦌) K)) ∧
      IsFinal (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1})
        ((sheafPullback q).app (op ⦋0⦌) ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) t)) ∧
      IsFinal (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1})
        ((sheafDirectImage p' spaces.{u}).app (op ⦋0⦌) ((sheafPullback q').app (op ⦋0⦌) t)) ∧
      homMk ((e.map (sheafDirectImage p spaces.{u})).map (sheafPullback q)) ≫
          (pushPullObjIso adjQ adjQ' hAdj K).hom =
        (pushPullObjIso adjQ adjQ' hAdj t).hom ≫
          homMk ((e.map (sheafPullback q')).map (sheafDirectImage p' spaces.{u})) :=
  let ⟨hComm, hEmb, hSurj⟩ := isPullback_topCat_data hPB
  unconditional_eilenbergMacLane_baseChange_small hp hComm hEmb hSurj adjQ adjQ' he

/-- **Unconditional arbitrary-base sheaf-cohomology base-change bijection
(`u`-small `T35Space`, `TopCat.IsPullback` form).** -/
def unconditional_cohomology_baseChange_equiv_of_isPullback_t35Space_small
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    (adjQ : mapHomotopyCategory (sheafPullback q) ⊣
      mapHomotopyCategory (sheafDirectImage q spaces.{u}))
    (adjQ' : mapHomotopyCategory (sheafPullback q') ⊣
      mapHomotopyCategory (sheafDirectImage q' spaces.{u}))
    (adjP' : mapHomotopyCategory (sheafPullback p') ⊣
      mapHomotopyCategory (sheafDirectImage p' spaces.{u}))
    {tY' : (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htY' : IsFinal (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1}) tY')
    {tX' : (sheavesOfSpace X' spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htX' : IsFinal (sheavesOfSpace X' spaces.{u} : SSet.{u + 1}) tX')
    (K : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    (HomotopyCategory.mk tY' ⟶
        HomotopyCategory.mk
          ((sheafPullback q).app (op ⦋0⦌) ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) K))) ≃
      (HomotopyCategory.mk tX' ⟶
        HomotopyCategory.mk ((sheafPullback q').app (op ⦋0⦌) K)) :=
  let ⟨hComm, hEmb, hSurj⟩ := isPullback_topCat_data hPB
  unconditional_cohomology_baseChange_equiv_small hp hComm hEmb hSurj adjQ adjQ' adjP' htY' htX' K

/-- **Unconditional arbitrary-base homotopy-sheaf compatibility
(`u`-small `T35Space`, `TopCat.IsPullback` form).** -/
theorem unconditional_homotopySheaf_inverseImage_baseChange_of_isPullback_t35Space_small
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    (adjQ : mapHomotopyCategory (sheafPullback q) ⊣
      mapHomotopyCategory (sheafDirectImage q spaces.{u}))
    (adjQ' : mapHomotopyCategory (sheafPullback q') ⊣
      mapHomotopyCategory (sheafDirectImage q' spaces.{u}))
    {t K : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (e : Edge t K) (m : ℕ)
    {k : (∂Δ[m + 1] : SSet.{u + 1}) _⦋0⦌}
    {s : (simplicialOvercategory
      (SSet.const ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) t) :
        (Δ[0] : SSet.{u + 1}) ⟶ (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}))) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) t))) s}
    (hb : IsRelativeSphereHomotopyGroup (e.map (sheafDirectImage p spaces.{u})) m k b) :
    let hAdj := isLeftAdjointableSquare_sheafDirectImage_of_isPullback_t35Space_small hp hPB
    IsRelativeSphereHomotopyGroup
        ((e.map (sheafDirectImage p spaces.{u})).map (sheafPullback q)) m k
        ((b.map (pointSliceMap (sheafPullback q)
          ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) t))).ofEq
          (pointSliceMap_id (sheafPullback q)
            ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) t)) rfl) ∧
      homMk ((e.map (sheafDirectImage p spaces.{u})).map (sheafPullback q)) ≫
          (pushPullObjIso adjQ adjQ' hAdj K).hom =
        (pushPullObjIso adjQ adjQ' hAdj t).hom ≫
          homMk ((e.map (sheafPullback q')).map (sheafDirectImage p' spaces.{u})) :=
  let ⟨hComm, hEmb, hSurj⟩ := isPullback_topCat_data hPB
  unconditional_homotopySheaf_inverseImage_baseChange_small hp hComm hEmb hSurj adjQ adjQ' e m hb

end SmallIsPullbackForms

/-! ### Section 2: `Type u` (`uliftContinuousMap`) Homotopy-Sheaf Form -/

section TypeUHomotopySheaf

variable {X' X Y' Y : Type u}
  [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
  [T2Space X] [LocallyCompactSpace X]

/-- **Unconditional arbitrary-base homotopy-sheaf compatibility
(`Type u`, locally compact Hausdorff `X`, `TopCat.IsPullback` form).** -/
theorem unconditional_homotopySheaf_inverseImage_baseChange
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsProperMap p)
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    (adjQ : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} q)) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} q) spaces.{u}))
    (adjQ' : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} q')) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} q') spaces.{u}))
    {t K : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (e : Edge t K) (m : ℕ)
    {k : (∂Δ[m + 1] : SSet.{u + 1}) _⦋0⦌}
    {s : (simplicialOvercategory
      (SSet.const
        ((sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}).app (op ⦋0⦌) t) :
        (Δ[0] : SSet.{u + 1}) ⟶
          (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}))) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id
      ((sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}).app (op ⦋0⦌) t))) s}
    (hb : IsRelativeSphereHomotopyGroup
      (e.map (sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u})) m k b) :
    let pu := uliftContinuousMap.{u, u + 1} p
    let qu := uliftContinuousMap.{u, u + 1} q
    let p'u := uliftContinuousMap.{u, u + 1} p'
    let q'u := uliftContinuousMap.{u, u + 1} q'
    let hAdj := isLeftAdjointableSquare_sheafDirectImage_of_isPullback hp hPB
    IsRelativeSphereHomotopyGroup
        ((e.map (sheafDirectImage pu spaces.{u})).map (sheafPullback qu)) m k
        ((b.map (pointSliceMap (sheafPullback qu)
          ((sheafDirectImage pu spaces.{u}).app (op ⦋0⦌) t))).ofEq
          (pointSliceMap_id (sheafPullback qu)
            ((sheafDirectImage pu spaces.{u}).app (op ⦋0⦌) t)) rfl) ∧
      homMk ((e.map (sheafDirectImage pu spaces.{u})).map (sheafPullback qu)) ≫
          (pushPullObjIso adjQ adjQ' hAdj K).hom =
        (pushPullObjIso adjQ adjQ' hAdj t).hom ≫
          homMk ((e.map (sheafPullback q'u)).map (sheafDirectImage p'u spaces.{u})) :=
  homotopySheaf_inverseImage_baseChange
    (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p))
    (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} q))
    (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p'))
    (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} q'))
    (isLeftAdjointableSquare_sheafDirectImage_of_isPullback hp hPB)
    adjQ adjQ' e m hb

end TypeUHomotopySheaf

/-! ### Section 3: `IsUniversallyClosed` Variants (HTT Definition 7.3.1.14) -/

section SmallIsUniversallyClosedForms

variable {X' X Y' Y : Type (u + 1)}
  [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
  [Small.{u} X'] [Small.{u} X] [Small.{u} Y'] [Small.{u} Y]
  [T35Space X]

/-- **Unconditional arbitrary-base truncated-sheaf proper base change
(`u`-small `T35Space`, `IsUniversallyClosed` form, HTT Definition 7.3.1.14).** -/
theorem unconditional_truncatedObjects_baseChange_of_isUniversallyClosed_t35Space_small
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsUniversallyClosed (TopCat.ofHom p))
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    (k : ℤ) :
    let hComm := (isPullback_topCat_data hPB).1
    let PX' := truncatedObjectProperty k (sheavesOfSpace X' spaces.{u} : SSet.{u + 1})
    let PX := truncatedObjectProperty k (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
    let PY' := truncatedObjectProperty k (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1})
    let PY := truncatedObjectProperty k (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})
    let η := strictSquareIso (sheafDirectImage_square spaces.{u} hComm)
    IsLeftAdjointable
      (NatIso.ofComponents
        (fun x : PX'.FullSubcategory ↦ ObjectProperty.isoMk PY (η.app x.obj))
        (fun f ↦ by
          ext
          exact η.hom.naturality f.hom) :
        PX.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage q' spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism q') k x.property) ⋙
          PY.lift (PX.ι ⋙ mapHomotopyCategory (sheafDirectImage p spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism p) k x.property) ≅
        PY'.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage p' spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism p') k x.property) ⋙
          PY.lift (PY'.ι ⋙ mapHomotopyCategory (sheafDirectImage q spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism q) k x.property)) :=
  unconditional_truncatedObjects_baseChange_of_isPullback_t35Space_small
    ((isUniversallyClosed_iff_isProperMap (TopCat.ofHom p)).1 hp) hPB k

/-- **Unconditional arbitrary-base Eilenberg–MacLane proper base change
(`u`-small `T35Space`, `IsUniversallyClosed` form, HTT Definition 7.3.1.14).** -/
theorem unconditional_eilenbergMacLane_baseChange_of_isUniversallyClosed_t35Space_small
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsUniversallyClosed (TopCat.ofHom p))
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    (adjQ : mapHomotopyCategory (sheafPullback q) ⊣
      mapHomotopyCategory (sheafDirectImage q spaces.{u}))
    (adjQ' : mapHomotopyCategory (sheafPullback q') ⊣
      mapHomotopyCategory (sheafDirectImage q' spaces.{u}))
    {n : ℕ} {t K : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} {e : Edge t K}
    (he : IsEilenbergMacLaneObject n (arrowVertexOfEdge e)) :
    let hAdj := isLeftAdjointableSquare_sheafDirectImage_of_isPullback_t35Space_small
      ((isUniversallyClosed_iff_isProperMap (TopCat.ofHom p)).1 hp) hPB
    IsEilenbergMacLaneObject n (arrowVertexOfEdge (e.map (sheafPullback q'))) ∧
      IsTruncatedObject (n : ℤ)
        ((sheafPullback q).app (op ⦋0⦌) ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) K)) ∧
      IsTruncatedObject (n : ℤ)
        ((sheafDirectImage p' spaces.{u}).app (op ⦋0⦌) ((sheafPullback q').app (op ⦋0⦌) K)) ∧
      IsFinal (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1})
        ((sheafPullback q).app (op ⦋0⦌) ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) t)) ∧
      IsFinal (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1})
        ((sheafDirectImage p' spaces.{u}).app (op ⦋0⦌) ((sheafPullback q').app (op ⦋0⦌) t)) ∧
      homMk ((e.map (sheafDirectImage p spaces.{u})).map (sheafPullback q)) ≫
          (pushPullObjIso adjQ adjQ' hAdj K).hom =
        (pushPullObjIso adjQ adjQ' hAdj t).hom ≫
          homMk ((e.map (sheafPullback q')).map (sheafDirectImage p' spaces.{u})) :=
  unconditional_eilenbergMacLane_baseChange_of_isPullback_t35Space_small
    ((isUniversallyClosed_iff_isProperMap (TopCat.ofHom p)).1 hp) hPB adjQ adjQ' he

/-- **Unconditional arbitrary-base sheaf-cohomology base-change bijection
(`u`-small `T35Space`, `IsUniversallyClosed` form, HTT Definition 7.3.1.14).** -/
def unconditional_cohomology_baseChange_equiv_of_isUniversallyClosed_t35Space_small
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsUniversallyClosed (TopCat.ofHom p))
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    (adjQ : mapHomotopyCategory (sheafPullback q) ⊣
      mapHomotopyCategory (sheafDirectImage q spaces.{u}))
    (adjQ' : mapHomotopyCategory (sheafPullback q') ⊣
      mapHomotopyCategory (sheafDirectImage q' spaces.{u}))
    (adjP' : mapHomotopyCategory (sheafPullback p') ⊣
      mapHomotopyCategory (sheafDirectImage p' spaces.{u}))
    {tY' : (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htY' : IsFinal (sheavesOfSpace Y' spaces.{u} : SSet.{u + 1}) tY')
    {tX' : (sheavesOfSpace X' spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htX' : IsFinal (sheavesOfSpace X' spaces.{u} : SSet.{u + 1}) tX')
    (K : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    (HomotopyCategory.mk tY' ⟶
        HomotopyCategory.mk
          ((sheafPullback q).app (op ⦋0⦌) ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) K))) ≃
      (HomotopyCategory.mk tX' ⟶
        HomotopyCategory.mk ((sheafPullback q').app (op ⦋0⦌) K)) :=
  unconditional_cohomology_baseChange_equiv_of_isPullback_t35Space_small
    ((isUniversallyClosed_iff_isProperMap (TopCat.ofHom p)).1 hp) hPB
    adjQ adjQ' adjP' htY' htX' K

/-- **Unconditional arbitrary-base homotopy-sheaf compatibility
(`u`-small `T35Space`, `IsUniversallyClosed` form, HTT Definition 7.3.1.14).** -/
theorem unconditional_homotopySheaf_inverseImage_baseChange_of_isUniversallyClosed_t35Space_small
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsUniversallyClosed (TopCat.ofHom p))
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    (adjQ : mapHomotopyCategory (sheafPullback q) ⊣
      mapHomotopyCategory (sheafDirectImage q spaces.{u}))
    (adjQ' : mapHomotopyCategory (sheafPullback q') ⊣
      mapHomotopyCategory (sheafDirectImage q' spaces.{u}))
    {t K : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (e : Edge t K) (m : ℕ)
    {k : (∂Δ[m + 1] : SSet.{u + 1}) _⦋0⦌}
    {s : (simplicialOvercategory
      (SSet.const ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) t) :
        (Δ[0] : SSet.{u + 1}) ⟶ (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}))) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) t))) s}
    (hb : IsRelativeSphereHomotopyGroup (e.map (sheafDirectImage p spaces.{u})) m k b) :
    let hAdj := isLeftAdjointableSquare_sheafDirectImage_of_isPullback_t35Space_small
      ((isUniversallyClosed_iff_isProperMap (TopCat.ofHom p)).1 hp) hPB
    IsRelativeSphereHomotopyGroup
        ((e.map (sheafDirectImage p spaces.{u})).map (sheafPullback q)) m k
        ((b.map (pointSliceMap (sheafPullback q)
          ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) t))).ofEq
          (pointSliceMap_id (sheafPullback q)
            ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) t)) rfl) ∧
      homMk ((e.map (sheafDirectImage p spaces.{u})).map (sheafPullback q)) ≫
          (pushPullObjIso adjQ adjQ' hAdj K).hom =
        (pushPullObjIso adjQ adjQ' hAdj t).hom ≫
          homMk ((e.map (sheafPullback q')).map (sheafDirectImage p' spaces.{u})) :=
  unconditional_homotopySheaf_inverseImage_baseChange_of_isPullback_t35Space_small
    ((isUniversallyClosed_iff_isProperMap (TopCat.ofHom p)).1 hp) hPB adjQ adjQ' e m hb

end SmallIsUniversallyClosedForms

section TypeUIsUniversallyClosedForms

variable {X' X Y' Y : Type u}
  [TopologicalSpace X'] [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
  [T2Space X] [LocallyCompactSpace X]

/-- **Unconditional arbitrary-base truncated-sheaf proper base change
(`Type u`, locally compact Hausdorff `X`, `IsUniversallyClosed` form, HTT Definition 7.3.1.14).** -/
theorem unconditional_truncatedObjects_baseChange_of_isUniversallyClosed
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsUniversallyClosed (TopCat.ofHom p))
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    (k : ℤ) :
    let pu := uliftContinuousMap.{u, u + 1} p
    let qu := uliftContinuousMap.{u, u + 1} q
    let p'u := uliftContinuousMap.{u, u + 1} p'
    let q'u := uliftContinuousMap.{u, u + 1} q'
    let hComm : ∀ w : ULift.{u + 1} X', pu (q'u w) = qu (p'u w) :=
      fun w ↦ congrArg ULift.up ((isPullback_topCat_data hPB).1 w.down)
    let PX' := truncatedObjectProperty k (sheavesOfSpace (ULift.{u + 1} X') spaces.{u} : SSet.{u + 1})
    let PX := truncatedObjectProperty k (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
    let PY' := truncatedObjectProperty k (sheavesOfSpace (ULift.{u + 1} Y') spaces.{u} : SSet.{u + 1})
    let PY := truncatedObjectProperty k (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1})
    let η := strictSquareIso (sheafDirectImage_square spaces.{u} hComm)
    IsLeftAdjointable
      (NatIso.ofComponents
        (fun x : PX'.FullSubcategory ↦ ObjectProperty.isoMk PY (η.app x.obj))
        (fun f ↦ by
          ext
          exact η.hom.naturality f.hom) :
        PX.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage q'u spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism q'u) k x.property) ⋙
          PY.lift (PX.ι ⋙ mapHomotopyCategory (sheafDirectImage pu spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism pu) k x.property) ≅
        PY'.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage p'u spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism p'u) k x.property) ⋙
          PY.lift (PY'.ι ⋙ mapHomotopyCategory (sheafDirectImage qu spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism qu) k x.property)) :=
  unconditional_truncatedObjects_baseChange
    ((isUniversallyClosed_iff_isProperMap (TopCat.ofHom p)).1 hp) hPB k

/-- **Unconditional arbitrary-base Eilenberg–MacLane proper base change
(`Type u`, locally compact Hausdorff `X`, `IsUniversallyClosed` form, HTT Definition 7.3.1.14).** -/
theorem unconditional_eilenbergMacLane_baseChange_of_isUniversallyClosed
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsUniversallyClosed (TopCat.ofHom p))
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    (adjQ : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} q)) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} q) spaces.{u}))
    (adjQ' : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} q')) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} q') spaces.{u}))
    {n : ℕ}
    {t K : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {e : Edge t K} (he : IsEilenbergMacLaneObject n (arrowVertexOfEdge e)) :
    let pu := uliftContinuousMap.{u, u + 1} p
    let qu := uliftContinuousMap.{u, u + 1} q
    let p'u := uliftContinuousMap.{u, u + 1} p'
    let q'u := uliftContinuousMap.{u, u + 1} q'
    let hAdj := isLeftAdjointableSquare_sheafDirectImage_of_isUniversallyClosed hp hPB
    IsEilenbergMacLaneObject n (arrowVertexOfEdge (e.map (sheafPullback q'u))) ∧
      IsTruncatedObject (n : ℤ)
        ((sheafPullback qu).app (op ⦋0⦌) ((sheafDirectImage pu spaces.{u}).app (op ⦋0⦌) K)) ∧
      IsTruncatedObject (n : ℤ)
        ((sheafDirectImage p'u spaces.{u}).app (op ⦋0⦌) ((sheafPullback q'u).app (op ⦋0⦌) K)) ∧
      IsFinal (sheavesOfSpace (ULift.{u + 1} Y') spaces.{u} : SSet.{u + 1})
        ((sheafPullback qu).app (op ⦋0⦌) ((sheafDirectImage pu spaces.{u}).app (op ⦋0⦌) t)) ∧
      IsFinal (sheavesOfSpace (ULift.{u + 1} Y') spaces.{u} : SSet.{u + 1})
        ((sheafDirectImage p'u spaces.{u}).app (op ⦋0⦌) ((sheafPullback q'u).app (op ⦋0⦌) t)) ∧
      homMk ((e.map (sheafDirectImage pu spaces.{u})).map (sheafPullback qu)) ≫
          (pushPullObjIso adjQ adjQ' hAdj K).hom =
        (pushPullObjIso adjQ adjQ' hAdj t).hom ≫
          homMk ((e.map (sheafPullback q'u)).map (sheafDirectImage p'u spaces.{u})) :=
  unconditional_eilenbergMacLane_baseChange
    ((isUniversallyClosed_iff_isProperMap (TopCat.ofHom p)).1 hp) hPB adjQ adjQ' he

/-- **Unconditional arbitrary-base sheaf-cohomology base-change bijection
(`Type u`, locally compact Hausdorff `X`, `IsUniversallyClosed` form, HTT Definition 7.3.1.14).** -/
def unconditional_cohomology_baseChange_equiv_of_isUniversallyClosed
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsUniversallyClosed (TopCat.ofHom p))
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    (adjQ : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} q)) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} q) spaces.{u}))
    (adjQ' : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} q')) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} q') spaces.{u}))
    (adjP' : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} p')) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} p') spaces.{u}))
    {tY' : (sheavesOfSpace (ULift.{u + 1} Y') spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htY' : IsFinal (sheavesOfSpace (ULift.{u + 1} Y') spaces.{u} : SSet.{u + 1}) tY')
    {tX' : (sheavesOfSpace (ULift.{u + 1} X') spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (htX' : IsFinal (sheavesOfSpace (ULift.{u + 1} X') spaces.{u} : SSet.{u + 1}) tX')
    (K : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    (HomotopyCategory.mk tY' ⟶
        HomotopyCategory.mk
          ((sheafPullback (uliftContinuousMap.{u, u + 1} q)).app (op ⦋0⦌)
            ((sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}).app (op ⦋0⦌) K))) ≃
      (HomotopyCategory.mk tX' ⟶
        HomotopyCategory.mk
          ((sheafPullback (uliftContinuousMap.{u, u + 1} q')).app (op ⦋0⦌) K)) :=
  unconditional_cohomology_baseChange_equiv
    ((isUniversallyClosed_iff_isProperMap (TopCat.ofHom p)).1 hp) hPB
    adjQ adjQ' adjP' htY' htX' K

/-- **Unconditional arbitrary-base homotopy-sheaf compatibility
(`Type u`, locally compact Hausdorff `X`, `IsUniversallyClosed` form, HTT Definition 7.3.1.14).** -/
theorem unconditional_homotopySheaf_inverseImage_baseChange_of_isUniversallyClosed
    {p : C(X, Y)} {q : C(Y', Y)} {p' : C(X', Y')} {q' : C(X', X)}
    (hp : IsUniversallyClosed (TopCat.ofHom p))
    (hPB : CategoryTheory.IsPullback (TopCat.ofHom q') (TopCat.ofHom p')
      (TopCat.ofHom p) (TopCat.ofHom q))
    (adjQ : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} q)) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} q) spaces.{u}))
    (adjQ' : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} q')) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} q') spaces.{u}))
    {t K : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (e : Edge t K) (m : ℕ)
    {k : (∂Δ[m + 1] : SSet.{u + 1}) _⦋0⦌}
    {s : (simplicialOvercategory
      (SSet.const
        ((sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}).app (op ⦋0⦌) t) :
        (Δ[0] : SSet.{u + 1}) ⟶
          (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}))) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id
      ((sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}).app (op ⦋0⦌) t))) s}
    (hb : IsRelativeSphereHomotopyGroup
      (e.map (sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u})) m k b) :
    let pu := uliftContinuousMap.{u, u + 1} p
    let qu := uliftContinuousMap.{u, u + 1} q
    let p'u := uliftContinuousMap.{u, u + 1} p'
    let q'u := uliftContinuousMap.{u, u + 1} q'
    let hAdj := isLeftAdjointableSquare_sheafDirectImage_of_isUniversallyClosed hp hPB
    IsRelativeSphereHomotopyGroup
        ((e.map (sheafDirectImage pu spaces.{u})).map (sheafPullback qu)) m k
        ((b.map (pointSliceMap (sheafPullback qu)
          ((sheafDirectImage pu spaces.{u}).app (op ⦋0⦌) t))).ofEq
          (pointSliceMap_id (sheafPullback qu)
            ((sheafDirectImage pu spaces.{u}).app (op ⦋0⦌) t)) rfl) ∧
      homMk ((e.map (sheafDirectImage pu spaces.{u})).map (sheafPullback qu)) ≫
          (pushPullObjIso adjQ adjQ' hAdj K).hom =
        (pushPullObjIso adjQ adjQ' hAdj t).hom ≫
          homMk ((e.map (sheafPullback q'u)).map (sheafDirectImage p'u spaces.{u})) :=
  unconditional_homotopySheaf_inverseImage_baseChange
    ((isUniversallyClosed_iff_isProperMap (TopCat.ofHom p)).1 hp) hPB adjQ adjQ' e m hb

end TypeUIsUniversallyClosedForms

/-! ### Section 4: `PullbackSpace p q` Truncated and Homotopy-Sheaf Variants -/

section PullbackSpaceForms

variable {X Y' Y : Type u}
  [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Y]
  [T2Space X] [LocallyCompactSpace X]

/-- **Unconditional arbitrary-base truncated-sheaf proper base change on `PullbackSpace p q`.** -/
theorem unconditional_pullbackSpace_truncatedObjects_baseChange
    (p : C(X, Y)) (q : C(Y', Y)) (hp : IsProperMap p) (k : ℤ) :
    let pu := uliftContinuousMap.{u, u + 1} p
    let qu := uliftContinuousMap.{u, u + 1} q
    let p'u := uliftContinuousMap.{u, u + 1} (pullbackFst p q)
    let q'u := uliftContinuousMap.{u, u + 1} (pullbackSnd p q)
    let hComm : ∀ w : ULift.{u + 1} (PullbackSpace p q), pu (q'u w) = qu (p'u w) :=
      fun w ↦ congrArg ULift.up (pullbackSpace_comm p q w.down)
    let PX' := truncatedObjectProperty k
      (sheavesOfSpace (ULift.{u + 1} (PullbackSpace p q)) spaces.{u} : SSet.{u + 1})
    let PX := truncatedObjectProperty k
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})
    let PY' := truncatedObjectProperty k
      (sheavesOfSpace (ULift.{u + 1} Y') spaces.{u} : SSet.{u + 1})
    let PY := truncatedObjectProperty k
      (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1})
    let η := strictSquareIso (sheafDirectImage_square spaces.{u} hComm)
    IsLeftAdjointable
      (NatIso.ofComponents
        (fun x : PX'.FullSubcategory ↦ ObjectProperty.isoMk PY (η.app x.obj))
        (fun f ↦ by
          ext
          exact η.hom.naturality f.hom) :
        PX.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage q'u spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism q'u) k x.property) ⋙
          PY.lift (PX.ι ⋙ mapHomotopyCategory (sheafDirectImage pu spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism pu) k x.property) ≅
        PY'.lift (PX'.ι ⋙ mapHomotopyCategory (sheafDirectImage p'u spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism p'u) k x.property) ⋙
          PY.lift (PY'.ι ⋙ mapHomotopyCategory (sheafDirectImage qu spaces.{u}))
            (fun x ↦ isTruncatedObject_pushforward (sheafGeometricMorphism qu) k x.property)) :=
  unconditional_truncatedObjects_baseChange hp (isPullback_pullbackSpace p q).flip k

/-- **Unconditional arbitrary-base homotopy-sheaf compatibility on `PullbackSpace p q`.** -/
theorem unconditional_pullbackSpace_homotopySheaf_inverseImage_baseChange
    (p : C(X, Y)) (q : C(Y', Y)) (hp : IsProperMap p)
    (adjQ : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} q)) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} q) spaces.{u}))
    (adjQ' : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} (pullbackSnd p q))) ⊣
      mapHomotopyCategory
        (sheafDirectImage (uliftContinuousMap.{u, u + 1} (pullbackSnd p q)) spaces.{u}))
    {t K : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (e : Edge t K) (m : ℕ)
    {k : (∂Δ[m + 1] : SSet.{u + 1}) _⦋0⦌}
    {s : (simplicialOvercategory
      (SSet.const
        ((sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}).app (op ⦋0⦌) t) :
        (Δ[0] : SSet.{u + 1}) ⟶
          (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}))) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id
      ((sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u}).app (op ⦋0⦌) t))) s}
    (hb : IsRelativeSphereHomotopyGroup
      (e.map (sheafDirectImage (uliftContinuousMap.{u, u + 1} p) spaces.{u})) m k b) :
    let pu := uliftContinuousMap.{u, u + 1} p
    let qu := uliftContinuousMap.{u, u + 1} q
    let p'u := uliftContinuousMap.{u, u + 1} (pullbackFst p q)
    let q'u := uliftContinuousMap.{u, u + 1} (pullbackSnd p q)
    let hPB := (isPullback_pullbackSpace p q).flip
    let hAdj := isLeftAdjointableSquare_sheafDirectImage_of_isPullback hp hPB
    IsRelativeSphereHomotopyGroup
        ((e.map (sheafDirectImage pu spaces.{u})).map (sheafPullback qu)) m k
        ((b.map (pointSliceMap (sheafPullback qu)
          ((sheafDirectImage pu spaces.{u}).app (op ⦋0⦌) t))).ofEq
          (pointSliceMap_id (sheafPullback qu)
            ((sheafDirectImage pu spaces.{u}).app (op ⦋0⦌) t)) rfl) ∧
      homMk ((e.map (sheafDirectImage pu spaces.{u})).map (sheafPullback qu)) ≫
          (pushPullObjIso adjQ adjQ' hAdj K).hom =
        (pushPullObjIso adjQ adjQ' hAdj t).hom ≫
          homMk ((e.map (sheafPullback q'u)).map (sheafDirectImage p'u spaces.{u})) :=
  unconditional_homotopySheaf_inverseImage_baseChange hp (isPullback_pullbackSpace p q).flip
    adjQ adjQ' e m hb

end PullbackSpaceForms

end

end HigherToposTheory.ClassicalProperBaseChangeWrappers
