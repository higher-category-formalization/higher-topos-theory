module

public import HigherToposTheory.Chapter5.ExponentialAdjunctions
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.ClosedBaseChange
public import HigherToposTheory.Chapter7.CoherentProperGlobalSections
public import HigherToposTheory.Chapter7.InverseImageSheaves
public import HigherToposTheory.Chapter7.CompactGlobalSections
public import HigherToposTheory.Chapter7.LeftAdjointableReflections

import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter7.LeftAdjointableReflections
import all HigherToposTheory.Chapter7.CoherentProperGlobalSections

import HigherToposTheory.Chapter4.QuillenTheoremA
import all HigherToposTheory.Chapter6.GroupoidResolutionMappings
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter6.Hypercoverings
import HigherToposTheory.Chapter6.CanonicalTopologies
import HigherToposTheory.Chapter6.FunctorFamilies
import all HigherToposTheory.Chapter7.SheafKSheafEquivalence
import HigherToposTheory.Chapter7.ProperGeometricMorphisms
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.InfinityToposTruncatedLocality
import HigherToposTheory.Chapter7.SheafTopos
import HigherToposTheory.Chapter7.ToposFilteredColimits

/-!
# Global sections on a compact Hausdorff space and change of coefficients

This file proves the left adjointability step in the proof of
[HTT Corollary 7.3.4.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=792). Let `X` be a
compact Hausdorff space and `f ⊣ g` an adjunction of ∞-categories `f : A ⟶ B`, `g : B ⟶ A` with
`f` left exact. The square
```
  Shv(X; B) --(- ≫ g)--> Shv(X; A)
      |Γ                     |Γ
      B  -------- g -------> A
```
is left adjointable: composition with `g` has a left adjoint `L`, and the push-pull
transformation `f(Γ F) ⟶ Γ(L F)` is an isomorphism.

## Proof

We follow the printed proof, with full subcategories of `Fun(N(K(X) ∪ U(X))ᵒᵖ, -)` in place of the
correspondence `M`. The printed proof places `M_K` in `M_{N(U(X))ᵒᵖ}` and swaps the labels `φ_K`
and `φ_U`. Here `K`-sheaves are indexed by compact sets and sheaves by open sets, as on Hub #3668.
1. Composition with `g` preserves sheaves, since `g` preserves limits. Composition with `f`
   preserves `K`-sheaves, since `f` preserves finite limits and filtered colimits.
2. On `Shv_KU(X; -)`, the functor `mixedRight` restricts to open sets, composes with `g` and
   extends to compact sets. The functor `mixedLeft` restricts to compact sets, composes with `f`
   and extends to open sets. The restrictions to compact sets are pointwise right Kan extensions,
   and the restrictions to open sets are pointwise left Kan extensions (Theorem 7.3.4.9). So the
   restriction maps give bijections of homotopy classes
   `[mixedLeft F, G] ≃ [f ∘ F|_K, G|_K] ≃ [F|_K, g ∘ G|_K] ≃ [F, mixedRight G]`, natural in `F` and
   `G` (`restrictionAdjunction`).
3. Global sections are evaluation at the compact set `X`. Since `mixedLeft F` agrees with `f ∘ F` on
   compact sets, the push-pull transformation is the identity of `f(F(X))`.
4. The restriction `Shv_KU(X; -) ⟶ Shv(X; -)` is an equivalence, so the square on sheaves is
   left adjointable.

## Comparison with the printed statement

HTT Corollary 7.3.4.11 states that `Γ : Shv(X) ⟶ 𝒮` is proper. Its proof identifies the pullback
of `Shv(X) ⟶ 𝒮` along a geometric morphism `𝒴'' ⟶ 𝒴'` with `Shv(X; 𝒴'') ⟶ Shv(X; 𝒴')`, by
Theorem 7.3.3.9, and then proves the left adjointability above. This file proves that second step.
The identification with pullbacks in `RTop`, and so the properness statement, needs
Theorem 7.3.3.9 and is not proved here. The ledger item stays open.

The printed proof takes ∞-topoi as coefficients. Here the hypotheses are only those that the
proof uses: small filtered colimits in `A` and `B` exist and are left exact, and `B` has small
limits. No limits in `A` are assumed. For a geometric morphism of ∞-topoi the filtered-colimit
hypotheses hold by HTT Example 7.3.4.7. Small limits of the source hold for ∞-topoi in the universe
`u + 1` (`isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff_geometricMorphism`), and are
a hypothesis in general
(`isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff_of_admitsSmallLimits`).

## Main results

* `exists_pushPullTransform_restrictionAdjunction_app_eq_eqToHom`: for a square through
  restrictions, the push-pull transformation is an identity.
* `exists_pushPullTransform_mixedGlobalSections_eq_eqToHom`: the push-pull transformation of the
  square on `Shv_KU(X; -)` is the identity of `f(F(X)) = (mixedLeft F)(X)`.
* `isLeftAdjointableSquare_mixedGlobalSections`: the square on `Shv_KU(X; -)`.
* `isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff`: the square on `Shv(X; -)`.
* `isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff_geometricMorphism`: the square for
  a geometric morphism of ∞-topoi.
* `isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff_constantSheafFunctor`: the square
  for `Γ : Shv(Y) ⟶ 𝒮`.

The suffix `compactHausdorff` distinguishes these from the coherent analogues in
`HigherToposTheory.CoherentProperGlobalSections`.

## References

This follows the sketch in Yonoha's body of Hub #4071. The Lean route is adapted from
[Yonoha's higher implementation adapter](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4071#issuecomment-8027788096).
Its §1 gives the postcomposition maps and both preservation lemmas: `isSheaf_post_right` (here
`IsSheaf.comp_of_isQuasicategoryLeftAdjoint` of `CoherentProperGlobalSections`),
`isKSheaf_post_left` (here `isKSheaf_comp_of_isLeftExact`), and `rightMap` and `leftMap` (here
`mixedRight` and `mixedLeft`). Its §2 gives the left Kan extension bijection
(`bijective_mapHomotopyCategory_pre_of_isPointwiseLeftKan`), and its §3 gives the comparison `θ`
(`compareLeft`). Its `postFull`, and the pasting lemmas, are those of
`CoherentProperGlobalSections` (Book PR #1802), which proves the analogue for coherent spaces.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet TopologicalSpace
open HigherToposTheory.PointwiseKanExtension HigherToposTheory.KSheafLocality
open HigherToposTheory.FunctorFilteredColimits HigherToposTheory.CompactOrOpen
open scoped Simplicial

universe u v

namespace HigherToposTheory.CompactGlobalSectionsMate

noncomputable section

section LeftKan

variable {B D : SSet.{u}} [B.Quasicategory] [D.Quasicategory]
  (P : ObjectProperty B.HomotopyCategory) (F G : B ⟶ D)

/-- Restriction to a full subcategory is a trivial Kan fibration on the right mapping spaces out of
a pointwise left Kan extension. This is the absolute case of
`trivialKanFibrations_rightMappingSpaceRestriction_of_pointwise`. -/
theorem trivialKanFibrations_rightMappingSpace_pre_of_isPointwiseLeftKan
    (hF : FullInclusionKanExtension.IsPointwiseLeftKan P F) :
    trivialKanFibrations (rightMappingSpaceMap ((pre (fullSubcategory B P).ι).app D)
      (functionSpaceVertexEquiv B D F) (functionSpaceVertexEquiv B D G)) := by
  refine GroupoidResolution.absolute_restriction P F G ⟨rfl, terminal.hom_ext _ _, fun x ↦ ?_⟩
  rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
    ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
  exact hF x

/-- Restriction along a full subcategory inclusion induces a bijection on homotopy-category Homs out
of any pointwise left Kan extension. -/
theorem bijective_mapHomotopyCategory_pre_of_isPointwiseLeftKan
    (hF : FullInclusionKanExtension.IsPointwiseLeftKan P F) :
    Function.Bijective
      ((mapHomotopyCategory ((pre (fullSubcategory B P).ι).app D)).map
        (X := HomotopyCategory.mk (functionSpaceVertexEquiv B D F))
        (Y := HomotopyCategory.mk (functionSpaceVertexEquiv B D G))) := by
  let : ((ihom B).obj D).Quasicategory := quasicategory_ihom B D
  let : ((ihom (fullSubcategory B P : SSet.{u})).obj D).Quasicategory := quasicategory_ihom _ D
  exact bijective_mapHomotopyCategory_of_geometric_rightMappingSpace _ _ _
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations
      (trivialKanFibrations_rightMappingSpace_pre_of_isPointwiseLeftKan P F G hF))

end LeftKan

/-! ### An adjunction between full subcategories, from restrictions -/

section Categorical

variable {MA MB FA FB KB UA : Type*} [Category* MA] [Category* MB] [Category* FA] [Category* FB]
  [Category* KB] [Category* UA]
  {iA : MA ⥤ FA} {iB : MB ⥤ FB} (hiA : iA.FullyFaithful) (hiB : iB.FullyFaithful)
  {fW : FA ⥤ FB} {gW : FB ⥤ FA} (aW : fW ⊣ gW)
  {rK : FB ⥤ KB} {rU : FA ⥤ UA} {Λ : MA ⥤ MB} {ρ : MB ⥤ MA}
  (hK : iA ⋙ fW ⋙ rK = Λ ⋙ iB ⋙ rK) (hU : ρ ⋙ iA ⋙ rU = iB ⋙ gW ⋙ rU)
  (bijK : ∀ (x : FB) (n : MB), Function.Bijective (rK.map (X := x) (Y := iB.obj n)))
  (bijU : ∀ (m : MA) (y : FA), Function.Bijective (rU.map (X := iA.obj m) (Y := y)))

include bijK in
/-- The comparison `θ_m : f(m) ⟶ Λ(m)`: the unique morphism whose restriction along `rK` is the
identity. -/
def compareLeft (m : MA) : fW.obj (iA.obj m) ⟶ iB.obj (Λ.obj m) :=
  (Equiv.ofBijective _ (bijK _ _)).symm (eqToHom (Functor.congr_obj hK m))

theorem rK_map_compareLeft (m : MA) :
    rK.map (compareLeft hK bijK m) = eqToHom (Functor.congr_obj hK m) :=
  (Equiv.ofBijective _ (bijK _ _)).apply_symm_apply _

include bijU in
/-- The comparison `σ_n : ρ(n) ⟶ g(n)`: the unique morphism whose restriction along `rU` is the
identity. -/
def compareRight (n : MB) : iA.obj (ρ.obj n) ⟶ gW.obj (iB.obj n) :=
  (Equiv.ofBijective _ (bijU _ _)).symm (eqToHom (Functor.congr_obj hU n))

theorem rU_map_compareRight (n : MB) :
    rU.map (compareRight hU bijU n) = eqToHom (Functor.congr_obj hU n) :=
  (Equiv.ofBijective _ (bijU _ _)).apply_symm_apply _

theorem compareRight_naturality {n n' : MB} (k : n ⟶ n') :
    iA.map (ρ.map k) ≫ compareRight hU bijU n' = compareRight hU bijU n ≫ gW.map (iB.map k) := by
  apply (bijU _ _).1
  rw [Functor.map_comp, Functor.map_comp, rU_map_compareRight, rU_map_compareRight]
  have h := Functor.congr_hom hU k
  simp only [Functor.comp_map] at h
  rw [h]
  simp

private theorem bijective_comp_eqToHom {C : Type*} [Category* C] {x y z : C} (e : y = z) :
    Function.Bijective (fun h : x ⟶ y ↦ h ≫ eqToHom e) := by
  subst e
  exact ⟨fun a b h ↦ by simpa using h, fun b ↦ ⟨b, by simp⟩⟩

private theorem bijective_eqToHom_comp {C : Type*} [Category* C] {x y z : C} (e : x = y) :
    Function.Bijective (fun h : y ⟶ z ↦ eqToHom e ≫ h) := by
  subst e
  exact ⟨fun a b h ↦ by simpa using h, fun b ↦ ⟨b, by simp⟩⟩

theorem bijective_compareLeft_comp (m : MA) (n : MB) :
    Function.Bijective (fun h : iB.obj (Λ.obj m) ⟶ iB.obj n ↦ compareLeft hK bijK m ≫ h) := by
  have hc : (rK.map (X := fW.obj (iA.obj m)) (Y := iB.obj n)) ∘
      (fun h ↦ compareLeft hK bijK m ≫ h) =
      (fun h ↦ eqToHom (Functor.congr_obj hK m) ≫ h) ∘ rK.map := by
    funext h
    simp [rK_map_compareLeft]
  have h := (bijective_eqToHom_comp (z := rK.obj (iB.obj n))
    (Functor.congr_obj hK m)).comp (bijK (iB.obj (Λ.obj m)) n)
  rw [← hc] at h
  exact (Function.Bijective.of_comp_iff' (bijK _ _) _).1 h

theorem bijective_comp_compareRight (m : MA) (n : MB) :
    Function.Bijective (fun h : iA.obj m ⟶ iA.obj (ρ.obj n) ↦ h ≫ compareRight hU bijU n) := by
  have hc : (rU.map (X := iA.obj m) (Y := gW.obj (iB.obj n))) ∘
      (fun h ↦ h ≫ compareRight hU bijU n) =
      (fun h ↦ h ≫ eqToHom (Functor.congr_obj hU n)) ∘ rU.map := by
    funext h
    simp [rU_map_compareRight]
  have h := (bijective_comp_eqToHom (x := rU.obj (iA.obj m))
    (Functor.congr_obj hU n)).comp (bijU m (iA.obj (ρ.obj n)))
  rw [← hc] at h
  exact (Function.Bijective.of_comp_iff' (bijU _ _) _).1 h

/-- The natural bijection `Hom(Λ m, n) ≃ Hom(m, ρ n)`. -/
def restrictionHomEquiv (m : MA) (n : MB) : (Λ.obj m ⟶ n) ≃ (m ⟶ ρ.obj n) :=
  hiB.homEquiv.trans <| (Equiv.ofBijective _ (bijective_compareLeft_comp hK bijK m n)).trans <|
    (aW.homEquiv _ _).trans <|
      (Equiv.ofBijective _ (bijective_comp_compareRight hU bijU m n)).symm.trans hiA.homEquiv.symm

theorem iA_map_restrictionHomEquiv (m : MA) (n : MB) (h : Λ.obj m ⟶ n) :
    iA.map (restrictionHomEquiv hiA hiB aW hK hU bijK bijU m n h) ≫ compareRight hU bijU n =
      aW.homEquiv _ _ (compareLeft hK bijK m ≫ iB.map h) := by
  simp only [restrictionHomEquiv, Equiv.trans_apply, Functor.FullyFaithful.homEquiv_symm_apply,
    Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.homEquiv_apply]
  exact (Equiv.ofBijective _ (bijective_comp_compareRight hU bijU m n)).apply_symm_apply _

theorem restrictionHomEquiv_naturality (m : MA) (n n' : MB) (k : n ⟶ n') (h : Λ.obj m ⟶ n) :
    restrictionHomEquiv hiA hiB aW hK hU bijK bijU m n' (h ≫ k) =
      restrictionHomEquiv hiA hiB aW hK hU bijK bijU m n h ≫ ρ.map k := by
  apply hiA.map_injective
  apply (bijective_comp_compareRight hU bijU m n').1
  dsimp only
  rw [iA_map_restrictionHomEquiv, Functor.map_comp, ← Category.assoc,
    Adjunction.homEquiv_naturality_right]
  conv_rhs => rw [Functor.map_comp, Category.assoc, compareRight_naturality, ← Category.assoc,
    iA_map_restrictionHomEquiv]

theorem compareLeft_naturality {m' m : MA} (a : m' ⟶ m) :
    compareLeft hK bijK m' ≫ iB.map (Λ.map a) = fW.map (iA.map a) ≫ compareLeft hK bijK m := by
  apply (bijK _ _).1
  rw [Functor.map_comp, Functor.map_comp, rK_map_compareLeft, rK_map_compareLeft]
  have h := Functor.congr_hom hK a
  simp only [Functor.comp_map] at h
  rw [h]
  simp

theorem restrictionHomEquiv_naturality_left (m' m : MA) (n : MB) (a : m' ⟶ m)
    (h : Λ.obj m ⟶ n) :
    restrictionHomEquiv hiA hiB aW hK hU bijK bijU m' n (Λ.map a ≫ h) =
      a ≫ restrictionHomEquiv hiA hiB aW hK hU bijK bijU m n h := by
  apply hiA.map_injective
  apply (bijective_comp_compareRight hU bijU m' n).1
  dsimp only
  rw [iA_map_restrictionHomEquiv, Functor.map_comp, ← Category.assoc, compareLeft_naturality,
    Category.assoc, Adjunction.homEquiv_naturality_left, Functor.map_comp, Category.assoc,
    iA_map_restrictionHomEquiv]

/-- The adjunction `Λ ⊣ ρ` given by `restrictionHomEquiv`. -/
@[expose] def restrictionAdjunction : Λ ⊣ ρ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := restrictionHomEquiv hiA hiB aW hK hU bijK bijU
      homEquiv_naturality_left_symm := fun {m' m n} a g ↦ by
        rw [Equiv.symm_apply_eq, restrictionHomEquiv_naturality_left, Equiv.apply_symm_apply]
      homEquiv_naturality_right := fun {m n n'} h k ↦
        restrictionHomEquiv_naturality hiA hiB aW hK hU bijK bijU m n n' k h }

/-- The unit of `restrictionAdjunction` at `m` is the unit of `aW` at `m` followed by `g(θ_m)`, up
to the comparison `σ`. -/
theorem iA_map_restrictionAdjunction_unit (m : MA) :
    iA.map ((restrictionAdjunction hiA hiB aW hK hU bijK bijU).unit.app m) ≫
        compareRight hU bijU (Λ.obj m) =
      aW.unit.app (iA.obj m) ≫ gW.map (compareLeft hK bijK m) := by
  have h : (restrictionAdjunction hiA hiB aW hK hU bijK bijU).unit.app m =
      restrictionHomEquiv hiA hiB aW hK hU bijK bijU m (Λ.obj m) (𝟙 _) :=
    rfl
  rw [h]
  exact (iA_map_restrictionHomEquiv hiA hiB aW hK hU bijK bijU m (Λ.obj m) (𝟙 _)).trans
    (by rw [CategoryTheory.Functor.map_id, Category.comp_id, Adjunction.homEquiv_unit])

/-- **The push-pull transformation of a square through restrictions is an identity.** Suppose that
the evaluations `pA`, `pB` factor through both restrictions, compatibly with `aW` and with an
adjunction `fo ⊣ go`. Then for the square `ρ ⋙ pA = pB ⋙ go` and the adjunctions `fo ⊣ go` and
`restrictionAdjunction`, the component of the push-pull transformation at `m` is the identity of
`fo (pA m) = pB (Λ m)`. -/
theorem exists_pushPullTransform_restrictionAdjunction_app_eq_eqToHom {A' B' : Type*}
    [Category* A'] [Category* B']
    {fo : A' ⥤ B'} {go : B' ⥤ A'} (a : fo ⊣ go) {evU : UA ⥤ A'} {evK : KB ⥤ B'}
    {pA : MA ⥤ A'} {pB : MB ⥤ B'} {evA : FA ⥤ A'} {evB : FB ⥤ B'}
    (hpA : pA = iA ⋙ evA) (hpB : pB = iB ⋙ evB) (hevA : evA = rU ⋙ evU)
    (hevB : evB = rK ⋙ evK) (hf : fW ⋙ evB = evA ⋙ fo) (hg : gW ⋙ evA = evB ⋙ go)
    (hunit : ∀ x : FA, ∃ e : go.obj (fo.obj (evA.obj x)) = evA.obj (gW.obj (fW.obj x)),
      evA.map (aW.unit.app x) = a.unit.app (evA.obj x) ≫ eqToHom e)
    (hsq : ρ ⋙ pA = pB ⋙ go) (m : MA) :
    ∃ e : fo.obj (pA.obj m) = pB.obj (Λ.obj m),
      (pushPullTransform a (restrictionAdjunction hiA hiB aW hK hU bijK bijU) (eqToIso hsq).hom).app
        m = eqToHom e := by
  subst hpA hpB hevA hevB
  let adj := restrictionAdjunction hiA hiB aW hK hU bijK bijU
  have h0 : fo.obj (evU.obj (rU.obj (iA.obj m))) = evK.obj (rK.obj (iB.obj (Λ.obj m))) := by
    have h1 := Functor.congr_obj hf (iA.obj m)
    have h2 := congrArg evK.obj (Functor.congr_obj hK m)
    simp only [Functor.comp_obj] at h1 h2
    exact h1.symm.trans h2
  refine ⟨h0, ?_⟩
  apply (a.homEquiv _ _).injective
  refine (adj_homEquiv_pushPullTransform a adj _ m).trans ?_
  rw [Adjunction.homEquiv_unit, eqToHom_map]
  -- The unit of `adj`, evaluated.
  have hu := congrArg (fun k ↦ evU.map (rU.map k))
    (iA_map_restrictionAdjunction_unit hiA hiB aW hK hU bijK bijU m)
  obtain ⟨e, he⟩ := hunit (iA.obj m)
  simp only [Functor.map_comp, rU_map_compareRight, eqToHom_map] at hu
  simp only [Functor.comp_map] at he
  rw [he] at hu
  have hθ := Functor.congr_hom hg (compareLeft hK bijK m)
  simp only [Functor.comp_map, rK_map_compareLeft, eqToHom_map] at hθ
  rw [hθ] at hu
  simp only [eqToHom_trans, Category.assoc] at hu
  rw [comp_eqToHom_iff] at hu
  simp only [Functor.comp_map, eqToIso.hom, eqToHom_app]
  change evU.map (rU.map (iA.map
    ((restrictionAdjunction hiA hiB aW hK hU bijK bijU).unit.app m))) ≫ _ = _
  rw [hu]
  simp only [eqToHom_trans, Category.assoc]
  rfl

include hiA hiB aW hK hU bijK bijU in
/-- **The mate of a square through restrictions.** Suppose that the evaluations `pA`, `pB` factor
through both restrictions, compatibly with `aW` and with an adjunction `fo ⊣ go`. Then the square
`ρ ⋙ pA = pB ⋙ go` is left adjointable, and its push-pull transformation is an identity. -/
theorem isLeftAdjointable_of_restrictions {A' B' : Type*} [Category* A'] [Category* B']
    {fo : A' ⥤ B'} {go : B' ⥤ A'} (a : fo ⊣ go) {evU : UA ⥤ A'} {evK : KB ⥤ B'}
    {pA : MA ⥤ A'} {pB : MB ⥤ B'} {evA : FA ⥤ A'} {evB : FB ⥤ B'}
    (hpA : pA = iA ⋙ evA) (hpB : pB = iB ⋙ evB) (hevA : evA = rU ⋙ evU)
    (hevB : evB = rK ⋙ evK) (hf : fW ⋙ evB = evA ⋙ fo) (hg : gW ⋙ evA = evB ⋙ go)
    (hunit : ∀ x : FA, ∃ e : go.obj (fo.obj (evA.obj x)) = evA.obj (gW.obj (fW.obj x)),
      evA.map (aW.unit.app x) = a.unit.app (evA.obj x) ≫ eqToHom e)
    (hsq : ρ ⋙ pA = pB ⋙ go) :
    IsLeftAdjointable (eqToIso hsq) := by
  rw [isLeftAdjointable_iff_isIso_pushPullTransform a (restrictionAdjunction hiA hiB aW hK hU bijK
    bijU), NatTrans.isIso_iff_isIso_app]
  intro m
  obtain ⟨e, he⟩ := exists_pushPullTransform_restrictionAdjunction_app_eq_eqToHom hiA hiB aW hK hU
    bijK bijU a hpA hpB hevA hevB hf hg hunit hsq m
  rw [he]
  infer_instance

end Categorical

section Preservation

variable {X : Type u} [TopologicalSpace X] {A B : SSet.{u}} {f : A ⟶ B} {g : B ⟶ A}

/-- A left exact left adjoint `f` preserves `K`-sheaves: it preserves the final object, pullback
squares, and the colimits over compact neighbourhoods. -/
theorem isKSheaf_comp_of_isLeftExact [T2Space X] (hfg : IsQuasicategoryLeftAdjoint f g)
    (hlex : IsLeftExact f) {F : (nerve (CompactSubsets X)).op ⟶ A} (hF : IsKSheaf F) :
    IsKSheaf (F ≫ f) := by
  obtain ⟨he, hp, hc⟩ := hF
  refine ⟨SliceClassification.isFinal_app_of_isLeftExact hlex he, fun K K' ↦ ?_, fun K ↦ ?_⟩
  · have h := hlex.isPullbackSquare_comp _ (hp K K')
    rwa [Category.assoc] at h
  · have h := hfg.isColimitDiagram_comp _ (hc K)
    rwa [Category.assoc] at h

variable (X)

/-- Composition with `g` on sheaves is composition with `g` on the underlying diagrams. -/
@[reassoc]
private theorem sheavesPostcompose_ι (hfg : IsQuasicategoryLeftAdjoint f g) :
    sheavesPostcompose X hfg ≫ (sheavesOfSpace X A).ι =
      (sheavesOfSpace X B).ι ≫ (ihom (nerve (Opens X)ᵒᵖ)).map g :=
  fullSubcategoryPostcompose_ι _ _

/-- The functor `Shv_K(X; A) ⟶ Shv_K(X; B)` given by composition with the left exact left adjoint
`f`. -/
def kSheafPostcompose [T2Space X] (hfg : IsQuasicategoryLeftAdjoint f g)
    (hlex : IsLeftExact f) : (kSheaves X A : SSet.{u}) ⟶ (kSheaves X B : SSet.{u}) :=
  fullSubcategoryPostcompose (P := kSheafProperty X A) (Q := kSheafProperty X B) f fun F hF ↦
    (mem_fullSubcategory_obj_zero _ _).1 ((mem_kSheaves_vertex _).2
      (isKSheaf_comp_of_isLeftExact hfg hlex
        ((mem_kSheaves_vertex F).1 ((mem_fullSubcategory_obj_zero _ _).2 hF))))

@[reassoc]
theorem kSheafPostcompose_ι [T2Space X] (hfg : IsQuasicategoryLeftAdjoint f g)
    (hlex : IsLeftExact f) :
    kSheafPostcompose X hfg hlex ≫ (kSheaves X B).ι =
      (kSheaves X A).ι ≫ (ihom (nerve (CompactSubsets X)).op).map f :=
  fullSubcategoryPostcompose_ι _ _

end Preservation

/-! ### The square on `Shv_KU(X; -)` -/

section Mixed

open CompactOrOpen

variable {X : Type u} [TopologicalSpace X]

/-- The full subcategory of the open subsets in `N((K(X) ∪ U(X))ᵒᵖ)`. -/
abbrev openPart (X : Type u) [TopologicalSpace X] : (nerve (CompactOrOpen X)ᵒᵖ).Subcomplex :=
  fullSubcategory (nerve (CompactOrOpen X)ᵒᵖ) (posetObjProp fun S : CompactOrOpen X ↦ IsOpen S.1)

/-- The full subcategory of the compact subsets in `N((K(X) ∪ U(X))ᵒᵖ)`. -/
abbrev compactPart (X : Type u) [TopologicalSpace X] : (nerve (CompactOrOpen X)ᵒᵖ).Subcomplex :=
  fullSubcategory (nerve (CompactOrOpen X)ᵒᵖ)
    (posetObjProp fun S : CompactOrOpen X ↦ IsCompact S.1)

/-- The vertex `X` of `N((K(X) ∪ U(X))ᵒᵖ)`. -/
abbrev wholeVertex (X : Type u) [TopologicalSpace X] : (nerve (CompactOrOpen X)ᵒᵖ) _⦋0⦌ :=
  posetOpVertex (fromOpen (⊤ : Opens X))

variable (X) in
/-- The global sections `F ↦ F(X)` on `Shv_KU(X; C)`. -/
def mixedGlobalSections (C : SSet.{u}) : (compactOrOpenSheaves X C : SSet.{u}) ⟶ C :=
  restrictionToSheaves X C ≫ sheafGlobalSections X C

theorem mixedGlobalSections_eq (C : SSet.{u}) :
    mixedGlobalSections X C = (compactOrOpenSheaves X C).ι ≫ evalAtVertex (wholeVertex X) C := by
  rw [mixedGlobalSections, sheafGlobalSections, sheafEvaluation, restrictionToSheaves_ι_assoc,
    evalAtVertex_pre, iU_app_vertex]

/-- The vertex `X` of the full subcategory of open subsets. -/
def openWholeVertex : (openPart X : SSet.{u}) _⦋0⦌ :=
  ⟨wholeVertex X, (mem_fullSubcategory_obj_zero _ _).2 isOpen_univ⟩

/-- The vertex `X` of the full subcategory of compact subsets, if `X` is compact. -/
def compactWholeVertex [CompactSpace X] : (compactPart X : SSet.{u}) _⦋0⦌ :=
  ⟨wholeVertex X, (mem_fullSubcategory_obj_zero _ _).2 isCompact_univ⟩

/-- Evaluation at `X` factors through the restriction to the open subsets. -/
theorem evalAtVertex_wholeVertex_eq_open (C : SSet.{u}) :
    evalAtVertex (wholeVertex X) C =
      (pre (openPart X).ι).app C ≫ evalAtVertex (openWholeVertex (X := X)) C := by
  rw [evalAtVertex_pre]
  rfl

/-- Evaluation at `X` factors through the restriction to the compact subsets, if `X` is compact. -/
theorem evalAtVertex_wholeVertex_eq_compact [CompactSpace X] (C : SSet.{u}) :
    evalAtVertex (wholeVertex X) C =
      (pre (compactPart X).ι).app C ≫ evalAtVertex (compactWholeVertex (X := X)) C := by
  rw [evalAtVertex_pre]
  rfl

private theorem mono_pre_app_of_iso {K L : SSet.{u}} (e : K ≅ L) (C : SSet.{u}) :
    Mono ((pre e.hom).app C) := by
  have : IsIso ((pre e.hom).app C) :=
    ⟨(pre e.inv).app C, by
      rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id, NatTrans.id_app],
      by rw [← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id, NatTrans.id_app]⟩
  infer_instance

variable {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B} {g : B ⟶ A}

section Right

variable [Small.{v} X]

/-- The functor `Shv_KU(X; B) ⟶ Shv_KU(X; A)` corresponding to composition with `g` on sheaves. -/
def mixedRight (hfg : IsQuasicategoryLeftAdjoint f g) (hA : HasLeftExactFilteredColimits.{u, v} A) :
    (compactOrOpenSheaves X B : SSet.{u}) ⟶ (compactOrOpenSheaves X A : SSet.{u}) :=
  restrictionToSheaves X B ≫ sheavesPostcompose X hfg ≫ sheafExtension X A hA

theorem sheavesPostcompose_sheafExtension (hfg : IsQuasicategoryLeftAdjoint f g)
    (hA : HasLeftExactFilteredColimits.{u, v} A) (hB : HasLeftExactFilteredColimits.{u, v} B) :
    sheavesPostcompose X hfg ≫ sheafExtension X A hA =
      sheafExtension X B hB ≫ mixedRight hfg hA := by
  rw [mixedRight, sheafExtension_restrictionToSheaves_assoc]

omit [B.Quasicategory] in
theorem mixedRight_mixedGlobalSections (hfg : IsQuasicategoryLeftAdjoint f g)
    (hA : HasLeftExactFilteredColimits.{u, v} A) :
    mixedRight hfg hA ≫ mixedGlobalSections X A = mixedGlobalSections X B ≫ g := by
  rw [mixedRight, mixedGlobalSections, mixedGlobalSections, Category.assoc, Category.assoc,
    sheafExtension_restrictionToSheaves_assoc, sheavesPostcompose_globalSections, Category.assoc]

omit [A.Quasicategory] [B.Quasicategory] in
theorem sheafExtension_mixedGlobalSections (C : SSet.{u}) [C.Quasicategory]
    (hC : HasLeftExactFilteredColimits.{u, v} C) :
    sheafExtension X C hC ≫ mixedGlobalSections X C = sheafGlobalSections X C := by
  rw [mixedGlobalSections, sheafExtension_restrictionToSheaves_assoc]

omit [B.Quasicategory] in
/-- On the open subsets, `mixedRight` is composition with `g`. -/
theorem mixedRight_pre_open (hfg : IsQuasicategoryLeftAdjoint f g)
    (hA : HasLeftExactFilteredColimits.{u, v} A) :
    mixedRight hfg hA ≫ (compactOrOpenSheaves X A).ι ≫ (pre (openPart X).ι).app A =
      (compactOrOpenSheaves X B).ι ≫ (ihom (nerve (CompactOrOpen X)ᵒᵖ)).map g ≫
        (pre (openPart X).ι).app A := by
  have := mono_pre_app_of_iso (openIso X) A
  rw [← cancel_mono ((pre (openIso X).hom).app A)]
  simp only [Category.assoc]
  rw [← NatTrans.comp_app, ← pre_map, openIso_hom_ι, ← restrictionToSheaves_ι, mixedRight,
    Category.assoc, Category.assoc, sheafExtension_restrictionToSheaves_assoc, sheavesPostcompose_ι,
    (pre (iU X)).naturality g, restrictionToSheaves_ι_assoc]

end Right

section Left

variable [T2Space X] [CompactSpace X] [Small.{v} X]

/-- The functor `Shv_KU(X; A) ⟶ Shv_KU(X; B)` corresponding to composition with `f` on
`K`-sheaves. -/
def mixedLeft (hfg : IsQuasicategoryLeftAdjoint f g) (hlex : IsLeftExact f)
    (hA : HasLeftExactFilteredColimits.{u, v} A) (hB : HasLeftExactFilteredColimits.{u, v} B)
    (hBLim : AdmitsSmallLimits.{u, v} B) :
    (compactOrOpenSheaves X A : SSet.{u}) ⟶ (compactOrOpenSheaves X B : SSet.{u}) :=
  restrictionToKSheaves X A hA ≫ kSheafPostcompose X hfg hlex ≫ kSheafExtension X B hB hBLim

/-- On the compact subsets, `mixedLeft` is composition with `f`. -/
theorem mixedLeft_pre_compact (hfg : IsQuasicategoryLeftAdjoint f g) (hlex : IsLeftExact f)
    (hA : HasLeftExactFilteredColimits.{u, v} A) (hB : HasLeftExactFilteredColimits.{u, v} B)
    (hBLim : AdmitsSmallLimits.{u, v} B) :
    (compactOrOpenSheaves X A).ι ≫ (ihom (nerve (CompactOrOpen X)ᵒᵖ)).map f ≫
        (pre (compactPart X).ι).app B =
      mixedLeft hfg hlex hA hB hBLim ≫ (compactOrOpenSheaves X B).ι ≫
        (pre (compactPart X).ι).app B := by
  have := mono_pre_app_of_iso (compactIso X) B
  rw [← cancel_mono ((pre (compactIso X).hom).app B)]
  simp only [Category.assoc]
  rw [← NatTrans.comp_app, ← pre_map, compactIso_hom_ι, ← restrictionToKSheaves_ι X B hB]
  unfold mixedLeft
  rw [Category.assoc, Category.assoc, kSheafExtension_restrictionToKSheaves_assoc,
    kSheafPostcompose_ι, (pre (iK X)).naturality f, restrictionToKSheaves_ι_assoc]

private theorem mapHomotopyCategory_comp {K L M : SSet.{u}} (a : K ⟶ L) (b : L ⟶ M) :
    mapHomotopyCategory a ⋙ mapHomotopyCategory b = mapHomotopyCategory (a ≫ b) :=
  (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp a b)).symm

/-- **The push-pull transformation on `Shv_KU(X; -)` is an identity.** Let `X` be a compact
Hausdorff space and `f ⊣ g` an adjunction of ∞-categories with `f` left exact. For the square
```
  Shv_KU(X; B) --mixedRight--> Shv_KU(X; A)
       |Γ                           |Γ
       B  ----------- g ----------> A
```
there are adjunctions `f ⊣ g` and `mixedLeft ⊣ mixedRight` of homotopy categories for which the
push-pull transformation at every `F` is the identity of `f(F(X)) = (mixedLeft F)(X)`. -/
theorem exists_pushPullTransform_mixedGlobalSections_eq_eqToHom
    (hfg : IsQuasicategoryLeftAdjoint f g)
    (hlex : IsLeftExact f) (hA : HasLeftExactFilteredColimits.{u, v} A)
    (hB : HasLeftExactFilteredColimits.{u, v} B) (hBLim : AdmitsSmallLimits.{u, v} B) :
    ∃ (a : mapHomotopyCategory f ⊣ mapHomotopyCategory g)
      (adj : mapHomotopyCategory (mixedLeft hfg hlex hA hB hBLim) ⊣
        mapHomotopyCategory (mixedRight hfg hA)),
      ∀ F : (compactOrOpenSheaves X A : SSet.{u}).HomotopyCategory,
        ∃ e : (mapHomotopyCategory f).obj ((mapHomotopyCategory (mixedGlobalSections X A)).obj F) =
            (mapHomotopyCategory (mixedGlobalSections X B)).obj
              ((mapHomotopyCategory (mixedLeft hfg hlex hA hB hBLim)).obj F),
          (pushPullTransform a adj
            (strictSquareIso (mixedRight_mixedGlobalSections (X := X) hfg hA)).hom).app F =
            eqToHom e := by
  let W := nerve (CompactOrOpen X)ᵒᵖ
  have : ((ihom W).obj A).Quasicategory := functorSimplicialSet_quasicategory W A
  have : ((ihom W).obj B).Quasicategory := functorSimplicialSet_quasicategory W B
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 hfg
  obtain ⟨a, ha⟩ := hη.hasPointwiseCounit.exists_adjunction
  obtain ⟨aW, haW⟩ := η.exists_adjunction_postcompose hη W
  have hiA := (isFullyFaithful_fullSubcategory_ι (compactOrOpenSheafObjects X A)).ordinary.some
  have hiB := (isFullyFaithful_fullSubcategory_ι (compactOrOpenSheafObjects X B)).ordinary.some
  have hK : mapHomotopyCategory (compactOrOpenSheaves X A).ι ⋙
      mapHomotopyCategory ((ihom W).map f) ⋙ mapHomotopyCategory ((pre (compactPart X).ι).app B) =
      mapHomotopyCategory (mixedLeft hfg hlex hA hB hBLim) ⋙
        mapHomotopyCategory (compactOrOpenSheaves X B).ι ⋙
          mapHomotopyCategory ((pre (compactPart X).ι).app B) := by
    simp only [mapHomotopyCategory_comp]
    rw [mixedLeft_pre_compact]
  have hU : mapHomotopyCategory (mixedRight hfg hA) ⋙
      mapHomotopyCategory (compactOrOpenSheaves X A).ι ⋙
        mapHomotopyCategory ((pre (openPart X).ι).app A) =
      mapHomotopyCategory (compactOrOpenSheaves X B).ι ⋙
        mapHomotopyCategory ((ihom W).map g) ⋙
          mapHomotopyCategory ((pre (openPart X).ι).app A) := by
    simp only [mapHomotopyCategory_comp]
    rw [mixedRight_pre_open]
  have bijK : ∀ (x : ((ihom W).obj B).HomotopyCategory)
      (n : (compactOrOpenSheaves X B : SSet.{u}).HomotopyCategory),
      Function.Bijective ((mapHomotopyCategory ((pre (compactPart X).ι).app B)).map
        (X := x) (Y := (mapHomotopyCategory (compactOrOpenSheaves X B).ι).obj n)) := by
    intro x n
    induction x using HomotopyCategory.rec with | mk x => ?_
    induction n using HomotopyCategory.rec with | mk n => ?_
    obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv W B).surjective x
    obtain ⟨G, hG⟩ := (functionSpaceVertexEquiv W B).surjective n.val
    have hn : functionSpaceVertexEquiv W B G ∈ (compactOrOpenSheaves X B).obj (op ⦋0⦌) :=
      hG ▸ n.property
    have hKan := ((mem_compactOrOpenSheaves_iff_isKSheaf hB G).1 hn).2
    change Function.Bijective ((mapHomotopyCategory ((pre (compactPart X).ι).app B)).map
      (X := HomotopyCategory.mk (functionSpaceVertexEquiv W B F)) (Y := HomotopyCategory.mk n.val))
    rw [← hG]
    exact bijective_mapHomotopyCategory_pre_of_isPointwiseRightKan _ F G hKan
  have bijU : ∀ (m : (compactOrOpenSheaves X A : SSet.{u}).HomotopyCategory)
      (y : ((ihom W).obj A).HomotopyCategory),
      Function.Bijective ((mapHomotopyCategory ((pre (openPart X).ι).app A)).map
        (X := (mapHomotopyCategory (compactOrOpenSheaves X A).ι).obj m) (Y := y)) := by
    intro m y
    induction m using HomotopyCategory.rec with | mk m => ?_
    induction y using HomotopyCategory.rec with | mk y => ?_
    obtain ⟨G, rfl⟩ := (functionSpaceVertexEquiv W A).surjective y
    obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv W A).surjective m.val
    have hm : functionSpaceVertexEquiv W A F ∈ (compactOrOpenSheaves X A).obj (op ⦋0⦌) :=
      hF ▸ m.property
    have hKan := ((mem_compactOrOpenSheaves_iff_isSheaf F).1 hm).2
    change Function.Bijective ((mapHomotopyCategory ((pre (openPart X).ι).app A)).map
      (X := HomotopyCategory.mk m.val) (Y := HomotopyCategory.mk (functionSpaceVertexEquiv W A G)))
    rw [← hF]
    exact bijective_mapHomotopyCategory_pre_of_isPointwiseLeftKan _ F G hKan
  have hpA : mapHomotopyCategory (mixedGlobalSections X A) =
      mapHomotopyCategory (compactOrOpenSheaves X A).ι ⋙
        mapHomotopyCategory (evalAtVertex (wholeVertex X) A) := by
    rw [mapHomotopyCategory_comp, ← mixedGlobalSections_eq]
  have hpB : mapHomotopyCategory (mixedGlobalSections X B) =
      mapHomotopyCategory (compactOrOpenSheaves X B).ι ⋙
        mapHomotopyCategory (evalAtVertex (wholeVertex X) B) := by
    rw [mapHomotopyCategory_comp, ← mixedGlobalSections_eq]
  have hevA : mapHomotopyCategory (evalAtVertex (wholeVertex X) A) =
      mapHomotopyCategory ((pre (openPart X).ι).app A) ⋙
        mapHomotopyCategory (evalAtVertex (openWholeVertex (X := X)) A) := by
    rw [mapHomotopyCategory_comp, ← evalAtVertex_wholeVertex_eq_open]
  have hevB : mapHomotopyCategory (evalAtVertex (wholeVertex X) B) =
      mapHomotopyCategory ((pre (compactPart X).ι).app B) ⋙
        mapHomotopyCategory (evalAtVertex (compactWholeVertex (X := X)) B) := by
    rw [mapHomotopyCategory_comp, ← evalAtVertex_wholeVertex_eq_compact]
  have hf : mapHomotopyCategory ((ihom W).map f) ⋙
      mapHomotopyCategory (evalAtVertex (wholeVertex X) B) =
      mapHomotopyCategory (evalAtVertex (wholeVertex X) A) ⋙ mapHomotopyCategory f := by
    rw [mapHomotopyCategory_comp, mapHomotopyCategory_comp, ihom_map_comp_evalAtVertex]
  have hg : mapHomotopyCategory ((ihom W).map g) ⋙
      mapHomotopyCategory (evalAtVertex (wholeVertex X) A) =
      mapHomotopyCategory (evalAtVertex (wholeVertex X) B) ⋙ mapHomotopyCategory g := by
    rw [mapHomotopyCategory_comp, mapHomotopyCategory_comp, ihom_map_comp_evalAtVertex]
  have hunit : ∀ x : ((ihom W).obj A).HomotopyCategory,
      ∃ e : (mapHomotopyCategory g).obj ((mapHomotopyCategory f).obj
          ((mapHomotopyCategory (evalAtVertex (wholeVertex X) A)).obj x)) =
        (mapHomotopyCategory (evalAtVertex (wholeVertex X) A)).obj
          ((mapHomotopyCategory ((ihom W).map g)).obj
            ((mapHomotopyCategory ((ihom W).map f)).obj x)),
      (mapHomotopyCategory (evalAtVertex (wholeVertex X) A)).map (aW.unit.app x) =
        a.unit.app ((mapHomotopyCategory (evalAtVertex (wholeVertex X) A)).obj x) ≫
          eqToHom e := by
    intro x
    induction x using HomotopyCategory.rec with | mk w => ?_
    have h1 := homMk_eq_homMk_comp_eqToHom _ _ (η.postcompose_component w (wholeVertex X))
    rw [← ha] at h1
    exact ⟨_, by rw [haW w]; exact h1⟩
  refine ⟨a, restrictionAdjunction hiA hiB aW hK hU bijK bijU, fun F ↦ ?_⟩
  unfold strictSquareIso
  exact exists_pushPullTransform_restrictionAdjunction_app_eq_eqToHom hiA hiB aW hK hU bijK bijU a
    hpA hpB hevA hevB hf hg hunit _ F

/-- **The square on `Shv_KU(X; -)`.** Let `X` be a compact Hausdorff space and `f ⊣ g` an
adjunction of ∞-categories with `f` left exact. Then the square
```
  Shv_KU(X; B) --mixedRight--> Shv_KU(X; A)
       |Γ                           |Γ
       B  ----------- g ----------> A
```
is left adjointable. A left adjoint of `mixedRight` is `mixedLeft`, and the push-pull
transformation is the identity of `f(F(X)) = (mixedLeft F)(X)`
(`exists_pushPullTransform_mixedGlobalSections_eq_eqToHom`). -/
theorem isLeftAdjointableSquare_mixedGlobalSections (hfg : IsQuasicategoryLeftAdjoint f g)
    (hlex : IsLeftExact f) (hA : HasLeftExactFilteredColimits.{u, v} A)
    (hB : HasLeftExactFilteredColimits.{u, v} B) (hBLim : AdmitsSmallLimits.{u, v} B) :
    IsLeftAdjointableSquare (strictSquareIso (mixedRight_mixedGlobalSections (X := X) hfg hA)) := by
  obtain ⟨a, adj, h⟩ := exists_pushPullTransform_mixedGlobalSections_eq_eqToHom (X := X) hfg hlex
    hA hB hBLim
  unfold IsLeftAdjointableSquare
  rw [isLeftAdjointable_iff_isIso_pushPullTransform a adj, NatTrans.isIso_iff_isIso_app]
  intro F
  obtain ⟨e, he⟩ := h F
  rw [he]
  infer_instance

omit [T2Space X] [CompactSpace X] in
/-- `mixedRight` corresponds to composition with `g` under the equivalences `sheafExtension` and
`restrictionToSheaves`. -/
private theorem sheafExtension_mixedRight_restrictionToSheaves
    (hfg : IsQuasicategoryLeftAdjoint f g) (hA : HasLeftExactFilteredColimits.{u, v} A)
    (hB : HasLeftExactFilteredColimits.{u, v} B) :
    sheafExtension X B hB ≫ mixedRight hfg hA ≫ restrictionToSheaves X A =
      sheavesPostcompose X hfg := by
  simp only [mixedRight, Category.assoc, sheafExtension_restrictionToSheaves_assoc,
    sheafExtension_restrictionToSheaves, Category.comp_id]

omit [T2Space X] [CompactSpace X] in
private theorem categoricalEquivalences_sheafExtension (C : SSet.{u}) [C.Quasicategory]
    (hC : HasLeftExactFilteredColimits.{u, v} C) :
    SSet.categoricalEquivalences (sheafExtension X C hC) :=
  SSet.categoricalEquivalences.of_postcomp _ _
    (categoricalEquivalences_restrictionToSheaves X C hC)
    (by rw [sheafExtension_restrictionToSheaves]; exact SSet.categoricalEquivalences.id_mem _)

end Left

end Mixed

/-! ### The square on `Shv(X; -)` -/

section Sheaves

open CompactOrOpen

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Small.{v} X]
  {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B} {g : B ⟶ A}

/-- **The global-sections square is left adjointable** (the left adjointability input of
[HTT Corollary 7.3.4.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=792)). Let `X` be a
small compact Hausdorff space and `f ⊣ g` an adjunction of ∞-categories with `f` left exact.
Suppose that small filtered colimits exist in `A` and `B` and are left exact, and that `B` has
small limits. Then the square
```
  Shv(X; B) --(- ≫ g)--> Shv(X; A)
      |Γ                     |Γ
      B  -------- g -------> A
```
commuting by `Γ(F ≫ g) = g(Γ F)` is left adjointable. -/
theorem isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff
    (hfg : IsQuasicategoryLeftAdjoint f g)
    (hlex : IsLeftExact f) (hA : HasLeftExactFilteredColimits.{u, v} A)
    (hB : HasLeftExactFilteredColimits.{u, v} B) (hBLim : AdmitsSmallLimits.{u, v} B) :
    IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections (X := X) hfg)) := by
  have hM := isLeftAdjointableSquare_mixedGlobalSections (X := X) hfg hlex hA hB hBLim
  obtain ⟨-, ρL, -, aρ, -⟩ := id hM
  have : (mapHomotopyCategory (sheafExtension X A hA)).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (categoricalEquivalences_sheafExtension (X := X) A hA)
  have : (mapHomotopyCategory (sheafExtension X B hB)).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (categoricalEquivalences_sheafExtension (X := X) B hB)
  have : (mapHomotopyCategory (restrictionToSheaves X A)).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (categoricalEquivalences_restrictionToSheaves X A hA)
  have hR : (mapHomotopyCategory (sheafExtension X B hB) ⋙
      mapHomotopyCategory (mixedRight hfg hA)) ⋙ mapHomotopyCategory (restrictionToSheaves X A) =
      mapHomotopyCategory (sheavesPostcompose X hfg) := by
    simp only [mapHomotopyCategory_comp]
    rw [Category.assoc, sheafExtension_mixedRight_restrictionToSheaves]
  let eA := (mapHomotopyCategory (restrictionToSheaves X A)).asEquivalence.symm
  let eB := (mapHomotopyCategory (sheafExtension X B hB)).asEquivalence.symm
  let adjR := (eA.toAdjunction.comp (aρ.comp eB.toAdjunction)).ofNatIsoRight (eqToIso hR)
  have H₁ : IsLeftAdjointableSquare
      (strictSquareIso (sheavesPostcompose_sheafExtension (X := X) hfg hA hB)) :=
    ProperGeometricMorphisms.isLeftAdjointable_of_isEquivalence_vertical aρ adjR _
  have H := isLeftAdjointableSquare_paste_strict _ _ H₁ hM
  exact isLeftAdjointableSquare_strict_congr (sheafExtension_mixedGlobalSections (X := X) A hA)
    (sheafExtension_mixedGlobalSections (X := X) B hB) _ H

end Sheaves

/-! ### Geometric morphisms and sheaves of spaces -/

/-- **The global-sections square for a geometric morphism.** Let `X` be a compact Hausdorff space
and `φ : 𝒴'' ⟶ 𝒴'` a geometric morphism of ∞-topoi. If `𝒴''` has small limits, then the square
```
  Shv(X; 𝒴'') --φ_*--> Shv(X; 𝒴')
      |Γ                   |Γ
      𝒴''  -----φ_*----->  𝒴'
```
is left adjointable. Small filtered colimits in an ∞-topos are left exact by
`IsInfinityTopos.hasLeftExactFilteredColimits`. -/
theorem isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff_of_admitsSmallLimits.{w, w'}
    {Y'' Y' : SSet.{max (w + 1) w'}} (φ : GeometricMorphism.{w, w'} Y'' Y')
    {X : Type (max (w + 1) w')} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Small.{w} X]
    (hLim : AdmitsSmallLimits.{max (w + 1) w', w} Y'') :
    IsLeftAdjointableSquare (strictSquareIso
      (sheavesPostcompose_globalSections (X := X) φ.adjunction)) := by
  have := φ.sourceTopos.quasicategory
  have := φ.targetTopos.quasicategory
  exact isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff φ.adjunction φ.leftExact
    φ.targetTopos.hasLeftExactFilteredColimits φ.sourceTopos.hasLeftExactFilteredColimits hLim

/-- An ∞-topos in the universe `u + 1` has small limits. -/
theorem admitsSmallLimits_of_isInfinityTopos {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) : AdmitsSmallLimits.{u + 1, u} Y := fun d ↦
  have := hY.quasicategory
  hY.exists_isLimitDiagram d

/-- **The global-sections square for a geometric morphism of ∞-topoi.** Let `X` be a small compact
Hausdorff space and `φ : 𝒴'' ⟶ 𝒴'` a geometric morphism of ∞-topoi in the universe `u + 1`. Then
the square
```
  Shv(X; 𝒴'') --φ_*--> Shv(X; 𝒴')
      |Γ                   |Γ
      𝒴''  -----φ_*----->  𝒴'
```
is left adjointable. -/
theorem isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff_geometricMorphism
    {Y'' Y' : SSet.{u + 1}} (φ : GeometricMorphism.{u, u + 1} Y'' Y')
    {X : Type (u + 1)} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Small.{u} X] :
    IsLeftAdjointableSquare (strictSquareIso
      (sheavesPostcompose_globalSections (X := X) φ.adjunction)) :=
  isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff_of_admitsSmallLimits φ
    (admitsSmallLimits_of_isInfinityTopos φ.sourceTopos)

/-- **Change of coefficients along `Γ : Shv(Y) ⟶ 𝒮`.** Let `X` be a small compact Hausdorff space
and `Y` a small space. With the constant sheaf functor as inverse image, the square
```
  Shv(X; Shv(Y)) --Γ_Y--> Shv(X; 𝒮)
        |Γ_X                 |Γ_X
      Shv(Y)  -----Γ_Y---->  𝒮
```
is left adjointable. -/
theorem isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff_constantSheafFunctor
    (X : Type (u + 1)) [TopologicalSpace X] [T2Space X] [CompactSpace X] [Small.{u} X]
    (Y : Type (u + 1)) [TopologicalSpace Y] [Small.{u} Y] :
    IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections (X := X)
      (constantSheafFunctor_isLeftAdjoint Y))) := by
  have hY := isInfinityTopos_sheavesOfSpace Y
  have := hY.quasicategory
  exact isLeftAdjointableSquare_sheafGlobalSections_compactHausdorff _
    (isLeftExact_constantSheafFunctor Y) hasLeftExactFilteredColimits_spaces
    hY.hasLeftExactFilteredColimits (admitsSmallLimits_of_isInfinityTopos hY)

end

end HigherToposTheory.CompactGlobalSectionsMate
