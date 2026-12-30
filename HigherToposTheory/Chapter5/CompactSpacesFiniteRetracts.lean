module

public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter1.SpacesComponents
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.EpiMono

import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import HigherToposTheory.Chapter4.PointedColimitGeometricConverse
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter5.CompactObjectRetracts
import HigherToposTheory.Chapter5.CompletelyCompactSpaces
import HigherToposTheory.Chapter5.FilteredGeometricWeakEquivalences
import HigherToposTheory.Chapter5.FiniteKanHomotopyClasses
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import LeanFormalizations.Quasicategories.CardinalSmallness
import all LeanFormalizations.Quasicategories.FiniteSubcomplexColimit
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves

/-!
# Compact spaces are the retracts of finite simplicial sets

[HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440), April 2017, printed
pp. 422–423. Let `X` be a Kan complex. It is a compact object of the ∞-category of spaces exactly
when there are a simplicial set `Y` with finitely many nondegenerate simplices and a map
`i : Y ⟶ X` which exhibits `X` as a retract of `Y` in the homotopy category of spaces. One can take
for `i` the inclusion of a finite subcomplex of `X`.

The homotopy category of spaces is the target of `toKanHomotopyCategory`, the localization of
simplicial sets at the weak homotopy equivalences, so `Y` need not be a Kan complex. That
`i` exhibits `X` as a retract of `Y` means that its class has a section. No connectivity of `X` is
assumed.

## Main results

* `isCompactObject_spaces_tfae` and `isCompactObject_spaces_iff`: the criterion.
* `exists_finite_subcomplex_isSplitEpi_of_isCompactObject`: the implication stated in the remark.
* `isCompactObject_spaces_of_finite`: the homotopy type of a finite simplicial set is compact.
* `exists_isColimitDiagram_constPoint_of_geometric`: the homotopy type of `Y` is the colimit of the
  constant diagram at the point which is indexed by `Y`.
* `finite_π₀_of_isCompactObject_spaces`: a compact space has finitely many path components.
* `nonempty_retract_toKanHomotopyCategory_iff`: retracts between Kan complexes in terms of maps and
  a simplicial homotopy.

## The argument

`X` is the filtered union of its finite subcomplexes. A Kan replacement which preserves filtered
colimits turns this into a filtered diagram of Kan complexes, whose cone is a colimit cone in
`spaces`. If `X` is compact, the equivalence from `X` to its replacement factors through one stage.
This is the argument for (5) ⇒ (1) in HTT Corollary 5.4.1.5, where for uncountable `κ` the stages
are themselves Kan complexes. Conversely, the homotopy type of a finite simplicial set `Y` is a
finite colimit of points, and compact objects are closed under finite colimits and retracts.

`FiniteKanComplexLoops` shows that `Y` cannot always be chosen to be a Kan complex. The remaining
claims of the remark, on the case that `i` is a weak homotopy equivalence and on the Wall finiteness
obstruction, are not treated.

## Credits

The lemmas on the fibre of the universal left fibration over the point (`geometric_pointFiber` and
`geometric_pullback_constPoint`) and the proof of `exists_isColimitDiagram_constPoint_of_geometric`
are adapted from Book PR #1389 (`Chapter5/CompactProjectiveSpaces`), which treats the diagram
indexed by the Kan complex itself.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.KanHomotopyCategory
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

local notation "W" => simplicialGeometricWeakEquivalences
private abbrev U := SSet.uliftFunctor.{u + 1, u}
private abbrev pt : spaces.{u} _⦋0⦌ := spaces.ofKan onePointSpace.{u}

/-! ### The legs of the cone of a strict cocone -/

section StrictLegs

variable {C : Type u} [SmallCategory C]

/-- The leg of a right cone at a vertex. -/
private def coneLegArrow {K : SSet.{u + 1}} (x : K _⦋0⦌) :
    (Δ[1] : SSet.{u + 1}) ⟶ simplicialRightCone K :=
  (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const x)

set_option backward.isDefEq.respectTransparency false in
private theorem coneLegArrow_source {K : SSet.{u + 1}} (x : K _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ coneLegArrow x =
      SSet.const x ≫ simplicialRightConeDiagram.app K := by
  change _ ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ _ = _
  rw [← simplicialJoinStdIso_zero_zero_inl, Category.assoc, Iso.hom_inv_id_assoc]
  exact ((simplicialRightConeDiagram.{u + 1}).naturality (SSet.const x)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem coneLegArrow_target {K : SSet.{u + 1}} (x : K _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ coneLegArrow x = simplicialRightConePoint.app K := by
  change _ ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ _ = _
  rw [← simplicialJoinStdIso_zero_zero_inr, Category.assoc, Iso.hom_inv_id_assoc]
  exact ((simplicialRightConePoint.{u + 1}).naturality (SSet.const x)).symm

private abbrev raisedVertex {D : Type u} [SmallCategory D] (d : D) : (U.{u}.obj (nerve D)) _⦋0⦌ :=
  ULift.up (nerveEquiv.symm d)

/-- The cone point corresponds to the added object of the right cone. -/
private theorem rightConeIso_apex :
    simplicialRightConePoint.app (U.{u}.obj (nerve C)) ≫ (liftedOrdinaryRightConeIso C).inv =
      SSet.const (raisedVertex (OrdinaryRightCone.apex C)) := by
  let e := liftedOrdinaryRightConeIso C
  let v := raisedVertex (OrdinaryRightCone.apex C)
  suffices h : (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ e.hom =
      simplicialRightConePoint.app (U.{u}.obj (nerve C)) by
    rw [← h, Category.assoc, e.hom_inv_id, Category.comp_id]
  apply SSet.yonedaEquiv.injective
  rw [SSet.const_comp, SSet.yonedaEquiv_const]
  rcases simplicialJoin_vertex_mem_range _ _ (e.hom.app (op ⦋0⦌) v) with ⟨x, hx⟩ | ⟨y, hy⟩
  · exfalso
    have h₁ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (liftedOrdinaryRightConeIso_base C) (op ⦋0⦌)) x
    have h₂ := congrArg (e.inv.app (op ⦋0⦌)) (h₁.trans hx)
    have h₃ := (e.hom_inv_id_app_apply (op ⦋0⦌) _).symm.trans
      (h₂.trans (e.hom_inv_id_app_apply (op ⦋0⦌) _))
    have h₄ := congrArg (fun z : ULift.{u + 1} (ComposableArrows (OrdinaryRightCone C) 0) ↦
      z.down.obj 0) h₃
    cases h₄
  · rw [← hy]
    refine congrArg ((simplicialJoinInr _ _).app (op ⦋0⦌)) ?_
    exact stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

variable {F : C ⥤ SSet.{u}}

/-- The leg of the cone of a strict Kan cocone is the edge of the leg of the cocone. -/
private theorem strictKanCoconeNerve_leg (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex)
    (hc : c.pt.KanComplex) (a : C) :
    coneLegArrow (raisedVertex a) ≫ strictKanCoconeNerve c hF hc =
      SSet.yonedaEquiv.symm (spacesEdgeOfHom (X := ⟨F.obj a, hF a⟩) (Y := ⟨c.pt, hc⟩)
        (ObjectProperty.homMk (c.ι.app a))).edge := by
  let s : ULift.{u + 1} (ComposableArrows (OrdinaryRightCone C) 1) :=
    SSet.yonedaEquiv (coneLegArrow (raisedVertex a) ≫ (liftedOrdinaryRightConeIso C).inv)
  have h₀ : s.down.obj 0 = Join.left a := by
    have h : (U.{u}.obj (nerve (OrdinaryRightCone C))).δ 1 s = raisedVertex (Join.left a) := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, coneLegArrow_source,
        ← liftedOrdinaryRightConeIso_base, Category.assoc, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
    exact congrArg (fun z : ULift.{u + 1} (ComposableArrows (OrdinaryRightCone C) 0) ↦
      z.down.obj 0) h
  have h₁ : s.down.obj 1 = OrdinaryRightCone.apex C := by
    have h : (U.{u}.obj (nerve (OrdinaryRightCone C))).δ 0 s =
        raisedVertex (OrdinaryRightCone.apex C) := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, coneLegArrow_target,
        rightConeIso_apex, SSet.yonedaEquiv_const]
    exact congrArg (fun z : ULift.{u + 1} (ComposableArrows (OrdinaryRightCone C) 0) ↦
      z.down.obj 0) h
  let f : Join.left a ⟶ OrdinaryRightCone.apex C := Join.edge a (ULift.up 0)
  have hs : s.down = ComposableArrows.mk₁ f :=
    ComposableArrows.ext₁ h₀ h₁ (by
      rw [← cancel_mono (eqToHom h₁)]
      exact (OrdinaryRightCone.apexIsTerminal C).hom_ext _ _)
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, strictKanCoconeNerve, ← Category.assoc, SSet.yonedaEquiv_comp]
  change (strictKanDiagramNerve (coconeExtendToRightCone c)
    (coconeExtendToRightCone_kanComplex c hF hc)).app (op ⦋1⦌) s = _
  rw [show s = ULift.up (ComposableArrows.mk₁ f) from ULift.ext hs]
  change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _ =
    (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _
  refine congrArg _ ?_
  exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

end StrictLegs

/-! ### Edges and homotopies -/

/-- Two maps of Kan complexes are homotopic exactly when their edges agree in the homotopy category
of `spaces`. -/
theorem homMk_spacesEdgeOfHom_eq_iff_homotopy {A B : KanCat.{u}} (f g : A ⟶ B) :
    HomotopyCategory.homMk (spacesEdgeOfHom f) = HomotopyCategory.homMk (spacesEdgeOfHom g) ↔
      Nonempty (SSet.Homotopy f.hom g.hom) := by
  let : B.obj.KanComplex := B.property
  exact (homMk_simplicialNerveEdge_eq_iff f g).trans
    (simplicialMapClass_eq_iff_homotopy f.hom g.hom)

/-- A triangle of `spaces` whose last two edges come from maps `f` and `g` factors `g` through `f`
up to homotopy. -/
private theorem exists_homotopy_factorization {A B D : KanCat.{u}} (f : B ⟶ D) (g : A ⟶ D)
    (T : (Δ[2] : SSet.{u + 1}) ⟶ spaces.{u})
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ T = SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ T = SSet.yonedaEquiv.symm (spacesEdgeOfHom g).edge) :
    ∃ s : A ⟶ B, Nonempty (SSet.Homotopy (s.hom ≫ f.hom) g.hom) := by
  let σ : spaces.{u} _⦋2⦌ := SSet.yonedaEquiv T
  have d₀ : spaces.{u}.δ 0 σ = (spacesEdgeOfHom f).edge := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply]
  have d₁ : spaces.{u}.δ 1 σ = (spacesEdgeOfHom g).edge := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]
  let e : Edge (spaces.ofKan A) (spaces.ofKan B) := Edge.mk (spaces.{u}.δ 2 σ)
    (by
      rw [← (spacesEdgeOfHom g).src_eq, ← d₁]
      exact SSet.δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl σ)
    (by
      rw [← (spacesEdgeOfHom f).src_eq, ← d₀]
      exact SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ)
  let s : A ⟶ B := spacesHom e
  refine ⟨s, (homMk_spacesEdgeOfHom_eq_iff_homotopy (s ≫ f) g).1 ?_⟩
  refine (homMk_simplicialNerveEdge_comp s f).symm.trans ?_
  refine HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk σ ?_ d₀ d₁)
  exact (congrArg Edge.edge (spacesEdgeOfHom_spacesHom e)).symm

/-- A Kan complex is isomorphic to its replacement in the homotopy category. -/
private def kanClassIso (X : SSet.{u}) (hX : X.KanComplex) :
    (⟨X, hX⟩ : KanHomotopyCategory.{u}) ≅ toKanHomotopyCategory.obj X :=
  @asIso _ _ _ _ (classOf (X := ⟨X, hX⟩) (Y := replacementClassObj X) (kanReplacementUnit.app X))
    ((isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_kanReplacementUnit X))

/-- Between Kan complexes, a retract in the homotopy category of spaces is given by maps `i` and `p`
and a simplicial homotopy from `i ≫ p` to the identity. -/
theorem nonempty_retract_toKanHomotopyCategory_iff (X Y : SSet.{u}) [X.KanComplex]
    [Y.KanComplex] :
    Nonempty (Retract (toKanHomotopyCategory.obj X) (toKanHomotopyCategory.obj Y)) ↔
      ∃ (i : X ⟶ Y) (p : Y ⟶ X), Nonempty (SSet.Homotopy (i ≫ p) (𝟙 X)) := by
  let eX := kanClassIso X inferInstance
  let eY := kanClassIso Y inferInstance
  constructor
  · rintro ⟨r⟩
    let r' := ((Retract.ofIso eX).trans r).trans (Retract.ofIso eY.symm)
    obtain ⟨i, hi⟩ := Quot.mk_surjective r'.i
    obtain ⟨p, hp⟩ := Quot.mk_surjective r'.r
    exact ⟨i, p, (classOf_eq_iff_homotopy (X := ⟨X, inferInstance⟩) (Y := ⟨X, inferInstance⟩)
      (i ≫ p) (𝟙 X)).1 ((congrArg₂ (· ≫ ·) hi hp).trans r'.retract)⟩
  · rintro ⟨i, p, h⟩
    let r' : Retract (⟨X, inferInstance⟩ : KanHomotopyCategory.{u}) ⟨Y, inferInstance⟩ :=
      ⟨classOf i, classOf p, (classOf_eq_iff_homotopy (X := ⟨X, inferInstance⟩)
        (Y := ⟨X, inferInstance⟩) (i ≫ p) (𝟙 X)).2 h⟩
    exact ⟨((Retract.ofIso eX.symm).trans r').trans (Retract.ofIso eY)⟩

/-- A retract in the homotopy category of Kan complexes is a retract in the homotopy category of
`spaces`. -/
private theorem nonempty_retract_spaces {A B : KanCat.{u}} (i : A ⟶ B) (r : B ⟶ A)
    (h : Nonempty (SSet.Homotopy (i.hom ≫ r.hom) (𝟙 A.obj))) :
    Nonempty (Retract (HomotopyCategory.mk (spaces.ofKan A))
      (HomotopyCategory.mk (spaces.ofKan B))) :=
  ⟨⟨HomotopyCategory.homMk (spacesEdgeOfHom i), HomotopyCategory.homMk (spacesEdgeOfHom r),
    (homMk_simplicialNerveEdge_comp i r).trans
      (((homMk_spacesEdgeOfHom_eq_iff_homotopy (i ≫ r) (𝟙 A)).2 h).trans
        ((congrArg HomotopyCategory.homMk (simplicialNerveEdge_id A)).trans
          (HomotopyCategory.homMk_id _)))⟩⟩

/-! ### A finite simplicial set is compact -/

private theorem hasSmallKappaFilteredColimits_spaces :
    HasSmallKappaFilteredColimits.{u + 1, u, u} spaces.{u} Cardinal.aleph0.{u} :=
  ⟨inferInstance, Cardinal.isRegular_aleph0, fun _ p ↦ exists_colimitDiagram_spaces p⟩

private theorem isKappaCompactObject_onePointSpace :
    IsKappaCompactObject.{u + 1, u, u} Cardinal.aleph0.{u} pt :=
  ⟨hasSmallKappaFilteredColimits_spaces, fun _ c hc ↦
    (fixedSource_colimit_lift_iff _ c).2
      ((isCompletelyCompact_spaces_iff pt.{u}).2 ⟨Iso.refl _⟩ c hc)⟩

private theorem geometric_pointFiber :
    W (terminal.from (pointedSpaceFiber pt.{u})) := by
  let g := liftedSpaceToPointedFiber onePointSpace.{u}
  have hg : W g := simplicialGeometricWeakEquivalences_of_homotopyInverse
    (liftedSpaceToPointedFiber_inverse _)
  have ht : IsTerminal (U.{u}.obj onePointSpace.{u}.obj) :=
    IsTerminal.ofUniqueHom (fun _ ↦ { app := fun _ ↦ ↾fun _ ↦ ULift.up PUnit.unit })
      fun _ _ ↦ rfl
  have h : W (g ≫ terminal.from _) := by
    have : IsIso (g ≫ terminal.from _) := isIso_of_isTerminal ht terminalIsTerminal _
    exact simplicialGeometricWeakEquivalences.of_isIso _
  have : simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  exact simplicialGeometricWeakEquivalences.of_precomp _ _ hg h

set_option backward.isDefEq.respectTransparency false in
/-- The total space of the constant diagram at the point is equivalent to its base. -/
private theorem geometric_pullback_constPoint (K : SSet.{u + 1}) :
    W (pullback.fst (SSet.const pt : K ⟶ spaces.{u}) pointedSpacesProjection) := by
  let F := pointedSpaceFiber pt.{u}
  have h₁ : IsPullback (fst K F) (snd K F) (terminal.from K) (terminal.from F) :=
    IsPullback.of_isLimit_binaryFan_of_isTerminal
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct K F) terminalIsTerminal
  let t : (⊤_ SSet.{u + 1}) ≅ Δ[0] :=
    terminalIsTerminal.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  have h₁' : IsPullback (fst K F) (snd K F) (SSet.stdSimplex.isTerminalObj₀.from K)
      (pullback.fst (SSet.const pt : Δ[0] ⟶ spaces.{u}) pointedSpacesProjection) := by
    refine h₁.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) t (by simp) (by simp) ?_ ?_ <;>
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have h₂ := h₁'.flip.paste_horiz
    (IsPullback.of_hasPullback (SSet.const pt : Δ[0] ⟶ spaces.{u}) pointedSpacesProjection).flip
  have hb : SSet.stdSimplex.isTerminalObj₀.from K ≫ (SSet.const pt : Δ[0] ⟶ spaces.{u}) =
      SSet.const pt := SSet.comp_const _ _
  rw [hb] at h₂
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso h₂.flip.isoPullback.hom,
    h₂.flip.isoPullback_hom_fst]
  have h₃ : fst K F = (𝟙 K ⊗ₘ terminal.from F) ≫ fst K (⊤_ SSet.{u + 1}) := by simp
  have : IsIso (fst K (⊤_ SSet.{u + 1})) := by
    refine ⟨lift (𝟙 K) (terminal.from K), ?_, by simp⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact terminalIsTerminal.hom_ext _ _
  rw [h₃, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  exact simplicialGeometricWeakEquivalences_tensor _ _
    (simplicialGeometricWeakEquivalences.id_mem _) geometric_pointFiber

/-- **The homotopy type of a simplicial set is a colimit of points.** Let `f : Y ⟶ X` be a weak
homotopy equivalence to a Kan complex `X`. Then `X` is the colimit in `spaces` of the constant
diagram at the one-point space which is indexed by `Y`. -/
theorem exists_isColimitDiagram_constPoint_of_geometric {Y : SSet.{u}} (X : KanCat.{u})
    (f : Y ⟶ X.obj) (hf : simplicialGeometricWeakEquivalences f) :
    ∃ q : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj Y) ⟶ spaces.{u},
      simplicialRightConeDiagram.app _ ≫ q = SSet.const (spaces.ofKan onePointSpace.{u}) ∧
      IsColimitDiagram q ∧ colimitConeApex q = spaces.ofKan X := by
  obtain ⟨q, hb, hv, hq⟩ := exists_colimitDiagram_spaces_of_geometric_fibreMap
    (SSet.const pt : U.{u}.obj Y ⟶ spaces.{u}) (spaces.ofKan X)
    (pullback.fst _ _ ≫ U.{u}.map f ≫ liftedSpaceToPointedFiber X)
    (simplicialGeometricWeakEquivalences.comp_mem _ _ (geometric_pullback_constPoint _)
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        ((simplicialGeometricWeakEquivalences_ulift_iff f).2 hf)
        (simplicialGeometricWeakEquivalences_of_homotopyInverse
          (liftedSpaceToPointedFiber_inverse X))))
  exact ⟨q, hb, hq, (congrArg SSet.yonedaEquiv hv).trans (SSet.yonedaEquiv_const _)⟩

private theorem finite_uliftFunctor_obj (Y : SSet.{u}) [Y.Finite] : (U.{u}.obj Y).Finite := by
  refine ⟨Finite.of_surjective (α := Y.N) (fun s ↦ SSet.N.mk (ULift.up s.simplex)
    ((nonDegenerate_ulift_iff Y s.simplex).2 s.nonDegenerate)) fun t ↦ ?_⟩
  exact ⟨SSet.N.mk t.simplex.down ((nonDegenerate_ulift_iff Y t.simplex.down).1 t.nonDegenerate),
    rfl⟩

/-- A Kan complex which is weakly homotopy equivalent to a finite simplicial set is a compact
object of the ∞-category of spaces. -/
theorem isCompactObject_spaces_of_finite {Y : SSet.{u}} [Y.Finite] (X : KanCat.{u})
    (f : Y ⟶ X.obj) (hf : simplicialGeometricWeakEquivalences f) :
    IsCompactObject.{u + 1, u} (spaces.ofKan X) := by
  obtain ⟨q, hb, hq, ha⟩ := exists_isColimitDiagram_constPoint_of_geometric X f hf
  have := finite_uliftFunctor_obj Y
  rw [isCompactObject_iff_isKappaCompactObject.{u + 1, u, u}, ← ha]
  refine IsKappaCompactObject.of_isColimitDiagram_smallCardinal
    hasSmallKappaFilteredColimits_spaces ((hasCardinalLT_aleph0_iff _).2 inferInstance) q hq ?_
  intro l
  rw [hb]
  exact isKappaCompactObject_onePointSpace

/-! ### The criterion -/

/-- **HTT Remark 5.4.1.6.** If a Kan complex `X` is a compact object of the ∞-category of spaces,
then it has a subcomplex `Y` with finitely many nondegenerate simplices whose inclusion exhibits
`X` as a retract of `Y` in the homotopy category of spaces. -/
theorem exists_finite_subcomplex_isSplitEpi_of_isCompactObject (X : KanCat.{u})
    (hX : IsCompactObject.{u + 1, u} (spaces.ofKan X)) :
    ∃ Y : X.obj.Subcomplex, SSet.Finite (Y : SSet.{u}) ∧
      IsSplitEpi (toKanHomotopyCategory.map Y.ι) := by
  let R := filteredColimitKanReplacement.{u}
  let η := filteredColimitKanReplacementUnit.{u}
  let I := X.obj.FiniteSubcomplex
  let c := R.mapCocone (finiteSubcomplexCocone X.obj)
  have hF (a : I) :=
    kanComplex_filteredColimitKanReplacement ((finiteSubcomplexDiagram X.obj).obj a)
  have hp := kanComplex_filteredColimitKanReplacement X.obj
  have := preservesColimitsOfShape_filteredColimitKanReplacement (J := I)
  have hc : IsColimitDiagram (strictKanCoconeNerve c hF hp) := by
    refine (isColimitDiagram_strictKanCoconeNerve_iff_geometric c hF hp).2 ?_
    have hR : IsColimit c := isColimitOfPreserves R (isColimit_finiteSubcomplexCocone X.obj)
    have : IsIso (colimit.desc _ c) :=
      ((colimit.isColimit _).nonempty_isColimit_iff_isIso_desc).1 ⟨hR⟩
    exact simplicialGeometricWeakEquivalences.of_isIso _
  let : FunctorToTypes.Small.{u} (U.{u}.obj (nerve I)) := fun _ ↦
    small_of_injective ULift.down_injective
  have hI : IsKappaFiltered (U.{u}.obj (nerve I)) Cardinal.aleph0.{u} := by
    apply (isKappaFiltered_iff_shared _ _).2
    apply (isKappaFiltered_ulift_iff _ _).2
    refine (isKappaFiltered_iff_shared _ _).1
      ((isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun A hA ↦ ?_)
    have := (hasCardinalLT_aleph0_iff A).1 hA
    have : IsDirectedOrder I := ⟨fun a b ↦ ⟨CategoryTheory.IsFiltered.max a b,
      leOfHom (CategoryTheory.IsFiltered.leftToMax a b),
      leOfHom (CategoryTheory.IsFiltered.rightToMax a b)⟩⟩
    have : Nonempty I := CategoryTheory.IsFiltered.nonempty
    exact A.toFinite.bddAbove
  have hy : simplicialRightConePoint.app _ ≫ strictKanCoconeNerve c hF hp =
      SSet.const (spaces.ofKan ⟨R.obj X.obj, hp⟩) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) rightConeIso_apex).trans ?_)
    exact (SSet.const_comp _ _).trans (congrArg SSet.const (strictKanDiagramNerve_vertex _ _ _))
  obtain ⟨k, T, h₀, h₁⟩ := ((isCompactObject_iff_isKappaCompactObject.{u + 1, u, u} _).1
    hX).exists_triangle_along_filteredConeLeg hI _ hc hy
      (spacesEdgeOfHom (X := X) (Y := ⟨R.obj X.obj, hp⟩) (ObjectProperty.homMk (η.app X.obj)))
  let Y : I := nerveEquiv k.down
  have hk : k = raisedVertex Y := ULift.ext (nerveEquiv.symm_apply_apply _).symm
  rw [hk] at h₀
  obtain ⟨s, ⟨H⟩⟩ := exists_homotopy_factorization _ _ T
    (h₀.trans ((Category.assoc _ _ _).symm.trans (strictKanCoconeNerve_leg c hF hp Y))) h₁
  have hη (Z : SSet.{u}) : IsIso (toKanHomotopyCategory.map (η.app Z)) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (anodyneExtensions_filteredColimitKanReplacementUnit Z)
  let s' : X.obj ⟶ R.obj (Y.val : SSet.{u}) := s.hom
  let ηY : (Y.val : SSet.{u}) ⟶ R.obj (Y.val : SSet.{u}) := η.app (Y.val : SSet.{u})
  let ηX : X.obj ⟶ R.obj X.obj := η.app X.obj
  have hs : toKanHomotopyCategory.map s' ≫ toKanHomotopyCategory.map (R.map Y.val.ι) =
      toKanHomotopyCategory.map ηX := by
    rw [← Functor.map_comp]
    exact map_eq_of_homotopy_of_inverts_anodyneExtensions _
      (fun _ _ _ hi ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi) H
  have : IsIso (toKanHomotopyCategory.map ηY) := hη Y.val
  have : IsIso (toKanHomotopyCategory.map ηX) := hη X.obj
  have hn : Y.val.ι ≫ ηX = ηY ≫ R.map Y.val.ι := η.naturality Y.val.ι
  let t : toKanHomotopyCategory.obj (R.obj (Y.val : SSet.{u})) ⟶
    toKanHomotopyCategory.obj (Y.val : SSet.{u}) := inv (toKanHomotopyCategory.map ηY)
  have ht : t ≫ toKanHomotopyCategory.map Y.val.ι ≫ toKanHomotopyCategory.map ηX =
      toKanHomotopyCategory.map (R.map Y.val.ι) := by
    rw [← Functor.map_comp, hn, Functor.map_comp]
    exact IsIso.inv_hom_id_assoc _ _
  refine ⟨Y.val, Y.property, ⟨⟨toKanHomotopyCategory.map s' ≫ t, ?_⟩⟩⟩
  rw [← cancel_mono (toKanHomotopyCategory.map ηX), Category.id_comp, Category.assoc,
    Category.assoc, ht]
  exact hs

/-- A Kan complex which is a retract of a finite simplicial set in the homotopy category of
spaces is a compact object of the ∞-category of spaces. -/
theorem isCompactObject_spaces_of_retract_finite (X : KanCat.{u}) (Y : SSet.{u}) [Y.Finite]
    (r : Retract (toKanHomotopyCategory.obj X.obj) (toKanHomotopyCategory.obj Y)) :
    IsCompactObject.{u + 1, u} (spaces.ofKan X) := by
  let RY : KanCat.{u} := ⟨kanReplacement.obj Y, kanComplex_kanReplacement _⟩
  let : X.obj.KanComplex := X.property
  let : (kanReplacement.obj Y).KanComplex := RY.property
  have hη : IsIso (toKanHomotopyCategory.map (kanReplacementUnit.app Y)) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions (anodyneExtensions_kanReplacementUnit Y)
  let e : toKanHomotopyCategory.obj Y ≅ toKanHomotopyCategory.obj (kanReplacement.obj Y) :=
    @asIso _ _ _ _ _ hη
  obtain ⟨i, p, h⟩ := (nonempty_retract_toKanHomotopyCategory_iff X.obj (kanReplacement.obj Y)).1
    ⟨r.trans (Retract.ofIso e)⟩
  obtain ⟨r'⟩ := nonempty_retract_spaces (A := X) (B := RY) (ObjectProperty.homMk i)
    (ObjectProperty.homMk p) h
  exact IsKappaCompactObject.of_retract r' (isCompactObject_spaces_of_finite (Y := Y) RY
    (kanReplacementUnit.app Y) (simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (anodyneExtensions_kanReplacementUnit Y)))

/-- **HTT Remark 5.4.1.6**, with the converse. For a Kan complex `X` the following are equivalent:
`X` is a compact object of the ∞-category of spaces; the inclusion of some finite subcomplex has a
section in the homotopy category of spaces; some map from a finite simplicial set has a section
there; `X` is a retract there of some finite simplicial set. -/
theorem isCompactObject_spaces_tfae (X : KanCat.{u}) : List.TFAE
    [IsCompactObject.{u + 1, u} (spaces.ofKan X),
      ∃ Y : X.obj.Subcomplex, SSet.Finite (Y : SSet.{u}) ∧
        IsSplitEpi (toKanHomotopyCategory.map Y.ι),
      ∃ (Y : SSet.{u}) (i : Y ⟶ X.obj), Y.Finite ∧ IsSplitEpi (toKanHomotopyCategory.map i),
      ∃ Y : SSet.{u}, Y.Finite ∧
        Nonempty (Retract (toKanHomotopyCategory.obj X.obj) (toKanHomotopyCategory.obj Y))] := by
  tfae_have 1 → 2 := exists_finite_subcomplex_isSplitEpi_of_isCompactObject X
  tfae_have 2 → 3 := fun ⟨Y, hY, h⟩ ↦ ⟨Y, Y.ι, hY, h⟩
  tfae_have 3 → 4 := fun ⟨Y, i, hY, h⟩ ↦
    ⟨Y, hY, ⟨⟨section_ (toKanHomotopyCategory.map i), _, IsSplitEpi.id _⟩⟩⟩
  tfae_have 4 → 1 := fun ⟨Y, _, ⟨r⟩⟩ ↦ isCompactObject_spaces_of_retract_finite X Y r
  tfae_finish

/-- **HTT Remark 5.4.1.6**, with the converse. A Kan complex is a compact object of the ∞-category
of spaces exactly when it is a retract of a finite simplicial set in the homotopy category. -/
theorem isCompactObject_spaces_iff (X : KanCat.{u}) :
    IsCompactObject.{u + 1, u} (spaces.ofKan X) ↔
      ∃ Y : SSet.{u}, Y.Finite ∧
        Nonempty (Retract (toKanHomotopyCategory.obj X.obj) (toKanHomotopyCategory.obj Y)) :=
  (isCompactObject_spaces_tfae X).out 1 4

/-- A compact space has finitely many path components. -/
theorem finite_π₀_of_isCompactObject_spaces (X : KanCat.{u})
    (hX : IsCompactObject.{u + 1, u} (spaces.ofKan X)) : Finite (π₀ X.obj) := by
  obtain ⟨Y, _, h⟩ := exists_finite_subcomplex_isSplitEpi_of_isCompactObject X hX
  have := toKanHomotopyCategory_isLocalization.{u}
  have hπ : anodyneExtensions.IsInvertedBy π₀Functor.{u} := fun _ _ f hf ↦
    simplicialGeometricWeakEquivalences_invertedBy_components f
      (simplicialGeometricWeakEquivalences_of_anodyneExtensions hf)
  let L := Localization.lift π₀Functor.{u} hπ toKanHomotopyCategory
  let e : toKanHomotopyCategory ⋙ L ≅ π₀Functor.{u} := Localization.fac _ hπ _
  have hs : IsSplitEpi (π₀Functor.map Y.ι) := by
    have h' : π₀Functor.map Y.ι = e.inv.app _ ≫ L.map (toKanHomotopyCategory.map Y.ι) ≫
        e.hom.app _ := by
      exact (NatIso.naturality_1 e Y.ι).symm
    rw [h']
    infer_instance
  have : Finite (π₀ (Y : SSet.{u})) := Finite.of_surjective _ π₀.mk_surjective
  have hY : Function.Surjective (mapπ₀ Y.ι) :=
    (epi_iff_surjective (π₀Functor.map Y.ι)).1 inferInstance
  exact Finite.of_surjective _ hY

end

end HigherToposTheory
